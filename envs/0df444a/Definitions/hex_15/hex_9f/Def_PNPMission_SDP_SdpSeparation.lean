-- Prove2me | Definitions.hex_15.hex_9f.Def_PNPMission_SDP_SdpSeparation
-- name    : PNPMission_SDP_SdpSeparation
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:07:54.710373+00:00
-- url     : https://prove2.me/theorems/159ff657-5d32-5279-a08b-c26873da5d56
-- title:
--   SDP solver work: Sdp Separation
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpSeparation.lean`).
--
--   A complete exact separation oracle for symmetric rational SDP candidates
--   with finitely many affine inequalities and a rational PSD slack. This is
--   not yet an ellipsoid optimizer or a bit-level polynomial-time proof.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpSeparation.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- A complete exact separation oracle for symmetric rational SDP candidates
with finitely many affine inequalities and a rational PSD slack. This is
not yet an ellipsoid optimizer or a bit-level polynomial-time proof. -/
import Definitions.hex_b5.hex_dc.Def_PNPMission_SDP_RationalPsdReal

namespace PNPMission.RationalPsd

structure AffineCut (n : ℕ) where
  coeff : Matrix (Fin n) (Fin n) ℚ
  bias : ℚ

def AffineCut.eval {n : ℕ} (H : AffineCut n) (A : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  (∑ i, ∑ j, H.coeff i j*A i j)+H.bias

def shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (eps : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  A+eps • (1 : Matrix (Fin n) (Fin n) ℚ)

theorem shift_symmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j = A j i) (eps : ℚ) : ∀ i j, shift A eps i j = shift A eps j i := by
  intro i j
  by_cases h : i=j
  · subst j; rfl
  · simp [shift,h,Ne.symm h,hs i j]

theorem cast_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (eps : ℚ) :
    (shift A eps).map (fun q : ℚ => (q : ℝ)) =
      A.map (fun q : ℚ => (q : ℝ))+(eps : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases h : i=j <;> simp [shift,h]

theorem quad_one {n : ℕ} (v : Fin n → ℚ) :
    quad (1 : Matrix (Fin n) (Fin n) ℚ) v = ∑ i, v i^2 := by
  simp [quad,Matrix.one_apply,pow_two]

theorem quad_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (eps : ℚ) (v : Fin n → ℚ) :
    quad (shift A eps) v = quad A v+eps*∑ i, v i^2 := by
  rw [shift,quad_add,quad_smul,quad_one]

/-- The separating halfspace associated with a negative quadratic direction. -/
def psdCut {n : ℕ} (eps : ℚ) (v : Fin n → ℚ) : AffineCut n :=
  ⟨(fun i j => v i*v j),eps*∑ i, v i^2⟩

theorem psdCut_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (eps : ℚ) (v : Fin n → ℚ) :
    (psdCut eps v).eval A = quad (shift A eps) v := by
  rw [quad_shift]
  unfold AffineCut.eval psdCut quad
  congr 1
  rw [Finset.sum_congr rfl (fun i _ => Finset.mul_sum ..)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The target convex set: shifted PSD plus the supplied finite affine cuts.
The cuts are explicit rational matrices, not assumed computational oracles. -/
def FeasibleSet {n k : ℕ} (eps : ℚ) (cuts : Fin k → AffineCut n)
    (A : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  (A.map (fun q : ℚ => (q : ℝ))+(eps : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
    ∀ j, 0 ≤ (cuts j).eval A

inductive SeparationAnswer {n k : ℕ} (eps : ℚ) (cuts : Fin k → AffineCut n)
    (A : Matrix (Fin n) (Fin n) ℚ) where
  | accepted (proof : FeasibleSet eps cuts A)
  | separated (cut : AffineCut n) (outside : cut.eval A < 0)
      (inside : ∀ B, FeasibleSet eps cuts B → 0 ≤ cut.eval B)

/-- Executable separation: scan the finitely many affine cuts and, if they
all pass, run exact rational elimination on the shifted matrix. -/
def separate {n k : ℕ} (eps : ℚ) (cuts : Fin k → AffineCut n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hs : ∀ i j, A i j=A j i) :
    SeparationAnswer eps cuts A :=
  let bad := Finset.univ.filter (fun j : Fin k => (cuts j).eval A < 0)
  if hb : bad.Nonempty then
    let j := bad.min' hb
    .separated (cuts j) ((Finset.mem_filter.mp (Finset.min'_mem bad hb)).2)
      (fun _ hB => hB.2 j)
  else
    have hall : ∀ j, 0 ≤ (cuts j).eval A := by
      intro j
      apply le_of_not_gt
      intro hj
      exact hb ⟨j,by simp [bad,hj]⟩
    match inspect (shift A eps) (shift_symmetric A hs eps) with
    | .positive hp => .accepted ⟨by
        rw [← cast_shift]
        exact realPSD_of_rationalPSD _ (shift_symmetric A hs eps) hp,hall⟩
    | .negative v hv => .separated (psdCut eps v) (by rw [psdCut_eval]; exact hv) (by
        intro B hB
        rw [psdCut_eval]
        apply rationalPSD_of_realPSD
        rw [cast_shift]
        exact hB.1)

/-- Ordinary Boolean membership test extracted from the certified result. -/
def checkFeasible {n k : ℕ} (eps : ℚ) (cuts : Fin k → AffineCut n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hs : ∀ i j, A i j=A j i) : Bool :=
  match separate eps cuts A hs with
  | .accepted _ => true
  | .separated _ _ _ => false

theorem checkFeasible_iff {n k : ℕ} (eps : ℚ) (cuts : Fin k → AffineCut n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hs : ∀ i j, A i j=A j i) :
    checkFeasible eps cuts A hs = true ↔ FeasibleSet eps cuts A := by
  unfold checkFeasible
  cases separate eps cuts A hs with
  | accepted h => exact ⟨fun _ => h,fun _ => rfl⟩
  | separated cut hn hv =>
      constructor
      · intro h; cases h
      · intro h
        have h' := hv A h
        linarith

/-- Every returned cut is affine in the input matrix. -/
theorem cut_affine {n : ℕ} (H : AffineCut n) (A B : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) :
    H.eval (c • A+B) = c*(H.eval A-H.bias)+H.eval B := by
  have hm : (∑ i, ∑ j, H.coeff i j*(c*A i j)) = c*(∑ i, ∑ j, H.coeff i j*A i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold AffineCut.eval
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  rw [hm]
  ring

end PNPMission.RationalPsd


