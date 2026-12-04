-- Prove2me | Definitions.hex_9b.hex_82.Def_PNPMission_SDP_EllipsoidStateRounding
-- name    : PNPMission_SDP_EllipsoidStateRounding
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:21:40.63598+00:00
-- url     : https://prove2.me/theorems/9b828cab-1098-53bc-9846-b9be3d4e1a15
-- title:
--   SDP solver work: Ellipsoid State Rounding
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidStateRounding.lean`).
--
--   Executable intermediate-state quantization with checked inverse/error certificates.
--   Acceptance preserves containment and a quantified volume budget. Certificates
--   are inputs to this checker: automatic certificate generation and a globally
--   bounded precision schedule are NOT proved here.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidStateRounding.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Executable intermediate-state quantization with checked inverse/error certificates.
Acceptance preserves containment and a quantified volume budget. Certificates
are inputs to this checker: automatic certificate generation and a globally
bounded precision schedule are NOT proved here.
-/
import Definitions.hex_a3.hex_45.Def_PNPMission_SDP_EllipsoidRoundGeometry
import Definitions.hex_6c.hex_79.Def_PNPMission_SDP_RationalEllipsoidIteration
import Definitions.hex_32.hex_3b.Def_PNPMission_SDP_RationalGrid

open Matrix MeasureTheory
namespace PNPMission.Ellipsoid

@[simp] theorem castVector_sub {k : ℕ} (x y : Fin k → ℚ) :
    castVector (x-y)=castVector x-castVector y := by ext i; simp [castVector]

@[simp] theorem castMatrix_one (k : ℕ) : castMatrix (1:Matrix (Fin k) (Fin k) ℚ)=1 := by
  ext i j
  by_cases h : i=j <;> simp [castMatrix,Matrix.one_apply,h]

@[simp] theorem castMatrix_sub {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℚ) :
    castMatrix (A-B)=castMatrix A-castMatrix B := by ext i j; simp [castMatrix]

@[simp] theorem castMatrix_smul {k : ℕ} (a : ℚ) (A : Matrix (Fin k) (Fin k) ℚ) :
    castMatrix (a • A)=(a:ℝ) • castMatrix A := by ext i j; simp [castMatrix]

def roundTolerance (k : ℕ) : ℚ := 1/(32*(k:ℚ)^3*((k:ℚ)+1))
def roundGrowthQ (k : ℕ) : ℚ := 1+2*(k:ℚ)^2*roundTolerance k

def roundCenter {k : ℕ} (D : ℕ) (c : Fin k → ℚ) : Fin k → ℚ :=
  fun i => PNPMission.RationalGrid.round D (c i)

/-- These are finite rational equalities/inequalities, not the desired geometric
conclusions. No determinant or assignment enumeration is executed. -/
def RoundCertificate {k : ℕ} (D : ℕ) (c : Fin k → ℚ)
    (L J K : Matrix (Fin k) (Fin k) ℚ) : Prop :=
  2 ≤ k ∧ 0 < D ∧
  PNPMission.RationalGrid.roundMatrix D L*J=1 ∧ K*L=1 ∧
  (∀ i j,|(J*L-1) i j|≤roundTolerance k) ∧
  (∀ i,|(J *ᵥ (c-roundCenter D c)) i|≤roundTolerance k) ∧
  (∀ i j,|(K*PNPMission.RationalGrid.roundMatrix D L-1) i j|≤roundTolerance k)

instance {k : ℕ} (D : ℕ) (c : Fin k → ℚ) (L J K : Matrix (Fin k) (Fin k) ℚ) :
    Decidable (RoundCertificate D c L J K) := by
  unfold RoundCertificate
  infer_instance

/-- Quantize only when the provided rational certificates pass all checks.
`none` means certificate rejection, not geometric infeasibility. -/
def roundState {k : ℕ} (D : ℕ) (c : Fin k → ℚ)
    (L J K : Matrix (Fin k) (Fin k) ℚ) :
    Option ((Fin k → ℚ) × Matrix (Fin k) (Fin k) ℚ) :=
  if RoundCertificate D c L J K then
    some (roundCenter D c,roundGrowthQ k • PNPMission.RationalGrid.roundMatrix D L)
  else none

theorem roundState_some {k : ℕ} (D : ℕ) (c b : Fin k → ℚ)
    (L J K N : Matrix (Fin k) (Fin k) ℚ) (h : roundState D c L J K=some (b,N)) :
    RoundCertificate D c L J K ∧ b=roundCenter D c ∧
      N=roundGrowthQ k • PNPMission.RationalGrid.roundMatrix D L := by
  unfold roundState at h
  split_ifs at h with hc
  · have he := Option.some.inj h
    exact ⟨hc,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩

theorem roundTolerance_spec (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ (roundTolerance k : ℝ) ∧ 32*(k:ℝ)^3*((k:ℝ)+1)*(roundTolerance k : ℝ) ≤ 1 := by
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have he : (roundTolerance k : ℝ)=1/(32*(k:ℝ)^3*((k:ℝ)+1)) := by simp [roundTolerance]
  have hd : (0:ℝ)<32*(k:ℝ)^3*((k:ℝ)+1) := by positivity
  rw [he]
  refine ⟨by positivity,?_⟩
  rw [mul_one_div,div_self hd.ne']

theorem roundGrowthQ_cast (k : ℕ) :
    (roundGrowthQ k : ℝ)=roundGrowth k (roundTolerance k : ℝ) := by
  simp [roundGrowthQ,roundGrowth]

private theorem abs_cast_bound {a b : ℚ} (h : |a|≤b) : |(a:ℝ)|≤(b:ℝ) := by
  have hh : ((|a|:ℚ):ℝ)≤(b:ℝ) := Rat.cast_le.mpr h
  simpa only [Rat.cast_abs] using hh

private theorem cast_near_one {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℚ) (eps : ℚ)
    (h : ∀ i j,|(A*B-1) i j|≤eps) :
    ∀ i j,|(castMatrix A*castMatrix B-1) i j|≤(eps:ℝ) := by
  intro i j
  rw [← castMatrix_mul,← castMatrix_one k,← castMatrix_sub]
  exact abs_cast_bound (h i j)

/-- Sound geometric containment for an accepted, explicitly rounded state. -/
theorem roundState_contains {k : ℕ} (D : ℕ) (c b : Fin k → ℚ)
    (L J K N : Matrix (Fin k) (Fin k) ℚ) (h : roundState D c L J K=some (b,N)) :
    ell (castVector c) (castMatrix L) ⊆ ell (castVector b) (castMatrix N) := by
  obtain ⟨hc,rfl,rfl⟩ := roundState_some D c b L J K N h
  obtain ⟨hk,hD,hMJ,hKL,hlin,hshift,hvol⟩ := hc
  have hk1 : 1 ≤ k := by omega
  have hMJR : castMatrix (PNPMission.RationalGrid.roundMatrix D L)*castMatrix J=1 := by
    rw [← castMatrix_mul,hMJ,castMatrix_one]
  have hs : ∀ i,|(castMatrix J *ᵥ (castVector c-castVector (roundCenter D c))) i|≤
      (roundTolerance k : ℝ) := by
    intro i
    rw [← castVector_sub,← castVector_mulVec]
    exact abs_cast_bound (hshift i)
  rw [castMatrix_smul,roundGrowthQ_cast]
  exact relative_round_contains hk1 _ _ _ _ _ _ (roundTolerance_spec k hk1).1 hMJR
    (cast_near_one J L _ hlin) hs

/-- The accepted rounding uses at most exp(1/(8(k+1))) volume overhead. -/
theorem roundState_volume {k : ℕ} (D : ℕ) (c b : Fin k → ℚ)
    (L J K N : Matrix (Fin k) (Fin k) ℚ) (h : roundState D c L J K=some (b,N)) :
    volume (ell (castVector b) (castMatrix N)) ≤
      ENNReal.ofReal (Real.exp (1/(8*((k:ℝ)+1))))*volume (ell (castVector c) (castMatrix L)) := by
  obtain ⟨hc,rfl,rfl⟩ := roundState_some D c b L J K N h
  obtain ⟨hk,hD,hMJ,hKL,hlin,hshift,hvol⟩ := hc
  have hk1 : 1 ≤ k := by omega
  have hKLR : castMatrix K*castMatrix L=1 := by rw [← castMatrix_mul,hKL,castMatrix_one]
  obtain ⟨he,hbudget⟩ := roundTolerance_spec k hk1
  rw [castMatrix_smul,roundGrowthQ_cast]
  have hv := relative_round_volume (castVector c) (castVector (roundCenter D c))
    (castMatrix L) (castMatrix (PNPMission.RationalGrid.roundMatrix D L)) (castMatrix K)
    (roundTolerance k : ℝ) he hKLR (cast_near_one K _ _ hvol)
  exact hv.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (round_volume_budget k hk1 _ he hbudget)) zero_le)

/-- Quantize the actual rational central-cut transition. Inverse certificates
must describe this unrounded next state and its chosen grid rounding. -/
def roundAfterStep {k : ℕ} (D : ℕ) (c a : Fin k → ℚ)
    (L J K : Matrix (Fin k) (Fin k) ℚ) :=
  roundState D (rationalNextCenter c a L) (rationalNextMatrix a L) J K

theorem roundAfterStep_contains {k : ℕ} (hk : 2 ≤ k) (D : ℕ) (c a b : Fin k → ℚ)
    (L J K N : Matrix (Fin k) (Fin k) ℚ) (hg : a ᵥ* L ≠ 0)
    (h : roundAfterStep D c a L J K=some (b,N)) :
    ell (castVector c) (castMatrix L) ∩ {x | castVector a ⬝ᵥ (x-castVector c) ≤ 0} ⊆
      ell (castVector b) (castMatrix N) :=
  (rationalNext_contains hk c a L hg).trans
    (roundState_contains D _ b _ J K N h)

theorem roundAfterStep_volume {k : ℕ} (hk : 2 ≤ k) (D : ℕ) (c a b : Fin k → ℚ)
    (L J K N : Matrix (Fin k) (Fin k) ℚ) (hg : a ᵥ* L ≠ 0)
    (h : roundAfterStep D c a L J K=some (b,N)) :
    volume (ell (castVector b) (castMatrix N)) ≤
      ENNReal.ofReal (Real.exp (-1/(8*((k:ℝ)+1))))*volume (ell (castVector c) (castMatrix L)) := by
  have hr := roundState_volume D _ b _ J K N h
  have hs := rationalNext_volume hk c a L hg
  calc volume (ell (castVector b) (castMatrix N)) ≤ _ := hr
    _ ≤ ENNReal.ofReal (Real.exp (1/(8*((k:ℝ)+1))))*
          (ENNReal.ofReal (Real.exp (-1/(4*((k:ℝ)+1))))*volume (ell (castVector c) (castMatrix L))) :=
        mul_le_mul_of_nonneg_left hs zero_le
    _ = _ := by
      rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      congr 3
      field_simp
      ring

end PNPMission.Ellipsoid


