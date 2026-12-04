-- Prove2me | Definitions.hex_b5.hex_dc.Def_PNPMission_SDP_RationalPsdReal
-- name    : PNPMission_SDP_RationalPsdReal
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:01:02.243841+00:00
-- url     : https://prove2.me/theorems/b5dcf103-3078-5429-8386-3b96b93de67c
-- title:
--   SDP solver work: Rational Psd Real
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/RationalPsdReal.lean`).
--
--   The exact rational elimination oracle agrees with real PSD, and its
--   negative outputs define valid separating directions.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/RationalPsdReal.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- The exact rational elimination oracle agrees with real PSD, and its
negative outputs define valid separating directions. -/
import Definitions.hex_0f.hex_f6.Def_PNPMission_SDP_RationalPsdOracle

namespace PNPMission.RationalPsd

theorem quad_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) :
    quad (A.map (fun q : ℚ => (q : ℝ))) (fun i => (x i : ℝ)) = ((quad A x : ℚ) : ℝ) := by
  simp [quad,Matrix.map_apply]

/-- Finite-dimensional rational nonnegativity extends to real vectors by
continuity and density. This proof is not part of the executable oracle. -/
theorem rationalPSD_real_quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hp : RationalPSD A) (y : Fin n → ℝ) :
    0 ≤ quad (A.map (fun q : ℚ => (q : ℝ))) y := by
  have hd : DenseRange (fun x : Fin n → ℚ => fun i => (x i : ℝ)) := by
    exact (DenseRange.piMap (fun _ : Fin n =>
      (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q : ℝ)))))
  exact hd.induction_on y
    (isClosed_le continuous_const (by unfold quad; fun_prop))
    (fun x => by rw [quad_cast]; exact (Rat.cast_nonneg (K := ℝ)).mpr (hp x))

theorem realPSD_of_rationalPSD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j = A j i) (hp : RationalPSD A) :
    (A.map (fun q : ℚ => (q : ℝ))).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa [Matrix.map_apply] using congrArg (fun q : ℚ => (q : ℝ)) (hs j i)
  · intro x
    simpa [quad,dotProduct,Matrix.mulVec] using rationalPSD_real_quad A hp x

theorem rationalPSD_of_realPSD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hp : (A.map (fun q : ℚ => (q : ℝ))).PosSemidef) : RationalPSD A := by
  intro x
  have h := hp.dotProduct_mulVec_nonneg (fun i => (x i : ℝ))
  have h' : 0 ≤ quad (A.map (fun q : ℚ => (q : ℝ))) (fun i => (x i : ℝ)) := by
    simpa [quad,dotProduct,Matrix.mulVec] using h
  rw [quad_cast] at h'
  exact (Rat.cast_nonneg (K := ℝ)).mp h'

def inspect {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j = A j i) : Answer A :=
  let rows := materialize A
  (matrixOfRows_materialize A) ▸ eliminate n (matrixOfRows rows)
    (by simpa only [rows,matrixOfRows_materialize] using hs)

/-- Executable exact decision, for a symmetric rational input matrix. -/
def isPsd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j = A j i) : Bool :=
  match inspect A hs with
  | .positive _ => true
  | .negative _ _ => false

theorem isPsd_eq_true_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j = A j i) :
    isPsd A hs = true ↔ (A.map (fun q : ℚ => (q : ℝ))).PosSemidef := by
  unfold isPsd
  cases inspect A hs with
  | positive hp =>
      constructor
      · intro _; exact realPSD_of_rationalPSD A hs hp
      · intro _; rfl
  | negative v hv =>
      constructor
      · intro h; cases h
      · intro hp
        have hn := rationalPSD_of_realPSD A hp v
        linarith

/-- An actual rational witness is returned for every rejected symmetric matrix. -/
def negativeDirection? {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j = A j i) : Option (Fin n → ℚ) :=
  match inspect A hs with
  | .positive _ => none
  | .negative v _ => some v

theorem negativeDirection_sound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j = A j i) (v : Fin n → ℚ)
    (h : negativeDirection? A hs = some v) : quad A v < 0 := by
  unfold negativeDirection? at h
  cases hi : inspect A hs with
  | positive hp => simp [hi] at h
  | negative w hw =>
      simp only [hi, Option.some.injEq] at h
      subst v
      exact hw

theorem negativeDirection_complete {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j = A j i)
    (hn : ¬(A.map (fun q : ℚ => (q : ℝ))).PosSemidef) :
    ∃ v, negativeDirection? A hs = some v ∧ quad A v < 0 := by
  unfold negativeDirection?
  cases inspect A hs with
  | positive hp => exact (hn (realPSD_of_rationalPSD A hs hp)).elim
  | negative v hv => exact ⟨v,rfl,hv⟩

/-- The rejected candidate lies strictly on the negative side; all real-PSD
rational matrices lie on the nonnegative side of the same rational functional. -/
theorem negativeDirection_separates {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ i j, A i j = A j i) (v : Fin n → ℚ)
    (h : negativeDirection? A hs = some v) :
    quad A v < 0 ∧ ∀ B : Matrix (Fin n) (Fin n) ℚ,
      (B.map (fun q : ℚ => (q : ℝ))).PosSemidef → 0 ≤ quad B v := by
  exact ⟨negativeDirection_sound A hs v h,fun B hB => rationalPSD_of_realPSD B hB v⟩

theorem quad_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    quad (A+B) v = quad A v+quad B v := by
  simp [quad,add_mul,mul_add,Finset.sum_add_distrib]

theorem quad_smul {n : ℕ} (c : ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    quad (c • A) v = c*quad A v := by
  simp only [quad,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end PNPMission.RationalPsd


