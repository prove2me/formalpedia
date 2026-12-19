-- Prove2me | Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
-- name    : CVQKD_Purification_ABAction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:59.004009+00:00
-- url     : https://prove2.me/theorems/a2f8560e-b2bd-5365-b6ab-c28b947cda41
-- title:
--   CVQKD definitions for Purification / ABAction
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.ABAction` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `ABFinite`, `ABIndex`, `ABModes`, `abAction`, `abCutoffRepresentation`, `abMatrix_mul`, `abMatrix_one`, `abMatrix_star`, `abRepresentation`, `abUnitary`, and 4 further auxiliary declarations (14 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.ABAction` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/ABAction.lean#L11-L82

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_b6.hex_b5.Def_CVQKD_Purification_FiniteTwirl
import Definitions.hex_f8.hex_d4.Def_CVQKD_Purification_HaarMeasure
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant Matrix

abbrev ABModes (n : ℕ) := Fin n × Fin 2
abbrev ABIndex (n K : ℕ) := CutoffIndex (ABModes n) K
abbrev ABFinite (n K : ℕ) := EuclideanSpace ℂ (ABIndex n K)

@[simp] theorem abMatrix_one (n : ℕ) : abMatrix n 1 = 1 := by
  ext ⟨s,i⟩ ⟨r,j⟩
  fin_cases i <;> fin_cases j <;> simp [abMatrix, Matrix.one_apply, Prod.mk.injEq]

theorem abMatrix_mul (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    abMatrix n (A * B) = abMatrix n A * abMatrix n B := by
  ext ⟨s,i⟩ ⟨r,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [abMatrix, Matrix.mul_apply, Fintype.sum_prod_type]

theorem abMatrix_star (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    abMatrix n Aᴴ = (abMatrix n A)ᴴ := by
  ext ⟨s,i⟩ ⟨r,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [abMatrix, Matrix.conjTranspose_apply, RCLike.star_def]

def abUnitary (n : ℕ) (U : ModeUnitary n) : Matrix.unitaryGroup (ABModes n) ℂ :=
  ⟨abMatrix n U.val, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (abMatrix n U.val)ᴴ * abMatrix n U.val = 1
    have hU : U.valᴴ * U.val = 1 := U.property.1
    rw [← abMatrix_star, ← abMatrix_mul, hU, abMatrix_one]⟩

def abRepresentation (n : ℕ) : ModeUnitary n →* Matrix.unitaryGroup (ABModes n) ℂ where
  toFun := abUnitary n
  map_one' := Subtype.ext (abMatrix_one n)
  map_mul' U V := Subtype.ext (abMatrix_mul n U.val V.val)

theorem continuous_abRepresentation (n : ℕ) : Continuous (abRepresentation n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  rintro ⟨s,i⟩
  apply continuous_pi
  rintro ⟨r,j⟩
  change Continuous (fun U : ModeUnitary n => abMatrix n U.val (s,i) (r,j))
  simp only [abMatrix]
  have hentry : Continuous (fun U : ModeUnitary n => U.val s r) :=
    (continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val)
  split_ifs
  · exact hentry
  · exact hentry.star
  · exact continuous_const

/-- The actual W_U=V_U on A and V_conjugate(U) on B, in occupation space. -/
def abAction (n : ℕ) (U : ModeUnitary n) : Space (ABModes n) ≃ₗᵢ[ℂ] Space (ABModes n) :=
  secondQuantizationEquiv (abUnitary n U)

/-- Restriction of the actual AB passive action, in the cutoff occupation basis. -/
def abCutoffRepresentation (n K : ℕ) : ModeUnitary n →* Matrix.unitaryGroup (ABIndex n K) ℂ :=
  (cutoffRepresentation (ABModes n) K).comp (abRepresentation n)

theorem continuous_abCutoffRepresentation (n K : ℕ) :
    Continuous (abCutoffRepresentation n K) :=
  (continuous_cutoffRepresentation (ABModes n) K).comp (continuous_abRepresentation n)

/-- Literal Haar twirl on the actual finite physical AB input. -/
def physicalTwirl (n K : ℕ) : Matrix (ABIndex n K) (ABIndex n K) ℂ →L[ℂ]
    Matrix (ABIndex n K) (ABIndex n K) ℂ :=
  haarTwirl (unitaryHaar (Fin n)) (abCutoffRepresentation n K)

theorem physicalTwirl_uniform_finite (n K : ℕ) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (U : Fin m → ModeUnitary n) (p : Fin m → ℝ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      ∀ M : Matrix (ABIndex n K) (ABIndex n K) ℂ,
        physicalTwirl n K M = ∑ j, p j •
          ((abCutoffRepresentation n K (U j)).val * M *
            (abCutoffRepresentation n K (U j)).valᴴ) :=
  haarTwirl_uniform_finite _ _ (continuous_abCutoffRepresentation n K)

end CVQKD.Purification


