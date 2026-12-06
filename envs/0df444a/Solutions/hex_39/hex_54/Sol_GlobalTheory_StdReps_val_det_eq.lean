-- Prove2me | solution 1 for GlobalTheory.StdReps.val_det_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:26:47.369831+00:00
-- url     : https://prove2.me/submissions/28dd0b21-0b84-4378-9b0b-ae95c6737a32

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Theorems.hex_d5.hex_38.Thm_GlobalTheory_StdReps_val_det_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
theorem solution {P : HeightOneSpectrum (𝓞 E)} {g : Sp E n ≃ₗ[E] Sp E n}
    (hg : ∀ x, g x ∈ stdAt E n P ↔ x ∈ stdAt E n P) :
    P.valuation E (LinearMap.det (g : Sp E n →ₗ[E] Sp E n)) = 1 := by
  have h1 := val_det_le (P := P) (g := (g : Sp E n →ₗ[E] Sp E n)) fun x hx => (hg x).2 hx
  have h2 := val_det_le (P := P) (g := (g.symm : Sp E n →ₗ[E] Sp E n)) fun x hx => (hg _).1 (by simpa using hx)
  have h3 := congrArg (P.valuation E) (LinearEquiv.det_mul_det_symm g)
  rw [map_mul, map_one] at h3
  exact eq_one_of_one_le_mul_left h1 h2 h3.ge
