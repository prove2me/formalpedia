-- Prove2me | solution 3 for GlobalTheory.StdReps.val_det_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:29:03.498549+00:00
-- url     : https://prove2.me/submissions/07e5f5bb-a85a-4c36-981d-8f55912fcc7d

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_CharValCompare_val_det_eq_one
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
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {g : Sp E n ≃ₗ[E] Sp E n}
    (hg : ∀ x, g x ∈ stdAt E n P ↔ x ∈ stdAt E n P) :
    P.valuation E (LinearMap.det (g : Sp E n →ₗ[E] Sp E n)) = 1 := by
  first
  | exact (GlobalTheory.CharValCompare.val_det_eq_one g (fun x => ⟨(fun hh1 => (((hg x)).mp hh1)), (fun hh2 => (((hg x)).mpr (((hg x)).mp hh1)))⟩))
  | (intros; exact (GlobalTheory.CharValCompare.val_det_eq_one g (fun x => ⟨(fun hh1 => (((hg x)).mp hh1)), (fun hh2 => (((hg x)).mpr (((hg x)).mp hh1)))⟩)))
  | (apply GlobalTheory.CharValCompare.val_det_eq_one <;> first | assumption | infer_instance)
