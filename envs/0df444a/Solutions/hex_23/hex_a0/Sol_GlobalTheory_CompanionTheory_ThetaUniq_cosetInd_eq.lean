-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaUniq.cosetInd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:29.782313+00:00
-- url     : https://prove2.me/submissions/dea8731e-0c0d-42c6-a574-aafba7335ae2

import Mathlib
import Definitions.hex_26.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualImports
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Theorems.hex_04.hex_15.Thm_GroundTheory_Automorphic_GJMatrix_cosetInd_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory Complex
open scoped Real TensorProduct Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUniq
namespace GlobalTheory.CompanionTheory.ThetaUniq
theorem _root_.solution (F : Type) [Field F] [NumberField F] {κ : Type} (N : ℕ) (d : κ → F) :
    cosetInd F N d = GroundTheory.Automorphic.GJMatrix.cosetInd (levelSub F κ N)
      (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (d i)) := by
  funext x
  rw [GroundTheory.Automorphic.GJMatrix.cosetInd_apply, cosetInd]
  rw [Set.indicator_apply]
  refine if_congr ?_ rfl rfl
  refine forall_congr' fun i => exists_congr fun u => and_congr_right fun _ => ?_
  rw [Pi.sub_apply, sub_eq_iff_eq_add']
end GlobalTheory.CompanionTheory.ThetaUniq
