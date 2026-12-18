-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.coneA_locOp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:26:44.383487+00:00
-- url     : https://prove2.me/submissions/76c57726-c308-455d-8192-e4045d944c26

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_12.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPrintsStatement
import Definitions.hex_f5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenPartitionStatement
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibilityStatement
import Definitions.hex_18.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalTriplePlaceStatement
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviShiftTransposeRelationStatement
import Definitions.hex_f0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusMemIdelesAtPlaceStatement
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorCharacterIdentityStatement
import Definitions.hex_f8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartEvalStabilizerStatement
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawFirstOfHyp
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_ThK_locOp_of_fix
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.LemF
theorem _root_.solution {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (om : Rep σ X W) (v : Pl F)
    {φ : (Fin n × Fin d → Fv F v) → ℂ} (hφ : φ ∈ SB (Fin n × Fin d → Fv F v)) : locOp v (om (1, 1)) φ = φ :=
  locOp_of_fix (fun Φ _ => by rw [show ((1 : UA σ X.J), (1 : UA σ W.J)) = 1 from rfl, map_one]; rfl) hφ
end GlobalTheory.ThK.LemF
