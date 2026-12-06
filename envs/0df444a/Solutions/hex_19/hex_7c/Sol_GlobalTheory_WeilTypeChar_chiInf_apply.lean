-- Prove2me | solution 1 for GlobalTheory.WeilTypeChar.chiInf_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:11:40.581245+00:00
-- url     : https://prove2.me/submissions/dafd5f5e-0c0c-44cd-8fb1-272e001113e9

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryOneParameterRealPlaceComponent
import Definitions.hex_3b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianEvaluationTranslation
import Definitions.hex_fc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeUnitPhaseProdEqOneOfCongruentOneStatement
import Definitions.hex_17.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIdeleSubgroupCongruenceModQStatement
import Definitions.hex_48.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterPhaseTypeCm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.WeilTypeChar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.WeilTypeChar
theorem _root_.solution (emb : ∀ w : InfinitePlace F, GlobalTheory.AdelicU.EmbOver E w) (z : (AF F ⊗[F] E)ˣ) :
    ((chiInf emb z : ℂˣ) : ℂ) = ∏ w, (piInf (emb w) z / ((‖piInf (emb w) z‖ : ℝ) : ℂ)) := by
  rw [chiInf, MonoidHom.finset_prod_apply, Units.coe_prod]
  rfl
end GlobalTheory.WeilTypeChar
