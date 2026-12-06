-- Prove2me | solution 1 for GlobalTheory.T.finite_adele_integers_scale_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:06:58.286462+00:00
-- url     : https://prove2.me/submissions/f0416593-a547-47c0-9aa1-693cbb4af589

import Mathlib
import Definitions.hex_fc.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleIntegersScaleSmall
import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_f0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchPartFinIncl
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_35.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleIntegersScaleSmallStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_73.hex_5e.Thm_GlobalTheory_FinInclSmall_finIncl_small


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], ∀ U ∈ nhds (0 : AE F E), ∃ N : ℕ, 1 ≤ N ∧ ∀ y ∈ Formalism.MainNotions.S.IntAf F E, GlobalTheory.ArchFinSplit.finIncl F E ((N : E ⊗[F] FiniteAdeleRing (𝓞 F) F) * y) ∈ U := by
  first | exact @GlobalTheory.FinInclSmall.finIncl_small | exact GlobalTheory.FinInclSmall.finIncl_small | (intros; apply GlobalTheory.FinInclSmall.finIncl_small <;> assumption)
end _root_.GlobalTheory.T
