-- Prove2me | solution 1 for GlobalTheory.CompPhase.exists_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:56:51.405837+00:00
-- url     : https://prove2.me/submissions/c77eb45c-342b-4b9b-8c35-e4f86d18a57e

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatiblePhaseExists
import Theorems.hex_59.hex_f6.Thm_GlobalTheory_AutFunCompare_adj_mul_self_iff
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompPhase
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.CompPhase
theorem _root_.solution {e : Matrix (Fin V.rank) (Fin V.rank) D.host.E}
    (hu : ∀ z, GlobalTheory.AutFunCompare.adj D.sp.cm V (exA V e z) * exA V e z = 1) :
    ∃ c : Matrix (Fin V.rank) (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E) → GA D V, ∀ z,
      Formalism.L2.Theta.mt V (c z) = exA V e z := by
  generalize exA V e = f at hu
  exact ⟨fun z => ⟨⟨_, _, mul_eq_one_comm.1 (hu z), hu z⟩, (GlobalTheory.AutFunCompare.adj_mul_self_iff D.sp.cm V _).1 (hu z)⟩,
    fun _ => rfl⟩
end GlobalTheory.CompPhase
