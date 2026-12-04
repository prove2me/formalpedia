-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At.kd_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:04.384513+00:00
-- url     : https://prove2.me/submissions/8849c214-a6a9-44ec-92bf-d68a863c5909

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_66.hex_42.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β γ : Type}
namespace PositivityTheory.KCo
namespace _root_.GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At
theorem _root_.solution [Fintype β] {z : Matrix β γ (AE F E)} (h : At (evFin F v) z) (m : Matrix α β (AE F E)) :
    At (evFin F v) (m * z) := fun u hu => by rw [← Matrix.mul_smul, h u hu, Matrix.mul_zero]
end _root_.GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At
end PositivityTheory.KCo
