-- Prove2me | solution 1 for GlobalTheory.DiagUniq.diagL_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:24:36.27387+00:00
-- url     : https://prove2.me/submissions/e8a48602-a172-4947-b831-43a11021ede6

import Mathlib
import Definitions.hex_11.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMDblR
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_25.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledDarbouxCoordsCompat
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_ed.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantAdmissibleFormEqMulDiagonalIn
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory GlobalTheory.DiagUniq
open MeasureTheory GlobalTheory.DiagForm
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
  GlobalTheory.DiagForm.measAf GlobalTheory.DiagForm.borelAf
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
omit [NumberField F] [Fintype κ]
namespace GlobalTheory.DiagUniq
theorem _root_.solution : Function.Injective (diagL F κ) := by
  intro p q h
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact congrFun (congrArg Prod.fst h) (Sum.inl i)
  · exact congrFun (congrArg Prod.snd h) (Sum.inl i)
end GlobalTheory.DiagUniq
