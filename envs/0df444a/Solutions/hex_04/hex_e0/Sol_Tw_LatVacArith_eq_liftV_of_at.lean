-- Prove2me | solution 1 for Tw.LatVacArith.eq_liftV_of_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:26.340966+00:00
-- url     : https://prove2.me/submissions/4c041752-b4e3-4688-826a-d46ecaf577e7

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a3.hex_81.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_LatAtVAtStable
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_22.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_TrSumOf
import Definitions.hex_cb.hex_2d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TraceMixedEmbedding
import Definitions.hex_4a.hex_b2.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_StandardAddCharSymplecticLocalLatticeEqOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_8c.hex_8d.Thm_Tw_LatVac_evFin_liftV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open Tw Tw.LatVacArith
open _root_.GlobalTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace Tw.LatVacArith
theorem _root_.solution {v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F} {a : AF F} (ha : At (GlobalTheory.AdelicU.evFin F v) a) :
    a = Tw.LatVac.liftV v 1 * a := by
  have h := ha (1 - Tw.LatVac.liftV v 1) (by rw [map_sub, map_one, Tw.LatVac.evFin_liftV, sub_self])
  rw [smul_eq_mul, sub_mul, one_mul, sub_eq_zero] at h
  exact h
end Tw.LatVacArith
