-- Prove2me | solution 1 for GlobalTheory.ProjLift.heckeProjector_idempotent_compositeLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:21:03.639605+00:00
-- url     : https://prove2.me/submissions/21a850fa-9d36-4a8c-9425-8976bfaedc83

import Mathlib
import Definitions.hex_b3.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ProjectiveLiftExistence
import Definitions.hex_8e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelMultiplicityStableUnderActionStatement
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_7b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasTypeOfMemMult
import Definitions.hex_db.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConvIdempotentAct
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockDetSingleBlockSecondEqOneOfLe
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodProjectorLevelMultiplicitySpaceMemGoodRows
import Theorems.hex_3c.hex_29.Thm_GlobalTheory_ProjLift_sum_act_idem
import Theorems.hex_cf.hex_f3.Thm_GlobalTheory_ProjLift_eC_conv
import Theorems.hex_1b.hex_47.Thm_GlobalTheory_ProjLift_goodRowsProjector_apply_eq_sum
import Theorems.hex_8d.hex_2c.Thm_GlobalTheory_ProjLift_lifts_exist_at_base_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField IsDedekindDomain
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ProjLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.ProjLift
theorem _root_.solution (hL : FiniteGroupLifts) (h : R.toLevCh.Is A.μ0) (hr : R.grp_record) {F : GA D (Yc D 0) → ℂ}
    (hF : HasType (Yc D 0) (R.βY 0) (flag1L (R.dat0 R.triv)) F) : R.e0 (R.e0 F) = R.e0 F := by
  rw [goodRowsProjector_apply_eq_sum, goodRowsProjector_apply_eq_sum]
  exact sum_act_idem _ _ _ (lifts_exist_at_base_level R hL h) R.eG _ (eC_conv R hr) hF
end GlobalTheory.ProjLift
