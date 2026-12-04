-- Prove2me | solution 1 for GlobalTheory.TwistJump.mulVdR_eq_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:41.460663+00:00
-- url     : https://prove2.me/submissions/455a9f18-e887-4bdb-a697-fc8c0ed68772

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_98.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFilteredStatement
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_9b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LineOfSingleJump
import Theorems.hex_04.hex_5b.Thm_GlobalTheory_TwistJump_act_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistJump
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {A : Type} [CommRing A] [Algebra Qp A] [Algebra LL A] [IsScalarTower Qp LL A]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace GlobalTheory.TwistJump
theorem _root_.solution (ε : A →ₐ[LL] LL) (c : K) (y : V ⊗[Qp] BdR) :
    mulVdR (LL := LL) c y = act V ε ((1 : A) ⊗ₜ algebraMap K BdR c) y := by
  rw [act_tmul, map_one, one_smul, mulVdR]
end GlobalTheory.TwistJump
