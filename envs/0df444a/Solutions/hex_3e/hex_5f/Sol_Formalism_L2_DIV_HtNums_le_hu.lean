-- Prove2me | solution 1 for Formalism.L2.DIV.HtNums.le_hu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:54:01.97962+00:00
-- url     : https://prove2.me/submissions/9abfd309-e44a-4ed7-b8f2-8a19436deac1

import Mathlib
import Definitions.hex_bc.hex_82.Def_Formalism_LocalToGlobal_Divisibility_Inputs
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_b3.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteForms_QuadraticExampleRankThreePackage
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_72.hex_d7.Def_Formalism_DivisorInequality_BaseLevelBoundsWithCovolume
import Definitions.hex_9c.hex_95.Def_Formalism_DivisorInequality_DivisorInequalityProofs_EvenDegreeWeightBounds
import Definitions.hex_92.hex_13.Def_Formalism_BranchSandwichDivisors_ChainDenominatorCoupled
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_af.hex_8b.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_PerEmbeddingCoupledBound
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Theorems.hex_f0.hex_e2.Thm_Formalism_DivisorInequality_height_bound_at_set
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.LatticeIndexTer (ph)
variable {J Pl : Type} [Fintype J] [Fintype Pl] [DecidableEq Pl] (R : RecNums J Pl)
namespace Formalism.L2.DIV
namespace HtNums
theorem _root_.solution {R : RecNums J Pl} {Emb : Type} [Fintype Emb] [Nonempty Emb] (H : HtNums R Emb) (mlam : ℝ)
    (hm : ∑ j, R.hX j ≤ mlam) :
    H.hPn + ∑ j, (∑ s, H.sz j s) / (Fintype.card Emb : ℝ) - mlam ≤ R.hu :=
  Formalism.DivisorInequality.height_bound_at_set J Pl Emb R.TT R.r R.hu H.hPn mlam R.logT (fun j => (∑ s, H.sz j s) / (Fintype.card Emb : ℝ))
    R.aT R.logH R.Ch R.nV R.Lp R.ν R.x R.eps R.L R.b R.a R.rd R.La R.m R.f R.k R.Nn R.S R.η R.b' R.logOm
    H.g0 H.sz H.MainNotions H.logOmτ H.logth0 H.logh H.logh' H.vv H.logg H.C2 H.Cth H.C4 H.c5 H.c6 H.CT H.C8 H.Ce
    H.ev H.bT H.nτ H.lam1 H.D0 H.D1 H.logc H.logxi H.Cev
    rfl hm (fun _ _ => le_refl _) (fun _ => rfl) H.i1 H.i2 H.i3 H.i4 H.i5 H.i6 H.i7 H.i8 H.i9
    H.i10.1 H.i10.2.1 H.i10.2.2.1 H.i10.2.2.2.1 H.i10.2.2.2.2.1 H.i10.2.2.2.2.2.1 H.i10.2.2.2.2.2.2
    H.t1 H.t2 H.t3 H.t4 H.t5 H.t6 H.t7 H.t8 H.t9 H.t10.1 H.t10.2.1 H.t10.2.2 R.p34 H.t11.1 H.t11.2
    R.p1.le R.p2 R.p3 R.p4 R.p5 R.p6 R.p9 R.p13 R.p14 R.p15 R.p16 R.p17 R.p18 R.p20 H.k1 H.k2 H.k3
end HtNums
end Formalism.L2.DIV
