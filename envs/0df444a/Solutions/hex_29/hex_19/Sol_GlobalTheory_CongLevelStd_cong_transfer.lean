-- Prove2me | solution 1 for GlobalTheory.CongLevelStd.cong_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:59.4379+00:00
-- url     : https://prove2.me/submissions/b3c82f8e-5871-402b-8119-db49e2656ac8

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactLevelOfStandardCongruenceLevel
import Theorems.hex_0c.hex_e9.Thm_GlobalTheory_CongLevelStd_swap_mem_iff
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_79.hex_ee.Thm_GlobalTheory_Published_SvN_Ops_comm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CongLevelStd
variable {D : D7}
namespace GlobalTheory.CongLevelStd
theorem _root_.solution (e : TensorProduct D.host.F (Af D.host.F) D.host.E) (c : Formalism.MainNotions.StandardLatticesGL3.AE D)
    (h : GlobalTheory.LFun.finAdEquiv D.host.F D.host.E e = GlobalTheory.BotFormula.toFinE D c) (b N : ℕ) (z : Lev.EAf D)
    (hz : z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (hc : Lev.swapAE D e - (b : Lev.EAf D) = N • z) :
    ∃ s ∈ Formalism.MainNotions.StandardLatticesGL3.OhE D, c - (b : Formalism.MainNotions.StandardLatticesGL3.AE D) = (N : Formalism.MainNotions.StandardLatticesGL3.AE D) * s := by
  set w := (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E).symm z with hw_def
  have hw : Lev.swapAE D w = z := by
    show (Algebra.TensorProduct.comm _ _ _) ((Algebra.TensorProduct.comm _ _ _).symm z) = z
    exact AlgEquiv.apply_symm_apply _ _
  set s := (GlobalTheory.BotFormula.toFinE D).symm (GlobalTheory.LFun.finAdEquiv D.host.F D.host.E w) with hs_def
  have hs : s ∈ Formalism.MainNotions.StandardLatticesGL3.OhE D :=
    (swap_mem_iff w s (by rw [hs_def, RingEquiv.apply_symm_apply])).1 (hw ▸ hz)
  refine ⟨s, hs, (GlobalTheory.BotFormula.toFinE D).injective ?_⟩
  have hinj : Function.Injective (Lev.swapAE D) :=
    (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E).injective
  have e2 : e - (b : TensorProduct D.host.F (Af D.host.F) D.host.E) = (N : TensorProduct D.host.F (Af D.host.F) D.host.E) * w := by
    apply hinj
    rw [RingHom.map_sub, map_natCast (Lev.swapAE D) b, hc, RingHom.map_mul, map_natCast (Lev.swapAE D) N, hw,
      nsmul_eq_mul]
  rw [RingEquiv.map_sub, map_natCast (GlobalTheory.BotFormula.toFinE D) b, RingEquiv.map_mul,
    map_natCast (GlobalTheory.BotFormula.toFinE D) N, hs_def, RingEquiv.apply_symm_apply, ← h,
    ← map_natCast (GlobalTheory.LFun.finAdEquiv D.host.F D.host.E) b, ← RingEquiv.map_sub, e2, RingEquiv.map_mul,
    map_natCast (GlobalTheory.LFun.finAdEquiv D.host.F D.host.E) N]
end GlobalTheory.CongLevelStd
