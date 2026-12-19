-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.Dat.sum_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:44:37.79818+00:00
-- url     : https://prove2.me/submissions/e6e7970c-a2a5-4b04-bab5-2adbd3b05b54

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_47.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceBound
import Definitions.hex_48.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceUmg
import Definitions.hex_33.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatCons
import Theorems.hex_1b.hex_18.Thm_UpperTheory_ConvolutionTheory_BW_Dat_sc_ne
import Theorems.hex_2d.hex_f1.Thm_UpperTheory_ConvolutionTheory_BW_Dat_sc_inj
import Theorems.hex_2b.hex_59.Thm_UpperTheory_ConvolutionTheory_BW_Dat_idx_left
import Theorems.hex_10.hex_9d.Thm_UpperTheory_ConvolutionTheory_BW_Dat_idx_right
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction UpperTheory.V.Cm
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)} {n r s : ℕ}
open UpperTheory.ConvolutionTheory.BW.Dat
variable (b : Blo S r) (d : Dat S s)
namespace UpperTheory.ConvolutionTheory.BW.Dat
theorem _root_.solution {M : Type} [AddCommMonoid M] (f : Fin (r + s) → M) (j : Fin d.len) :
    ∑ i ∈ Finset.univ.filter (fun i => (cons b d).idx i = sc b d j), f i =
      ∑ i ∈ Finset.univ.filter (fun i => d.idx i = j), f (Fin.natAdd r i) := by
  rw [Finset.sum_filter, Fin.sum_univ_add, Finset.sum_filter, Finset.sum_eq_zero fun i _ => if_neg ?_, zero_add]
  · refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [idx_right]
    exact sc_inj b d
  · rw [idx_left]
    exact (sc_ne b d _).symm
end UpperTheory.ConvolutionTheory.BW.Dat
