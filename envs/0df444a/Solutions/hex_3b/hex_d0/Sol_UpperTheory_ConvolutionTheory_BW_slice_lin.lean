-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.slice_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:39:39.544193+00:00
-- url     : https://prove2.me/submissions/596712e7-6069-40ef-bef2-f36c4b05b2aa

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_47.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceBound
import Definitions.hex_48.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceUmg
import Definitions.hex_33.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatCons
import Theorems.hex_29.hex_08.Thm_UpperTheory_ConvolutionTheory_BW_sliceBound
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
variable {b : Blo S r}
namespace UpperTheory.ConvolutionTheory.BW
theorem _root_.solution (b : Blo S r) (t : ℝ) {φ ψ : Sm E (r + s)} (c : ℂ) (h : Umg φ) (h' : Umg ψ) :
    slice b.f.1 t (c • φ + ψ).1 = c • slice b.f.1 t φ.1 + slice b.f.1 t ψ.1 :=
  funext fun m => (sliceBound E S r s b).2 φ ψ c h h' t m
end UpperTheory.ConvolutionTheory.BW
