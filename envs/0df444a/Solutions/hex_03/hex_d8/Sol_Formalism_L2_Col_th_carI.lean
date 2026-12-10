-- Prove2me | solution 1 for Formalism.L2.Col.th_carI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:49:01.343494+00:00
-- url     : https://prove2.me/submissions/94ef3145-74d8-4772-bc36-6bdeeff57c66

import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Theorems.hex_ee.hex_bd.Thm_Formalism_L2_Col_levPack_sameCar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (hK : LocalLevelIsKOneEverywhere d)
  (S : GSplit (Pr := d.Pr) d.sp.cm) (hI : IwAll d S)
namespace Formalism.L2.Col
theorem _root_.solution (u : d.what₂.Word) (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ d.R.m) :
    Formalism.L2.Forms.SameCar (CF.rankN (d.colRec a) i hm) ((hermCols a hS hP hK S hI).lev u i h1 hm).Lb (classAgreement a hS hH hP u i hm).lev.Lb
      ((hermCols a hS hP hK S hI).lev u i h1 hm).Uloc (classAgreement a hS hH hP u i hm).lev.Uloc
      ((hermCols a hS hP hK S hI).lev u i h1 hm).U (classAgreement a hS hH hP u i hm).lev.U
      (fun c => (((hermCols a hS hP hK S hI).cls u i h1 hm).y c).1) (fun c => ((classAgreement a hS hH hP u i hm).y c).1)
      (fun c t => (((hermCols a hS hP hK S hI).cls u i h1 hm).stabI c t).1)
      (fun c t => ((classAgreement a hS hH hP u i hm).stabI c t).1) :=
  levPack_sameCar d.sp.cm d.hX d.hPr d.σ₀ u (d.lev i) _ _ _ _ (hK u i) (hCrd hS u i hm) (stepCrd a hS hH u i hm)
end Formalism.L2.Col
