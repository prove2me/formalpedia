-- Prove2me | solution 1 for Formalism.L2.Col.adjacency_level_zero_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T11:48:56.412689+00:00
-- url     : https://prove2.me/submissions/da7cbbf0-9bf8-447d-8fc6-467f741819f4

import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_ab.hex_80.Def_Formalism_LocalToGlobal_Columns_TiedMvC
import Theorems.hex_48.hex_b5.Thm_Formalism_L2_Col_tam_ad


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
theorem _root_.solution (u : d.what₂.Word) (v : d.Pr.vT u) (c : StCl (Pr := d.Pr) d.W d.lev u 0)
    (d₁ : DecoSet d.X.E (d.R.N 0) (d.Pr.vT u) d.Pr.vGs)
    (h : Deco.SameOff (d.Pr.vT u) d.Pr.vGs (tieEV d.sp.cm d.hX d.hPr u v).1 (d.repr u 0 c).1 d₁.1) :
    Formalism.L2.Herm.AdStep d.sp.cm.sig d.sp.gram0 (hermPack0 hS hP hK u).lev.U ((hermPack0 hS hP hK u).cls.y c).1
      ((hermPack0 hS hP hK u).cls.y (clsD (colVal (Pr := d.Pr) d.W u 0 (d.Pr.vT u) d.Pr.vGs) (d.lev 0) d₁)).1
      (Formalism.L2.Forms.reGL (Formalism.L2.Forms.rank_eq_first_level d.R).symm _ (ufGL d.X.E (d.R.N 0) (tamMv (Pr := d.Pr) d.W d.lev u 0 d₁)))
      (tieEV d.sp.cm d.hX d.hPr u v).1 :=
  tam_ad d.sp.cm d.hX d.hPr d.σ₀ u (d.lev 0) (colDia (X := d.X) (Pr := d.Pr) d.R u 0) (d.repr u 0) (hP u 0)
    (fun c => (stepGSD (Pr := d.Pr) d.W d.lev u 0).outSec.spec c) (hK u 0) (hCrd0 hS u) _ c _ d₁ h
    ((stepGSD (Pr := d.Pr) d.W d.lev u 0).outSec.mv d₁) ((stepGSD (Pr := d.Pr) d.W d.lev u 0).outSec.mv_smul d₁)
end Formalism.L2.Col
