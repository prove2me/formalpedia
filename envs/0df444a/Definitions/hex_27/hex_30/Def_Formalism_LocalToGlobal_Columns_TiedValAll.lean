-- Prove2me | Definitions.hex_27.hex_30.Def_Formalism_LocalToGlobal_Columns_TiedValAll
-- name    : Formalism_LocalToGlobal_Columns_TiedValAll
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T20:52:49.845709+00:00
-- url     : https://prove2.me/theorems/27307112-273a-5483-8773-44fa85a4be54
-- title:
--   Tied Val All
-- statement:
--   Definitions and structural lemmas for Tied Val All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValAll.lean

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_9d.hex_eb.Def_Formalism_LocalToGlobal_Columns_TiedValLat
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
import Definitions.hex_c1.hex_01.Def_Formalism_LocalToGlobal_Columns_TiedValBw
import Definitions.hex_77.hex_a0.Def_Formalism_LocalToGlobal_Columns_TiedValBwP
import Theorems.hex_90.hex_e3.Thm_Formalism_L2_Col_Val_dil
import Theorems.hex_3c.hex_93.Thm_Formalism_L2_Col_Val_dilT
import Theorems.hex_b7.hex_69.Thm_Formalism_L2_Col_Val_fi
import Theorems.hex_ba.hex_b6.Thm_Formalism_L2_Col_Val_lat
import Theorems.hex_2c.hex_a3.Thm_Formalism_L2_Col_Val_rat
import Theorems.hex_e4.hex_c6.Thm_Formalism_L2_Col_tieEV_over
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq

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
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (u : d.what₂.Word) (i : ℕ)
  (hi : i ≤ d.R.m)
def valuationAgreementConcrete : CF.ValTied (D := d.colRec a) u (atTTied a hH u).eV i hi (classAgreement a hS hH hP u i hi) :=
  valuationAgreement a hS hH hP u i hi (tieEV d.sp.cm d.hX d.hPr u)
    (Val.fi (Pr := d.Pr) d.W d.lev d.sp.cm d.hX d.hPr d.σ₀ d.star_cx u i (colDia (X := d.X) (Pr := d.Pr) d.R u i) (hP u i)
      (valCrd a hS hH u i hi))
    (Val.rat (Pr := d.Pr) d.W d.lev d.hX d.σ₀ d.star_cx u i (valCrd a hS hH u i hi))
    (Val.lat (Pr := d.Pr) d.W d.lev d.sp.cm d.hX d.σ₀ d.star_cx u i d.what₂.places d.plEq d.plEq.surjective hH.val_eq
      (valCrd a hS hH u i hi))
    (Val.dil (Pr := d.Pr) d.W d.lev d.sp.cm d.hX d.hPr d.σ₀ u i (colDia (X := d.X) (Pr := d.Pr) d.R u i) (hP u i)
      (tieEV d.sp.cm d.hX d.hPr u) (tieEV_over d.sp.cm d.hX d.hPr u) (valCrd a hS hH u i hi))
    (Val.dilT (Pr := d.Pr) d.W d.lev d.sp.cm d.hX d.hPr d.σ₀ d.star_cx u i (colDia (X := d.X) (Pr := d.Pr) d.R u i) (hP u i)
      (tieEV d.sp.cm d.hX d.hPr u) (tieEV_over d.sp.cm d.hX d.hPr u) (valCrd a hS hH u i hi))
end Formalism.L2.Col


