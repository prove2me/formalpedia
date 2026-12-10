-- Prove2me | Definitions.hex_ab.hex_80.Def_Formalism_LocalToGlobal_Columns_TiedMvC
-- name    : Formalism_LocalToGlobal_Columns_TiedMvC
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T09:52:30.587492+00:00
-- url     : https://prove2.me/theorems/ab80a63a-1f6b-5055-ac08-19b39b410917
-- title:
--   Tied Mv C
-- statement:
--   Definitions and structural lemmas for Tied Mv C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvC.lean

import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1
import Theorems.hex_08.hex_da.Thm_Formalism_L2_Col_tam_dil
import Theorems.hex_47.hex_c7.Thm_Formalism_L2_Col_tam_dn
import Theorems.hex_51.hex_90.Thm_Formalism_L2_Col_tam_up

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Any
variable {D : ColRec} {u : D.what₂.Word} {A : CF.AtTTied u} {P : ∀ i hi, CF.LvTied u A i hi} (H : CH.HermCols D) (M : AtTMovesC A P)
end Any
section Rec
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d)
set_option maxHeartbeats 4000000 in

def atTMovesC (u : d.what₂.Word) : AtTMovesC (atTTied a hH u) (fun i hi => levelAgreement a hS hH u i hi) where
  upG := fun i hi v c y => tamG d.sp.cm (stepCrd a hS hH u i hi) (tamMv (Pr := d.Pr) d.W d.lev u i
    ((d.repr u i c).upL v (d.Pr.T u : 𝓞 d.X.E) (tiePr d.sp.cm d.hPr d.σ₀ u (d.repr u i) (stepCrd a hS hH u i hi) v c y)))
  up_tie := fun i hi v c y hy => tam_up (Pr := d.Pr) d.W d.lev d.sp.cm d.hX d.hPr d.σ₀ u i (stepCrd a hS hH u i hi) v c y hy
  dnG := fun i hi v c g => tamG d.sp.cm (stepCrd a hS hH u i hi) (tamMv (Pr := d.Pr) d.W d.lev u i ((d.repr u i c).dnL v g))
  dn_tie := fun i hi v c g hg => tam_dn (Pr := d.Pr) d.W d.lev d.sp.cm d.hX d.hPr d.σ₀ u i (stepCrd a hS hH u i hi) v c g hg
  dilG := fun i hi v x c => tamG d.sp.cm (stepCrd a hS hH u i hi) (tamMv (Pr := d.Pr) d.W d.lev u i ((d.repr u i c).dia1 v x))
  dil_tie := fun i hi v x c => tam_dil (Pr := d.Pr) d.W d.lev d.sp.cm d.hPr d.σ₀ u i (stepCrd a hS hH u i hi) v x c
def atTMoves (u : d.what₂.Word) : AtTMoves (atTTied a hH u) (fun i hi => levelAgreement a hS hH u i hi) :=
  (atTMovesC a hS hH u).toMoves
end Rec
section AdRec
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (hK : LocalLevelIsKOneEverywhere d)
  (S : GSplit (Pr := d.Pr) d.sp.cm) (hI : IwAll d S)
def atTOwedOf (disc : ∀ u, AtTDisc (d.colRec a) u)
    (xp : ∀ u, AtTXp (atTTied a hH u) (fun i hi => levelAgreement a hS hH u i hi)) : AtTOwed a hS hH :=
  ⟨disc, atTMoves a hS hH, xp⟩
end AdRec
end Formalism.L2.Col


