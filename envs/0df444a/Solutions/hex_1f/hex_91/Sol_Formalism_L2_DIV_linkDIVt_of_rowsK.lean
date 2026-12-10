-- Prove2me | solution 1 for Formalism.L2.DIV.linkDIVt_of_rowsK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:49:06.158027+00:00
-- url     : https://prove2.me/submissions/0333489c-3396-44a8-a628-8a54b86620bd

import Mathlib
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Definitions.hex_f6.hex_f5.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeMkF
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_78.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeSel
import Theorems.hex_85.hex_28.Thm_Formalism_L2_DIV_BridgeRowsK_toT
import Theorems.hex_97.hex_d1.Thm_Formalism_L2_DIV_linkDIVt_of_rowsT
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada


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
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.BasicNotions.DV
open Formalism.MainNotions Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
namespace Formalism.L2.DIV
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (Rk : Σ' x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, DivisionRowsKernel (Fm.ex x hx i)) (Cabs CH : ℝ)
    (B : BridgeRowsK Fm Rk Cabs CH) : LinkDIVt Fm Cabs CH := by
  first
  | exact linkDIVt_of_rowsT Fm (rowsKtoT Rk) Cabs CH B.toT
  | exact linkDIVt_of_rowsT Fm _ Cabs CH B.toT
  | exact linkDIVt_of_rowsT B.toT
  | exact linkDIVt_of_T Fm (rowsKtoT Rk) Cabs CH B.toT
  | exact linkDIVt_of_bridgeT Fm (rowsKtoT Rk) Cabs CH B.toT
  | exact B.toT.link
end Formalism.L2.DIV
