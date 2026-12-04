-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CountAb.card_cells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:56:59.88533+00:00
-- url     : https://prove2.me/submissions/3dab44e0-0cfb-450c-8f5b-9acc3331f959

import Mathlib
import Definitions.hex_11.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CellRelIff
import Definitions.hex_2b.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CardCells
import Theorems.hex_3f.hex_84.Thm_Formalism_L2_SG_Pf_ProdEP2Core_card_dc
import Theorems.hex_53.hex_45.Thm_P2M_Formalism_L2_SG_Pf_CountAb__k_id_a61fe03f3b25


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CountAb
variable {G 𝒳 : Type} [Group G] [MulAction G 𝒳]
variable (W : 𝒳) (S N' K : Subgroup G) (π : G →* G) (g : G)
namespace Formalism.L2.SG.Pf.CountAb
theorem _root_.solution (hD : Data W S N' K π) :
    Nat.card (Quotient (cellRel W N' K g)) = ((Hk W K g).map (πk W S N' K π hD)).index := by
  rw [← Nat.card_congr (cellEquiv W S N' K π g hD)]
  exact Formalism.L2.SG.Pf.ProdEP2Core.card_dc (Ak S K) (πk W S N' K π hD) (Hk W K g) (πk_id W S N' K π hD)
end Formalism.L2.SG.Pf.CountAb
