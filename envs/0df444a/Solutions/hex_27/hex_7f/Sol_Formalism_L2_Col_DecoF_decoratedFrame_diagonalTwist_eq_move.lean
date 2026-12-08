-- Prove2me | solution 1 for Formalism.L2.Col.DecoF.decoratedFrame_diagonalTwist_eq_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:13:01.450437+00:00
-- url     : https://prove2.me/submissions/c7902f0a-813e-4fd7-8ee1-143967cb53cb

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Theorems.hex_7f.hex_47.Thm_Formalism_L2_Col_DecoF_mv_pos
import Theorems.hex_a9.hex_c7.Thm_Formalism_L2_Col_DecoSet_sameOn_diagonalTwist
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoF
theorem _root_.solution (P : ST) (a : (𝓞 E ⧸ P.1.asIdeal)ˣ) (p : DecoF E n ST SG Q) : p.dia1 P a = p.mv (p.deco.dia1 P a) := by
  rw [DecoF.mv_pos (DecoSet.sameOn_diagonalTwist Q P a p.deco)]; rfl
end DecoF
end Formalism.L2.Col
