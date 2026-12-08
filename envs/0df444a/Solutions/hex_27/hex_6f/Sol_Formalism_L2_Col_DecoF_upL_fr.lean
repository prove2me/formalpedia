-- Prove2me | solution 1 for Formalism.L2.Col.DecoF.upL_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:08:55.576179+00:00
-- url     : https://prove2.me/submissions/baf941e8-b82c-4a4c-8f8b-9484cd2e2a2e

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Theorems.hex_79.hex_ae.Thm_Formalism_L2_Col_DecoF_mv_fr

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
theorem _root_.solution (p : DecoF E n ST SG Q) (P : ST) (q : 𝓞 E) (x : p.deco.lv P) (P' : Q) : (p.upL P q x).fr P' = p.fr P' := by
  exact DecoF.mv_fr p _ P'
end DecoF
end Formalism.L2.Col
