-- Prove2me | solution 1 for P2M_LateralTheory_E_EmptyH__sec_subsingleton_a6364675f9f8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:26.487036+00:00
-- url     : https://prove2.me/submissions/19c5ab8d-9712-415f-9fe4-8eb4cb86f4fb

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_ce.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_EmptyH2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf
open LateralTheory LateralTheory.E LateralTheory.E.EmptyH₂
namespace LateralTheory.E.EmptyH₂
theorem _root_.solution {R : Type} [CommRing R] (F : Shv R) (Y : Scheme.{0}) [IsEmpty Y] :
    Subsingleton (Sec F Y) := by
  have hT := Sheaf.isTerminalOfBotCover F Y (Scheme.bot_mem_grothendieckTopology (P := @Etale) Y)
  exact (ModuleCat.isZero_iff_subsingleton).1 hT.isZero
end LateralTheory.E.EmptyH₂
