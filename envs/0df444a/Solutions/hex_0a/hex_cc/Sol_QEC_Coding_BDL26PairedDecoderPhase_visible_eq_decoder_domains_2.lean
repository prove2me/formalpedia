-- Prove2me | solution 2 for QEC.Coding.BDL26PairedDecoderPhase.visible_eq_decoder_domains
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:28:13.749483+00:00
-- url     : https://prove2.me/submissions/a70f8e68-29ba-4733-9d03-d91658ca7c0a

import Definitions.hex_ec.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder
import Definitions.hex_99.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_SectorTranslation
import Definitions.hex_47.hex_6e.Def_QEC_Coding_Stabilizer_GoodSyndromeProtectedSector
import Definitions.hex_08.hex_30.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderPhase
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PairedDecoderPhase
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26TransposedStoppedDecoder
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_27
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_28
theorem solution :
    Visible S n = (XSyndromeDomain S n × ZSyndromeDomain S n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
