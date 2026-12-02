-- Prove2me | Definitions.hex_48.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinMEqOneIffMemGinfC
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinMEqOneIffMemGinfC
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T12:25:32.967526+00:00
-- url     : https://prove2.me/theorems/48c39551-64a5-53e5-8d3c-6ed756bc3f7b
-- title:
--   Fin MEq One Iff Mem Ginf C
-- statement:
--   Definitions and structural lemmas for Fin MEq One Iff Mem Ginf C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FinMEqOneIffMemGinfC.lean

import Mathlib
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MidChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdForm
end GlobalTheory.AdForm


