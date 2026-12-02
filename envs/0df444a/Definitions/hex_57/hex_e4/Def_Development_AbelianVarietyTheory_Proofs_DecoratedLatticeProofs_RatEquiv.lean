-- Prove2me | Definitions.hex_57.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RatEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RatEquiv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T12:25:35.130916+00:00
-- url     : https://prove2.me/theorems/57e46bd6-c803-5470-8196-6074fde257ea
-- title:
--   Rat Equiv
-- statement:
--   Definitions and structural lemmas for Rat Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RatEquiv.lean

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
noncomputable section
namespace GlobalTheory.RatPtsEquiv
end GlobalTheory.RatPtsEquiv


