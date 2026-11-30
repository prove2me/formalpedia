-- Prove2me | Definitions.hex_b6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLamTie0OfIsLamTie
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLamTie0OfIsLamTie
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:18:50.778368+00:00
-- url     : https://prove2.me/theorems/b66b5214-f14b-5abb-a0f3-4bead3f6113a
-- title:
--   Is Lam Tie0 Of Is Lam Tie
-- statement:
--   Definitions and structural lemmas for Is Lam Tie0 Of Is Lam Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLamTie0OfIsLamTie.lean

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
namespace GlobalTheory.LamTieWeak
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
end GlobalTheory.LamTieWeak


