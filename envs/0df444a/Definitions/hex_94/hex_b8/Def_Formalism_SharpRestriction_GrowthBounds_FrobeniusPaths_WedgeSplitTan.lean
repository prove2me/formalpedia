-- Prove2me | Definitions.hex_94.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_WedgeSplitTan
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_WedgeSplitTan
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:00:42.556228+00:00
-- url     : https://prove2.me/theorems/94b8cafc-25ae-57c5-9525-b24dd8fcda4f
-- title:
--   Wedge Split Tan
-- statement:
--   Definitions and structural lemmas for Wedge Split Tan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
open B2
section Split
variable {r K : ℕ} {P : Type*} [CommRing P]
end Split
section S2
variable {N r K : ℕ} (R : Type) [CommRing R]
def PLc (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (j : ℕ) (J' : Finset (Fin r)) :
    MvPolynomial (Fin N × Fin (r + K)) R := rename (plVar (K := K)) (Kcol R (plPart mu) c j J')
def TNc (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (j : ℕ) (J'' : Finset (Fin K)) :
    MvPolynomial (Fin N × Fin (r + K)) R := rename (tanVar (r := r)) (Kcol R (tanPart mu) c j J'')
end S2
end Formalism.MainNotions.LemmaBAlt


