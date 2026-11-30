-- Prove2me | Definitions.hex_7e.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TupExact
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TupExact
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:27:22.720883+00:00
-- url     : https://prove2.me/theorems/7e46a133-f6ba-4497-9aaa-e2a861f278bb
-- title:
--   Tup Exact
-- statement:
--   Definitions and structural lemmas for Tup Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/TupExact.lean

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_45.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AltDoubleSum
import Definitions.hex_56.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_BdMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH
noncomputable abbrev UpperTheory.V.KH.tupJ {A : Type} (s : Set A) : (s →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (Subtype.val : s → A)


