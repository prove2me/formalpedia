-- Prove2me | Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T00:09:50.459684+00:00
-- url     : https://prove2.me/theorems/00fabb0a-fc6b-5fdc-86ea-57d758a58b39
-- title:
--   Col XRen
-- statement:
--   Definitions and structural lemmas for Col XRen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXRen.lean

import Definitions.hex_b8.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsDef
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {p f : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p f) O]
def renV {ι ι' : Type} {k k' : ℕ} (e : ι → ι') (hk : k = k') : ι × Fin k → ι' × Fin k' :=
  fun v => (e v.1, Fin.cast hk v.2)
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing


