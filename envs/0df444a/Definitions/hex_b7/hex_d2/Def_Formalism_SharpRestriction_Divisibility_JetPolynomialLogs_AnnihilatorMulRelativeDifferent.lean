-- Prove2me | Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
-- name    : Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T09:46:15.826065+00:00
-- url     : https://prove2.me/theorems/b7d232ba-be04-591c-9718-58be89e63e09
-- title:
--   Annihilator Mul Relative Different
-- statement:
--   Definitions and structural lemmas for Annihilator Mul Relative Different, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean

import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne NumberField Formalism.FrobeniusOrbits
open scoped Pointwise
namespace Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
noncomputable def JJ (D : D7) (τ : D.what₂.Tau) : Ideal (𝓞 D.what₂.LL) :=
  (D.host.conj • D.host.𝔟).map (RingOfIntegers.mapRingHom (embTau D τ))
end Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent


