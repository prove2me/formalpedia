-- Prove2me | Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
-- name    : Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:01:54.596429+00:00
-- url     : https://prove2.me/theorems/29740f05-30cf-51e9-a76c-8c897524ed72
-- title:
--   Coeff LMul Cv Frob
-- statement:
--   Definitions and structural lemmas for Coeff LMul Cv Frob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffLMulCvFrob.lean

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace FirstVanishing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C}
section Main
variable {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)]
end Main
section Frob
variable {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
end Frob
end FirstVanishing
end Formalism.L2.FormalSeriesBounds


