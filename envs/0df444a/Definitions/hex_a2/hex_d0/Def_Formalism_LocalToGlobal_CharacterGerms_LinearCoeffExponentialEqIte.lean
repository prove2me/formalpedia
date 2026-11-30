-- Prove2me | Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
-- name    : Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:03:14.143826+00:00
-- url     : https://prove2.me/theorems/a2d0caa6-192a-56a8-a72b-67d2de7f135c
-- title:
--   Linear Coeff Exponential Eq Ite
-- statement:
--   Definitions and structural lemmas for Linear Coeff Exponential Eq Ite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearCoeffExponentialEqIte.lean

import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
namespace VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)
def PhiAt (ε : Pt C 1 dd) (a : Fin dd → MvPowerSeries τ C) (m : Fin dd) : MvPowerSeries τ C :=
  MvPowerSeries.subst (mapAt ε (exAt Y a)) (l Y m)
variable {ε : Pt C 1 dd} (hε : ∀ i, MvPowerSeries.constantCoeff (ε i) = 0)
end VP
end Formalism.L2.FormalSeriesBounds


