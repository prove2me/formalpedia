-- Prove2me | Definitions.hex_39.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
-- name    : Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:08:00.620051+00:00
-- url     : https://prove2.me/theorems/39a2e1f9-69bf-51a0-acbe-6069274aa4fd
-- title:
--   Iterate Pderiv Triple Multiplication
-- statement:
--   Definitions and structural lemmas for Iterate Pderiv Triple Multiplication, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/IteratePderivTripleMultiplication.lean

import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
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
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
def Phi (V : VF C) (u : Fin dd → C) (f : PS C 3 dd) (γ : Fin 2 × Fin dd →₀ ℕ) : C :=
  ∑ i, u i ^ V.l * coeff (ix i V.l γ) f
def Tk (f : PS C 3 dd) (k : Fin dd) : PS C 3 dd :=
  fun p => if (∀ j : Fin dd, j < k → p ((0 : Fin 3), j) = 0) then coeff (p + Finsupp.single ((0 : Fin 3), k) 1) f else 0
end Formalism.L2.FormalSeriesBounds.FunEq


