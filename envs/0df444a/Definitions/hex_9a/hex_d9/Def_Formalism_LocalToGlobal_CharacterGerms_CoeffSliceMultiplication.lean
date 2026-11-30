-- Prove2me | Definitions.hex_9a.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSliceMultiplication
-- name    : Formalism_LocalToGlobal_CharacterGerms_CoeffSliceMultiplication
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:13:21.842003+00:00
-- url     : https://prove2.me/theorems/9ad9644c-6a58-5a04-9a65-1986a570e059
-- title:
--   Coeff Slice Multiplication
-- statement:
--   Definitions and structural lemmas for Coeff Slice Multiplication, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSliceMultiplication.lean

import Definitions.hex_7a.hex_e8.Def_Formalism_LocalToGlobal_CharacterGerms_RaiseSecondFirstEqZero
import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace CocycleSliceMultiplication
open PartialDerivEval CocycleIdentity CocycleCoordinateParts
section Gen
variable {C : Type} [Field C] {V : VF C} {σ : Type}
def FrobG (V : VF C) (F : MvPowerSeries σ C) : Prop :=
  ∀ μ : σ →₀ ℕ, (∃ s, ¬ V.l ∣ μ s) → V.MM (coeff μ F)
end Gen
section Ser
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
def z1 (ζ : Fin dd →₀ ℕ) : Fin 1 × Fin dd →₀ ℕ := ζ.mapDomain fun j => ((0 : Fin 1), j)
variable {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd)
def TT (ν : Fin 2 × Fin dd →₀ ℕ) (ζ : Fin dd →₀ ℕ) (d : Fin 3 × Fin dd →₀ ℕ) : C :=
  coeff d Y.B.ph1 * (if lpart d = ν then coeff (z1 ζ) (∏ j, Y.nmul V.l j ^ d ((2 : Fin 3), j)) else 0)
end Ser
section Facts
variable {dd : ℕ}
def gg (ν : Fin 2 × Fin dd →₀ ℕ) (j : Fin dd) : Fin 3 × Fin dd →₀ ℕ := lo ν + zup (Finsupp.single j 1)
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd)
end Facts
section Slice
variable {dd : ℕ} {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O]
  (Y : FBChart C V O dd)
end Slice
end CocycleSliceMultiplication
end Formalism.L2.FormalSeriesBounds


