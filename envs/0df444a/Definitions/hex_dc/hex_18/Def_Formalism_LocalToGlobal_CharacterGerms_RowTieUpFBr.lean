-- Prove2me | Definitions.hex_dc.hex_18.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBr
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBr
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:07:50.335041+00:00
-- url     : https://prove2.me/theorems/dc18e8f5-2764-4a58-bd74-18df40ef2b80
-- title:
--   Row Tie Up FBr
-- statement:
--   Definitions and structural lemmas for Row Tie Up FBr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBr.lean

import Definitions.hex_77.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpF
import Definitions.hex_a7.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePFBMapSt
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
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
namespace UpFBr
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ CharacteristicFromRanks ValuationFitting
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (IsCh dl res HasAF)
section Series
variable {C : Type} [Field C] [CharZero C] {V : VF C} {OE : Type} [CommRing OE] [StarRing OE] {dd : ℕ}
variable {R : Type} [CommRing R] [Algebra R C]
abbrev toC {n : ℕ} (f : PS R n dd) : PS C n dd := MvPowerSeries.map (algebraMap R C) f
end Series
section Len
variable {C : Type} [Field C] {V : VF C} {vm : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C] {dd : ℕ}
end Len
section Sum
end Sum
section Core
variable {C : Type} [Field C] [CharZero C] {V : VF C} {OE : Type} [CommRing OE] [StarRing OE] {dd : ℕ} {d : ℕ} [NeZero d]
  {I : Fin 2 → Type} [∀ g, Fintype (I g)]
def rk {Y : FBChart C V OE dd} (p : PairData Y d I) (g : Fin 2) (b : ZMod d) : ℕ :=
  (Finset.univ.filter fun c : I g => p.ty g c = b).card
def AFBound (Y : FBChart C V OE dd) (p : PairData Y d I) (vm : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C]
    (FR : Fin dd → PS R 2 dd) : Prop :=
  ∀ g a, p.big g a → ∃ (s : ℕ) (e : Fin s ≃ {x : I g // p.ty g x = a}) (W : Fin s → Fin dd → R) (xs : NNReal),
    (∀ c i, algebraMap R C (W c i) = p.u g (e c) i) ∧ HasAF vm FR W xs ∧
      vm (V.l : C) ^ (S4.frobSum V.l (rk p (1 - g)) a) ≤ xs
end Core
end UpFBr
end Formalism.L2.FormalSeriesBounds


