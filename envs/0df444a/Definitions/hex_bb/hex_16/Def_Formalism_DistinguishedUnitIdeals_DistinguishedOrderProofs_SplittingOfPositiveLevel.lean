-- Prove2me | Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T20:07:08.956738+00:00
-- url     : https://prove2.me/theorems/bb16f2db-f524-4fb8-aa47-35b883eee30e
-- title:
--   Splitting Of Positive Level
-- statement:
--   Definitions and structural lemmas for Splitting Of Positive Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows.E
open PowerSeries
namespace S1
section base
variable {O : Type} [CommRing O] (B : Base O)
end base
section lat
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)
theorem phiIt_succ (i : ZMod n) (k : ℕ) (v : V) :
    L.phiIt i (k + 1) v = L.φ (i + ((k + 1 : ℕ) : ZMod n)) (L.phiIt i k v) := rfl
theorem phiIt_add (i : ZMod n) (k : ℕ) (u v : V) :
    L.phiIt i k (u + v) = L.phiIt i k u + L.phiIt i k v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [phiIt_succ, ih, map_add]; rfl
theorem phiIt_map_zero (i : ZMod n) (k : ℕ) : L.phiIt i k (0 : V) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [phiIt_succ, ih, map_zero]
def phiHom (i : ZMod n) (k : ℕ) : V →+ V where
  toFun := L.phiIt i k
  map_zero' := phiIt_map_zero L i k
  map_add' := phiIt_add L i k
end lat
section hom
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
  {L : Lat B n V} {L' : Lat B n V'} (h : LatHom L L')
end hom
section cuts
variable {n : ℕ} [NeZero n] (Cu : Cuts n)
theorem ex_back (i : ZMod n) : ∃ k : ℕ, i - (k : ZMod n) ∈ Cu.cuts := by
  obtain ⟨c, hc⟩ := Cu.nonempty
  refine ⟨(i - c).val, ?_⟩
  rw [ZMod.natCast_zmod_val]
  simpa using hc
def back (i : ZMod n) : ℕ := Nat.find (ex_back Cu i)
variable {O : Type} [CommRing O] {B : Base O} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V) (j : ℕ) (R : ZMod n → V)
def Efun (i : ZMod n) : V :=
  L.phiIt (i - j - back Cu (i - j) + j) (back Cu (i - j)) (R (i - j - back Cu (i - j)))
end cuts
section more
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
end more
end S1
end Formalism.ExponentWindows.E


