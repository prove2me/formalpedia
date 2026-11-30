-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pr_dv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:01:02.601229+00:00
-- url     : https://prove2.me/submissions/408d86e8-4367-427f-81c0-36a3d025d516

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_bc.hex_57.Thm_Formalism_ExponentWindows_G_xi_module_structure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {O : Type} [CommRing O] {B : E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  {S : E.LevelData L c ell Λ r} {LL : Type} [Field LL] [Algebra O LL]
  {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (R : LevelModel S LL Ks Δ D) (hb : R.K1b) (s : ℕ) (hs : s < ell) (g : ℕ)
    (X : ℤ → Submodule LL D) (hX : Monotone X) (e : S.Lv) :
    R.pr s (B.p s ^ g • e) ∈ Xi (Ks s) X ↔ tp (Ks s) (g : ℤ) • R.pr s e ∈ Xi (Ks s) X := by
  obtain ⟨ε, hε⟩ := hb s hs
  have hM : ∀ (a : PowerSeries (Ks s)) (f : Amb LL (Ks s) D), f ∈ Xi (Ks s) X →
      HahnSeries.ofPowerSeries ℤ (Ks s) a • f ∈ Xi (Ks s) X :=
    fun a f hf => xi_module_structure LL (Ks s) D X hX a f hf
  have hX' : HahnSeries.ofPowerSeries ℤ (Ks s) (PowerSeries.X ^ g) = tp (Ks s) (g : ℤ) := by
    first
      | exact HahnSeries.ofPowerSeries_X_pow g
      | simp [tp, HahnSeries.ofPowerSeries_X_pow]
      | (rw [map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]
         simp [tp])
  have key : R.pr s (B.p s ^ g • e) = HahnSeries.ofPowerSeries ℤ (Ks s) ((ε : PowerSeries (Ks s)) ^ g) •
      (tp (Ks s) (g : ℤ) • R.pr s e) := by
    rw [R.pr_smul, map_pow, hε, mul_pow, map_mul, mul_smul, hX']
  have hinv : HahnSeries.ofPowerSeries ℤ (Ks s) ((↑ε⁻¹ : PowerSeries (Ks s)) ^ g) *
      HahnSeries.ofPowerSeries ℤ (Ks s) ((ε : PowerSeries (Ks s)) ^ g) = 1 := by
    rw [← map_mul, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, map_one]
  rw [key]
  constructor
  · intro h
    have := hM ((↑ε⁻¹ : PowerSeries (Ks s)) ^ g) _ h
    rwa [← mul_smul, hinv, one_smul] at this
  · intro h
    exact hM _ _ h
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
