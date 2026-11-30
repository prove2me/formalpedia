-- Prove2me | solution 1 for Formalism.ExponentWindows.G.PT.rho_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:39:33.312106+00:00
-- url     : https://prove2.me/submissions/a4546490-118e-472e-bd89-5de9f0f228bd

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners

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
open Formalism.ExponentWindows.G.PT
variable {O : Type} [CommRing O] {B : E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  {S : E.LevelData L c ell Λ r} {LL : Type} [Field LL] [Algebra O LL]
  {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.PT
theorem _root_.solution (R : LevelModel S LL Ks Δ D) (hb : R.K1b) (hu : R.UnitsAt) (s : ℕ) (hs : s < ell)
    (a : ℕ → ℕ) : ∃ ε : (PowerSeries (Ks s))ˣ,
      R.ρ s (∏ s' ∈ Finset.range ell, B.p s' ^ a s') =
        (ε : PowerSeries (Ks s)) * PowerSeries.X ^ a s := by
  obtain ⟨ε, hε⟩ := hb s hs
  have h1 : IsUnit (R.ρ s (∏ s' ∈ (Finset.range ell).erase s, B.p s' ^ a s')) := by
    rw [map_prod]
    refine IsUnit.prod_iff.2 fun s' hs' => ?_
    rw [map_pow]
    exact ((hu s hs).2 s' (Finset.mem_range.1 (Finset.mem_of_mem_erase hs'))
      (Finset.ne_of_mem_erase hs')).pow _
  refine ⟨ε ^ a s * h1.unit, ?_⟩
  rw [← Finset.mul_prod_erase (Finset.range ell) (fun s' => B.p s' ^ a s') (Finset.mem_range.2 hs),
    map_mul, map_pow, hε, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  ring
end Formalism.ExponentWindows.G.PT
