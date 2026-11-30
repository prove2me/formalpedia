-- Prove2me | Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:45:06.184801+00:00
-- url     : https://prove2.me/theorems/dfbc4afb-bdaa-5dff-ae59-da18cadf88d5
-- title:
--   Partners
-- statement:
--   Definitions and structural lemmas for Partners, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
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
namespace XDivisibilityOfActions
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
section ring
variable {O : Type} [CommRing O]
end ring
section lat
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
end lat
end XDivisibilityOfActions
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
namespace XDivisibilityOfActions
section lev
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  (S : LevelData L c ell Λ r)
end lev
end XDivisibilityOfActions
open XDivisibilityOfActions
namespace XDivisibilityOfActions
section ring2
variable {O : Type} [CommRing O]
end ring2
section lat2
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
end lat2
section lev2
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  (S : LevelData L c ell Λ r)
def bv (O : Type) [CommRing O] {r : ℕ} (k : Fin r) : Fin r → PowerSeries O :=
  fun j => if k = j then 1 else 0
end lev2
end XDivisibilityOfActions
open XDivisibilityOfActions
namespace XDivisibilityOfActions
section hinv
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
def fr (B : Base O) (k : ℕ) (e : V) (d : ℕ → V) : V :=
  B.lc ^ hhA B.ℓ k • e +
    ∑ t ∈ Finset.Ico 1 (k + 1), (B.lc ^ (hhA B.ℓ k - hhA B.ℓ t) * X ^ t) • d t
def semilinearMatrixLattice (B : Base O) (n : ℕ) {r : ℕ} (Gi : Matrix (Fin r) (Fin r) (PowerSeries O)) :
    Lat B n (Fin r → PowerSeries O) where
  φ _ := 0
  γ _ :=
    { toFun := fun y => Gi.mulVec fun m => B.γ (y m)
      map_zero' := by
        have : (fun m => B.γ ((0 : Fin r → PowerSeries O) m)) = 0 := by
          funext m
          simp
        rw [this, Matrix.mulVec_zero]
      map_add' := fun y z => by
        have : (fun m => B.γ ((y + z) m)) = (fun m => B.γ (y m)) + fun m => B.γ (z m) := by
          funext m
          simp
        rw [this, Matrix.mulVec_add] }
  φ_semi := fun _ _ _ => by simp
  γ_semi := fun _ a v => by
    change Gi.mulVec (fun m => B.γ ((a • v) m)) = B.γ a • Gi.mulVec (fun m => B.γ (v m))
    rw [← Matrix.mulVec_smul]
    congr 1
    funext m
    simp
  comm := fun _ _ => by rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero]
  N _ := ⊤
end hinv
end XDivisibilityOfActions
open XDivisibilityOfActions
end Formalism.ExponentWindows.E
namespace Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace PT
section lin
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
end lin
section model
variable {O : Type} [CommRing O] {B : E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  {S : E.LevelData L c ell Λ r} {LL : Type} [Field LL] [Algebra O LL]
  {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D]
end model
end PT
open PT
end Formalism.ExponentWindows.G


