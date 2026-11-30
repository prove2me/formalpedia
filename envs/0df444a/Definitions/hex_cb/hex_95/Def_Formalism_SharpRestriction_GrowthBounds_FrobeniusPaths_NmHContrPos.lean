-- Prove2me | Definitions.hex_cb.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_NmHContrPos
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_NmHContrPos
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:03:29.158074+00:00
-- url     : https://prove2.me/theorems/cb958fe5-c4ab-5b80-b01d-fb2115b1b9b5
-- title:
--   Nm HContr Pos
-- statement:
--   Definitions and structural lemmas for Nm HContr Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/NmHContrPos.lean

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
section Nom
variable {r K : ℕ}
def NmH (c : ℤ) (h : ℕ) (J : Finset (Fin (r + K))) : Prop :=
  (1 ≤ c → J.card = h ∧ (r ≤ h → ∀ a : Fin (r + K), a.val < r → a ∈ J) ∧ (h ≤ r → ∀ a ∈ J, a.val < r)) ∧
  (¬ 1 ≤ c → ∀ a ∈ J, r ≤ a.val)
end Nom
section Dvd
variable {A : Type*} [CommRing A] {k : ℕ}
end Dvd
section StepNom
variable {N r K : ℕ}
end StepNom
section Main
variable {N r K : ℕ}
structure TS {A : Type} [CommRing A] (p : ℕ) (W : A) (c : ℤ) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (pos : Fin N → ℤ)
    (ζ y : Fin N → Fin (r + K) → A) where
  T : ℤ → (Finset (Fin (r + K)) → A) → (Finset (Fin (r + K)) → A)
  step : ∀ (j : ℕ) (h : j < N) (Kv : Finset (Fin (r + K)) → A),
    T (pos ⟨j, h⟩) (colStep c (colH (mu ⟨j, by omega⟩) c) (colH (mu ⟨j + 1, by omega⟩) c) (ζ ⟨j, h⟩) Kv) =
      colStep c (colH (mu ⟨j, by omega⟩) c) (colH (mu ⟨j + 1, by omega⟩) c) (y ⟨j, h⟩) (T (pos ⟨j, h⟩) Kv)
  base : ∀ s J, J ≠ ∅ → T s extOne J = 0
  pw : ∀ (s s' : ℤ) (Kv : Finset (Fin (r + K)) → A) (o : ℕ), s ≤ s' → (∀ J, W ^ o ∣ T s Kv J) → ∀ J,
    W ^ (o * p ^ (s' - s).toNat) ∣ T s' (powC (p ^ (s' - s).toNat) Kv) J ∧
    (W ^ (o + 1) ∣ T s Kv J → W ^ (o * p ^ (s' - s).toNat + 1) ∣ T s' (powC (p ^ (s' - s).toNat) Kv) J ∧
      (s < s' → W ^ (o * p ^ (s' - s).toNat + 2) ∣ T s' (powC (p ^ (s' - s).toNat) Kv) J))
  inv : ∀ (s : ℤ) (Kv : Finset (Fin (r + K)) → A) (o : ℕ), (∀ J, W ^ o ∣ T s Kv J) → ∀ J, W ^ o ∣ Kv J
end Main
end Formalism.MainNotions.LemmaBAlt


