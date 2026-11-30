-- Prove2me | Definitions.hex_6e.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ModelIdentificationOfExplicitMap
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ModelIdentificationOfExplicitMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:36:58.143167+00:00
-- url     : https://prove2.me/theorems/6ed8a01f-6fa1-578c-a75f-fdba1d0fcdcf
-- title:
--   Model Identification Of Explicit Map
-- statement:
--   Definitions and structural lemmas for Model Identification Of Explicit Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ModelIdentificationOfExplicitMap.lean

import Definitions.hex_82.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DeltaPsiH
import Definitions.hex_b2.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoLatLeTwoSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
def TiePsi : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (m : ℕ), 2 ≤ m →
    Function.Injective (PsiXY R.Kf m) ∧
    (∀ (P Q : ℕ) x, x ∈ twoSp R.Kf m P Q ↔ ∃ f ∈ PolAB R.Kf (m + 1) P Q, PsiXY R.Kf m f = x) ∧
    (∀ (a b : ℕ) y, y ∈ dualWeyl R.Kf (m + 1) (m + 1) (nuOf (wtPQ m a b)) ↔
      ∃ f ∈ PolAB R.Kf (m + 1) a b, deltaB R.Kf m (PsiXY R.Kf m f) = y) ∧
    (∀ (a b : ℕ), ∀ f ∈ PolAB R.Kf (m + 1) a b, deltaB R.Kf m (PsiXY R.Kf m f) = 0 →
      ∃ G ∈ PolAB R.Kf (m + 1) (a - 1) (b - 1), f = hXY R.Kf (m + 1) * G) ∧
    ∀ Λ : Submodule R.O (Fin (m + 1) → R.Kf), IsLattice R.O Λ →
      ∃ g' : GL (Fin (m + 1)) R.Kf,
        (∀ (P Q : ℕ), ∀ f ∈ PolAB R.Kf (m + 1) P Q,
          PsiXY R.Kf m f ∈ twoLat R.O m P Q Λ ↔ f ∈ latOf g' (GaussLat R.Ov.toSubring)) ∧
        (∀ (a b : ℕ) y, y ∈ H0 R.O m (wtPQ m a b) Λ ↔
          ∃ f ∈ PolAB R.Kf (m + 1) a b, f ∈ latOf g' (GaussLat R.Ov.toSubring) ∧
            deltaB R.Kf m (PsiXY R.Kf m f) = y)
end Formalism.MainNotions.flipOneThree.Pf
end


