-- Prove2me | Definitions.hex_c8.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:36:04.874589+00:00
-- url     : https://prove2.me/theorems/c8ef55ed-ad28-5cf9-873f-8dafc7c511ed
-- title:
--   Rho Sum Bound Of Maps Splitting
-- statement:
--   Definitions and structural lemmas for Rho Sum Bound Of Maps Splitting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoSumBoundOfMapsSplitting.lean

import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
def BlockSplit : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (J : Type) [Fintype J] (n : ℕ) (z : O), z ≠ 0 →
    ∀ A : J → Matrix (Fin n) (Fin n) O, ∑ j, A j = z • (1 : Matrix (Fin n) (Fin n) O) →
      ∃ ν : J → ℕ, n ≤ ∑ j, ν j ∧ ∀ j, ∃ (P : Matrix (Fin (ν j)) (Fin n) O) (Q : Matrix (Fin n) (Fin (ν j)) O),
        P * A j * Q = z • (1 : Matrix (Fin (ν j)) (Fin (ν j)) O)
def RhoSumLatticeMaps : Prop :=
  ∀ (p n' : ℕ) (R : RS p n') (m : ℕ), 2 ≤ m → ∀ (TT : Finset (Fin n')) (a : ℕ) (A B : TT → ℕ),
    (∀ s, A s + B s + 1 ≤ 8 * a) →
    ∃ (io : ∀ j : TT → ℕ, Vsp R.Kf (flatW m (fun s => A s - j s) (fun s => B s - j s)) →ₗ[R.Kf]
        VHH (m := m) R.Kf TT (ex A) (ex B))
      (pr : ∀ j : TT → ℕ, VHH (m := m) R.Kf TT (ex A) (ex B) →ₗ[R.Kf]
        Vsp R.Kf (flatW m (fun s => A s - j s) (fun s => B s - j s))),
      (∀ x, ∑ j ∈ Fintype.piFinset (fun s : TT => Finset.range (min (A s) (B s) + 1)), io j (pr j x) = x) ∧
      ∀ (t c : ℕ) (e : Edge R.W R.Qq (m + 1)), IsEdge p n' 1 e →
        ∀ j ∈ Fintype.piFinset (fun s : TT => Finset.range (min (A s) (B s) + 1)),
        (∀ x ∈ CCe p R.ι R.σ R.w TT (ex A) (ex B) t c e,
          ((p : R.Kf) ^ (TT.card * ⌈((m : ℝ) + 2) * lgA p a m⌉₊)) • pr j x ∈
            CCL R (flatW m (fun s => A s - j s) (fun s => B s - j s)) t c e) ∧
        (∀ Φ ∈ CCe' p R.ι R.σ R.w TT (ex A) (ex B) t c e,
          ((p : R.Kf) ^ (((2 * (TT.card * ⌈((m : ℝ) + 2) * lgA p a m⌉₊) : ℕ) : ℤ) + AHH TT (ex A) (ex B) -
              Ar 1 (flatW m (fun s => A s - j s) (fun s => B s - j s)))) • (Φ ∘ₗ io j) ∈
            CCL' R (flatW m (fun s => A s - j s) (fun s => B s - j s)) t c e)
end Formalism.MainNotions.flipOneThree.Pf
end


