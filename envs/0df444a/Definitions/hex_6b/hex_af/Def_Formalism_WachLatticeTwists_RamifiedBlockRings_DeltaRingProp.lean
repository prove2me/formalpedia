-- Prove2me | Definitions.hex_6b.hex_af.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_DeltaRingProp
-- name    : Formalism_WachLatticeTwists_RamifiedBlockRings_DeltaRingProp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:36:35.850891+00:00
-- url     : https://prove2.me/theorems/6baf1b9f-41eb-4a5d-ab9d-66d269ceb128
-- title:
--   Delta Ring Prop
-- statement:
--   Definitions and structural lemmas for Delta Ring Prop, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/DeltaRingProp.lean

import Definitions.hex_9f.hex_5f.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_DistinctEigenvalueCornerPerturbation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
def DeltaRingProp : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (X d G : Type)
    [Fintype d] [DecidableEq d] [Group G] (t : ℕ) (bl : d → Fin (t + 1)) (T : Subalgebra O (X → O))
    (r₀ : G →* (X → Matrix d d O)) (π : X) (χ₁ ε : G →* Oˣ) (g₀ : G) (eB e₁ s : X → Matrix d d O)
    (D : RingData O X d G t bl), RingDef O T r₀ π χ₁ ε g₀ eB e₁ s D →
    ∀ (ℓ : ℕ), ℓ.Prime → ¬ IsUnit (ℓ : O) → ∀ s₀ : ℕ, 1 ≤ s₀ → (ℓ = 2 → 2 ≤ s₀) →
    ∀ y : Oˣ, ((ε g₀ : Oˣ) : O) - 1 = (ℓ : O) ^ s₀ * (y : O) →
    let eO : ℕ∞ := Module.length O (O ⧸ Ideal.span {(ℓ : O)})
    IsDiscreteValuationRing.addVal O D.δO =
      eO * ((∑ i ∈ Finset.Ioo 0 t, (s₀ + padicValNat ℓ i) : ℕ) : ℕ∞) ∧
    IsDiscreteValuationRing.addVal O D.δO ≤ eO * ((t * s₀ + padicValNat ℓ t.factorial : ℕ) : ℕ∞)
end Formalism.RepresentationBoundsCohomology.ringDataObjects


