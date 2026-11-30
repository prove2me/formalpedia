-- Prove2me | Definitions.hex_78.hex_1f.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatInvWach
-- name    : Formalism_WachLatticeTwists_HerrComplexInjectivity_StatInvWach
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T19:59:09.086809+00:00
-- url     : https://prove2.me/theorems/781f9f87-a1d1-5a99-a733-358553d6795e
-- title:
--   Stat Inv Wach
-- statement:
--   Definitions and structural lemmas for Stat Inv Wach, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/StatInvWach.lean

import Definitions.hex_43.hex_9b.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatementA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
def StatInvWach : Prop :=
  ∀ (O A A₀ : Type) [CommRing O] [CommRing A] [Algebra O A] [CommRing A₀] [Algebra O A₀]
    (S : HidaSetting O A) (B : Base O A₀) (Δ : Type) [Group Δ] [Fintype Δ] [MulSemiringAction Δ A]
    (IB : InvBase S B Δ) (ι : Type) (pr : Equiv.Perm ι) (D : Type) [AddCommGroup D] [Module A D]
    [Module O D] [IsScalarTower O A D] (W : NData S ι pr D) (ρ : ι → Δ →* Module.End O D)
    (M h : ι → ℕ) (M₀ : ℕ) (D' : Type) [AddCommGroup D'] [Module A₀ D'] [Module O D']
    [IsScalarTower O A₀ D'] (j : D' →ₗ[O] (ι → D)) (φ' γ' : D' →ₗ[O] D'),
    S.s = 1 → DeltaRing IB → B.GammaQ → W.P5 M h → (∀ i, M i ≤ M₀) →
    Function.Injective j → (∀ (a : A₀) (x : D') (i : ι), j (a • x) i = IB.j a • j x i) →
    (∀ x : ι → D, (∀ i d, ρ i d (x i) = x i) ↔ ∃ x', j x' = x) →
    (∀ x i, j (φ' x) i = W.φ i (j x (pr i))) → (∀ x i, j (γ' x) i = W.γ i (j x i)) →
    (∀ i d (a : A) x, ρ i d (a • x) = (d • a) • ρ i d x) →
    (∀ x : ι → D, (∀ i, x i ∈ W.N i) → (∀ i d, ρ i d (x i) = x i) →
      ∃ x' : ι → D, (∀ i, x' i ∈ W.N i) ∧ (∀ i d, ρ i d (x' i) = x' i) ∧
        ∀ i, W.γ i (x i) - x i = IB.j B.X • x' i) →
    ∃ (V : WachMod B M₀ D') (J : InvMod IB W ρ V), J.j = j ∧ V.φ = φ' ∧ V.γ = γ'
end Formalism.RepresentationBoundsCohomology.JN


