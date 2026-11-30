-- Prove2me | Definitions.hex_e2.hex_20.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_GammaSubOneInvariants
-- name    : Formalism_WachLatticeTwists_HerrComplexInjectivity_GammaSubOneInvariants
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T20:37:24.652862+00:00
-- url     : https://prove2.me/theorems/e220f0b3-3394-5f67-89cf-8f02518d2e03
-- title:
--   Gamma Sub One Invariants
-- statement:
--   Definitions and structural lemmas for Gamma Sub One Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/GammaSubOneInvariants.lean

import Definitions.hex_ff.hex_68.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_ExtInputNA
import Definitions.hex_78.hex_1f.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatInvWach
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
def StatInvSES : Prop :=
  ∀ (O A A₀ : Type) [CommRing O] [CommRing A] [Algebra O A] [CommRing A₀] [Algebra O A₀]
    (S : HidaSetting O A) (B : Base O A₀) (Δ : Type) [Group Δ] [Fintype Δ] [MulSemiringAction Δ A]
    (IB : InvBase S B Δ) (ι : Type) (pr : Equiv.Perm ι) (D₀ D₁ D₂ : Type)
    [AddCommGroup D₀] [Module A D₀] [Module O D₀] [IsScalarTower O A D₀]
    [AddCommGroup D₁] [Module A D₁] [Module O D₁] [IsScalarTower O A D₁]
    [AddCommGroup D₂] [Module A D₂] [Module O D₂] [IsScalarTower O A D₂]
    (W₀ : NData S ι pr D₀) (W₁ : NData S ι pr D₁) (W₂ : NData S ι pr D₂) (E : NSES W₀ W₁ W₂)
    (ρ₀ : ι → Δ →* Module.End O D₀) (ρ₁ : ι → Δ →* Module.End O D₁)
    (ρ₂ : ι → Δ →* Module.End O D₂) (M₀ : ℕ) (D₀' D₁' D₂' : Type)
    [AddCommGroup D₀'] [Module A₀ D₀'] [Module O D₀'] [IsScalarTower O A₀ D₀']
    [AddCommGroup D₁'] [Module A₀ D₁'] [Module O D₁'] [IsScalarTower O A₀ D₁']
    [AddCommGroup D₂'] [Module A₀ D₂'] [Module O D₂'] [IsScalarTower O A₀ D₂']
    (V₀ : WachMod B M₀ D₀') (V₁ : WachMod B M₀ D₁') (V₂ : WachMod B M₀ D₂')
    (J₀ : InvMod IB W₀ ρ₀ V₀) (J₁ : InvMod IB W₁ ρ₁ V₁) (J₂ : InvMod IB W₂ ρ₂ V₂),
    J₀.Compat → J₁.Compat → J₂.Compat →
    (∀ i d x, E.ι.f i (ρ₀ i d x) = ρ₁ i d (E.ι.f i x)) →
    (∀ i d x, E.π.f i (ρ₁ i d x) = ρ₂ i d (E.π.f i x)) →
    (∀ i x, E.ι.f i x ∈ W₁.N i → x ∈ W₀.N i) →
    ∃ Sq : SES V₀ V₁ V₂, (∀ x i, J₁.j (Sq.ι.f x) i = E.ι.f i (J₀.j x i)) ∧
      (∀ x i, J₂.j (Sq.π.f x) i = E.π.f i (J₁.j x i))
def IsInv {O A A₀ : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing A₀] [Algebra O A₀]
    {S : HidaSetting O A} {B : Base O A₀} {Δ : Type} [Group Δ] [Fintype Δ] [MulSemiringAction Δ A]
    (IB : InvBase S B Δ) {ι : Type} {pr : Equiv.Perm ι} {D : Type} [AddCommGroup D] [Module A D]
    [Module O D] [IsScalarTower O A D] (W : NData S ι pr D) (ρ : ι → Δ →* Module.End O D)
    {D' : Type} [AddCommGroup D'] [Module A₀ D'] [Module O D'] [IsScalarTower O A₀ D']
    (j : D' →ₗ[O] (ι → D)) (φ' γ' : D' →ₗ[O] D') : Prop :=
  Function.Injective j ∧ (∀ (a : A₀) (x : D') (i : ι), j (a • x) i = IB.j a • j x i) ∧
  (∀ x : ι → D, (∀ i d, ρ i d (x i) = x i) ↔ ∃ x', j x' = x) ∧
  (∀ x i, j (φ' x) i = W.φ i (j x (pr i))) ∧ (∀ x i, j (γ' x) i = W.γ i (j x i)) ∧
  (∀ i d (a : A) x, ρ i d (a • x) = (d • a) • ρ i d x)
def GammaSubOneInvariants {O A A₀ : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing A₀] [Algebra O A₀]
    {S : HidaSetting O A} {B : Base O A₀} {Δ : Type} [Group Δ] [Fintype Δ] [MulSemiringAction Δ A]
    (IB : InvBase S B Δ) {ι : Type} {pr : Equiv.Perm ι} {D : Type} [AddCommGroup D] [Module A D]
    [Module O D] [IsScalarTower O A D] (W : NData S ι pr D) (ρ : ι → Δ →* Module.End O D) : Prop :=
  ∀ x : ι → D, (∀ i, x i ∈ W.N i) → (∀ i d, ρ i d (x i) = x i) →
    ∃ x' : ι → D, (∀ i, x' i ∈ W.N i) ∧ (∀ i d, ρ i d (x' i) = x' i) ∧
      ∀ i, W.γ i (x i) - x i = IB.j B.X • x' i
end Formalism.RepresentationBoundsCohomology.JN


