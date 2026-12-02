-- Prove2me | Definitions.hex_f0.hex_97.Def_HodgeComputerFormal_CechDeRham_PurityKunneth
-- name    : HodgeComputerFormal_CechDeRham_PurityKunneth
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:31:21.207435+00:00
-- url     : https://prove2.me/theorems/f097a371-7896-5c03-a124-0151d7dceade
-- title:
--   PurityKunneth: Product Complement Open & Supported Cohomology Vanishing Statements
-- statement:
--   Defines `prodComplementOpen`, `prodComplementOpen_nonempty_cover`, and the modular
--   statement propositions for product-support vanishing and below-degree-2 vanishing.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PurityKunneth.lean

import Definitions.hex_a3.hex_e0.Def_HodgeComputerFormal_CechDeRham_KunnethInductionAPI
import Definitions.hex_36.hex_52.Def_HodgeComputerFormal_CechDeRham_Support2API

/-!
# PurityKunneth: Product Complement Open & Supported Cohomology Vanishing Statements

Defines `prodComplementOpen`, `prodComplementOpen_nonempty_cover`, and the modular
statement propositions for product-support vanishing and below-degree-2 vanishing.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section ProdComplement

variable {K : Type u} [CommRing K]

/-- The open subset `π₁ ⁻¹ᵁ U ⊔ π₂ ⁻¹ᵁ V ⊆ P` whose complement is `(X \ U) × (Y \ V)`. -/
def prodComplementOpen {X Y P : Scheme.{u}} (π₁ : P ⟶ X) (π₂ : P ⟶ Y)
    (U : X.Opens) (V : Y.Opens) : P.Opens :=
  π₁ ⁻¹ᵁ U ⊔ π₂ ⁻¹ᵁ V

/-- `prodComplementOpen D.π₁ D.π₂ U V` admits a finite affine cover whenever `X, Y, U, V` do. -/
lemma prodComplementOpen_nonempty_cover {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : X.Opens) (V : Y.Opens)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hU : Nonempty (FinAffineCover U.toScheme)) (hV : Nonempty (FinAffineCover V.toScheme)) :
    Nonempty (FinAffineCover (prodComplementOpen D.π₁ D.π₂ U V).toScheme) :=
  ⟨((D.restrictLeft U).cover (Classical.choice hU) (Classical.choice hY)).sumOpens
    ((D.restrictRight V).cover (Classical.choice hX) (Classical.choice hV))⟩

end ProdComplement

/-- Excision quasi-isomorphism for `W = W₁ ⊔ W₂` with an open-immersion intersection model `W₁₂`. -/
def PurityKunnethOpenUnionExcProp : Prop :=
  ∀ {K : Type u} [CommRing K] {P W₁₂ : Scheme.{u}} [P.IsSeparated]
    (sP : P ⟶ Spec (CommRingCat.of K)) (W₁ W₂ : P.Opens)
    (j₁ : W₁₂ ⟶ W₁.toScheme) (j₂ : W₁₂ ⟶ W₂.toScheme)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (hcomm : j₂ ≫ W₂.ι = j₁ ≫ W₁.ι)
    (_ : (j₁ ≫ W₁.ι).opensRange = W₁ ⊓ W₂)
    (CovW : FinAffineCover (W₁ ⊔ W₂).toScheme)
    (CovW₁ : FinAffineCover W₁.toScheme)
    (CovW₂ : FinAffineCover W₂.toScheme)
    (CovW₁₂ : FinAffineCover W₁₂)
    (i₁ : Fin CovW₁.m → Fin CovW.m)
    (hi₁ : ∀ k, CovW₁.open_ k ≤ (P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂)) ⁻¹ᵁ CovW.open_ (i₁ k))
    (i₂ : Fin CovW₂.m → Fin CovW.m)
    (hi₂ : ∀ k, CovW₂.open_ k ≤ (P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)) ⁻¹ᵁ CovW.open_ (i₂ k))
    (ρ₁ : Fin CovW₁₂.m → Fin CovW₁.m) (hρ₁ : ∀ k, CovW₁₂.open_ k ≤ j₁ ⁻¹ᵁ CovW₁.open_ (ρ₁ k))
    (ρ₂ : Fin CovW₁₂.m → Fin CovW₂.m) (hρ₂ : ∀ k, CovW₁₂.open_ k ≤ j₂ ⁻¹ᵁ CovW₂.open_ (ρ₂ k))
    (_ : i₂ ∘ ρ₂ = i₁ ∘ ρ₁)
    (hsq : (pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
        (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂ ρ₂ hρ₂).comp
      (pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)) (sY := (W₁ ⊔ W₂).ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂ CovW i₂ hi₂) =
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁ hρ₁).comp
      (pullbackChainMap (f := P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂)) (sY := (W₁ ⊔ W₂).ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₁ CovW i₁ hi₁)),
    (KComplex.fibMap
      (pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)) (sY := (W₁ ⊔ W₂).ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂ CovW i₂ hi₂)
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁ hρ₁)
      hsq).IsQuasiIso

/-- Supported cohomology vanishing on `P \ (W₁ ⊔ W₂)` from vanishing of the iterated fiber `Fib(ψ_P)`. -/
def PurityKunnethOpenUnionVanishProp : Prop :=
  ∀ {K : Type u} [CommRing K] {P W₁₂ : Scheme.{u}} [P.IsSeparated]
    (sP : P ⟶ Spec (CommRingCat.of K)) (W₁ W₂ : P.Opens)
    (j₁ : W₁₂ ⟶ W₁.toScheme) (j₂ : W₁₂ ⟶ W₂.toScheme)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (hcomm : j₂ ≫ W₂.ι = j₁ ≫ W₁.ι)
    (_ : (j₁ ≫ W₁.ι).opensRange = W₁ ⊓ W₂)
    (hP : Nonempty (FinAffineCover P))
    (hW : Nonempty (FinAffineCover (W₁ ⊔ W₂).toScheme))
    (CovP : FinAffineCover P) (CovW₁ : FinAffineCover W₁.toScheme)
    (CovW₂ : FinAffineCover W₂.toScheme) (CovW₁₂ : FinAffineCover W₁₂)
    (ρ₁P : Fin CovW₁.m → Fin CovP.m) (hρ₁P : ∀ k, CovW₁.open_ k ≤ W₁.ι ⁻¹ᵁ CovP.open_ (ρ₁P k))
    (ρ₂P : Fin CovW₂.m → Fin CovP.m) (hρ₂P : ∀ k, CovW₂.open_ k ≤ W₂.ι ⁻¹ᵁ CovP.open_ (ρ₂P k))
    (ρ₁₂_1 : Fin CovW₁₂.m → Fin CovW₁.m)
    (hρ₁₂_1 : ∀ k, CovW₁₂.open_ k ≤ j₁ ⁻¹ᵁ CovW₁.open_ (ρ₁₂_1 k))
    (ρ₁₂_2 : Fin CovW₁₂.m → Fin CovW₂.m)
    (hρ₁₂_2 : ∀ k, CovW₁₂.open_ k ≤ j₂ ⁻¹ᵁ CovW₂.open_ (ρ₁₂_2 k))
    (_ : ρ₂P ∘ ρ₁₂_2 = ρ₁P ∘ ρ₁₂_1)
    (hsq_P : (pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
        (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂ ρ₁₂_2 hρ₁₂_2).comp
      (pullbackChainMap (f := W₂.ι) (sY := sP) rfl CovW₂ CovP ρ₂P hρ₂P) =
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁₂_1 hρ₁₂_1).comp
      (pullbackChainMap (f := W₁.ι) (sY := sP) rfl CovW₁ CovP ρ₁P hρ₁P))
    (n : ℤ),
    Subsingleton ((KComplex.fib (KComplex.fibMap
      (pullbackChainMap (f := W₂.ι) (sY := sP) rfl CovW₂ CovP ρ₂P hρ₂P)
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁₂_1 hρ₁₂_1)
      hsq_P)).H n) →
    Subsingleton (H_dR_support (j := (W₁ ⊔ W₂).ι) (sX := sP) rfl hP hW n)

/-- Pure algebraic Künneth vanishing for the iterated fiber `Fib(Fib(rA ⊗ id) → Fib(rA ⊗ id))`. -/
def PurityKunnethHomAlgProp : Prop :=
  ∀ {K : Type u} [Field K] {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (rA : KChainMap A₁ A₂) (rB : KChainMap B₁ B₂),
    A₁.IsNatSupported → A₂.IsNatSupported → B₁.IsNatSupported → B₂.IsNatSupported →
    ∀ (hsq : (tensorChainMap rA (KChainMap.id B₂)).comp (tensorChainMap (KChainMap.id A₁) rB) =
      (tensorChainMap (KChainMap.id A₂) rB).comp (tensorChainMap rA (KChainMap.id B₁)))
    (a b : ℤ),
    (∀ p : ℤ, p < a → Subsingleton ((KComplex.fib rA).H p)) →
    (∀ q : ℤ, q < b → Subsingleton ((KComplex.fib rB).H q)) →
    ∀ (n : ℤ), n < a + b →
    Subsingleton ((KComplex.fib (KComplex.fibMap (tensorChainMap (KChainMap.id A₁) rB)
      (tensorChainMap (KChainMap.id A₂) rB) hsq)).H n)

/-- Product-support vanishing statement `H_dR_support_vanish_prod`. -/
def PurityKunnethProdProp : Prop :=
  ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : X.Opens) (V : Y.Opens)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P))
    (hU : Nonempty (FinAffineCover U.toScheme)) (hV : Nonempty (FinAffineCover V.toScheme))
    (hW : Nonempty (FinAffineCover (prodComplementOpen D.π₁ D.π₂ U V).toScheme))
    (a b : ℤ),
    (∀ p : ℤ, p < a → Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU p)) →
    (∀ q : ℤ, q < b → Subsingleton (H_dR_support (j := V.ι) (sX := sY) rfl hY hV q)) →
    ∀ n : ℤ, n < a + b →
      Subsingleton (H_dR_support (j := (prodComplementOpen D.π₁ D.π₂ U V).ι) (sX := sP) rfl hP hW n)

/-- Below-degree-2 support vanishing statement `H_dR_support_vanish_below_two`. -/
def PurityKunnethBelowTwoProp : Prop :=
  ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme)),
    Function.Bijective (H_dR_pullback (f := U.ι) (sY := sX) rfl hU hX 0) →
    Function.Injective (H_dR_pullback (f := U.ι) (sY := sX) rfl hU hX 1) →
    ∀ p : ℤ, p < 2 → Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU p)

end HodgeComputer.CechDeRham


