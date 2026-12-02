-- Prove2me | Definitions.hex_03.hex_0a.Def_HodgeComputerFormal_CechDeRham_Kunneth
-- name    : HodgeComputerFormal_CechDeRham_Kunneth
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:31:29.885519+00:00
-- url     : https://prove2.me/theorems/030a4805-0485-5f74-ba1a-678260146bfa
-- title:
--   Kunneth: Canonical Algebraic de Rham Künneth Isomorphism
-- statement:
--   Defines `totTensorMap`, `HdRTensor`, `kunnethCoverMap`, `H_dR_kunnethMap`,
--   `H_dR_kunnethMap_bijective`, `H_dR_kunnethEquiv`, and the bundled cover-independence and
--   naturality laws `KunnethLawsBundle`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Kunneth.lean

import Definitions.hex_a3.hex_e0.Def_HodgeComputerFormal_CechDeRham_KunnethInductionAPI
import Definitions.hex_33.hex_45.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraAPI

/-!
# Kunneth: Canonical Algebraic de Rham Künneth Isomorphism

Defines `totTensorMap`, `HdRTensor`, `kunnethCoverMap`, `H_dR_kunnethMap`,
`H_dR_kunnethMap_bijective`, `H_dR_kunnethEquiv`, and the bundled cover-independence and
naturality laws `KunnethLawsBundle`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section TotTensor

variable {K : Type u} [CommRing K]

/-- Bidegree-wise tensor product `⊕_{p+q=n} f_p ⊗ g_q` of graded linear maps, on the
Pi-type model `∀ p q, PLift (p + q = n) → M_p ⊗ N_q` of `⊕_{p+q=n} M_p ⊗ N_q`. -/
def totTensorMap {M₁ M₂ N₁ N₂ : ℕ → Type u}
    [∀ p, AddCommGroup (M₁ p)] [∀ p, Module K (M₁ p)]
    [∀ p, AddCommGroup (M₂ p)] [∀ p, Module K (M₂ p)]
    [∀ q, AddCommGroup (N₁ q)] [∀ q, Module K (N₁ q)]
    [∀ q, AddCommGroup (N₂ q)] [∀ q, Module K (N₂ q)]
    (f : ∀ p, M₁ p →ₗ[K] M₂ p) (g : ∀ q, N₁ q →ₗ[K] N₂ q) (n : ℕ) :
    (∀ p q : ℕ, PLift (p + q = n) → M₁ p ⊗[K] N₁ q) →ₗ[K]
      (∀ p q : ℕ, PLift (p + q = n) → M₂ p ⊗[K] N₂ q) where
  toFun z p q h := TensorProduct.map (f p) (g q) (z p q h)
  map_add' z w := by
    funext p q h
    exact map_add _ _ _
  map_smul' r z := by
    funext p q h
    exact map_smul (TensorProduct.map (f p) (g q)) r (z p q h)

section

variable {M₁ M₂ M₃ N₁ N₂ N₃ : ℕ → Type u}
  [∀ p, AddCommGroup (M₁ p)] [∀ p, Module K (M₁ p)]
  [∀ p, AddCommGroup (M₂ p)] [∀ p, Module K (M₂ p)]
  [∀ p, AddCommGroup (M₃ p)] [∀ p, Module K (M₃ p)]
  [∀ q, AddCommGroup (N₁ q)] [∀ q, Module K (N₁ q)]
  [∀ q, AddCommGroup (N₂ q)] [∀ q, Module K (N₂ q)]
  [∀ q, AddCommGroup (N₃ q)] [∀ q, Module K (N₃ q)]

lemma totTensorMap_apply (f : ∀ p, M₁ p →ₗ[K] M₂ p) (g : ∀ q, N₁ q →ₗ[K] N₂ q) (n : ℕ)
    (z : ∀ p q : ℕ, PLift (p + q = n) → M₁ p ⊗[K] N₁ q) (p q : ℕ) (h : PLift (p + q = n)) :
    totTensorMap f g n z p q h = TensorProduct.map (f p) (g q) (z p q h) :=
  rfl

lemma totTensorMap_comp (f₂ : ∀ p, M₂ p →ₗ[K] M₃ p) (g₂ : ∀ q, N₂ q →ₗ[K] N₃ q)
    (f₁ : ∀ p, M₁ p →ₗ[K] M₂ p) (g₁ : ∀ q, N₁ q →ₗ[K] N₂ q) (n : ℕ) :
    totTensorMap f₂ g₂ n ∘ₗ totTensorMap f₁ g₁ n =
      totTensorMap (fun p => f₂ p ∘ₗ f₁ p) (fun q => g₂ q ∘ₗ g₁ q) n := by
  refine LinearMap.ext fun z => ?_
  funext p q h
  change TensorProduct.map (f₂ p) (g₂ q) (TensorProduct.map (f₁ p) (g₁ q) (z p q h)) =
    TensorProduct.map (f₂ p ∘ₗ f₁ p) (g₂ q ∘ₗ g₁ q) (z p q h)
  rw [TensorProduct.map_comp, LinearMap.comp_apply]

lemma totTensorMap_id (n : ℕ) :
    totTensorMap (fun p => (LinearMap.id : M₁ p →ₗ[K] M₁ p))
      (fun q => (LinearMap.id : N₁ q →ₗ[K] N₁ q)) n = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  funext p q h
  change TensorProduct.map LinearMap.id LinearMap.id (z p q h) = z p q h
  rw [TensorProduct.map_id, LinearMap.id_apply]

end

end TotTensor

section CoverIsoSelf

variable {K : Type u} [CommRing K]

lemma H_dR_equiv_choice {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (n : ℤ) :
    H_dR_equiv sX hX (Classical.choice hX) n = LinearEquiv.refl K _ :=
  coverIso_self sX _ n

/-- Product data transfers the existence of a finite affine cover from the factors to `P`. -/
lemma KProdData.nonempty_cover {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) : Nonempty (FinAffineCover P) :=
  ⟨D.cover (Classical.choice hX) (Classical.choice hY)⟩

end CoverIsoSelf

section HdR

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
  [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]

/-- The domain `⊕_{p+q=n} H^p_dR(X) ⊗_K H^q_dR(Y)` of the Künneth map. -/
abbrev HdRTensor (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X))
    (sY : Y ⟶ Spec (CommRingCat.of K)) (hY : Nonempty (FinAffineCover Y)) (n : ℕ) : Type u :=
  ∀ p q : ℕ, PLift (p + q = n) → H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q)

/-- The Künneth map computed with the finite affine covers `U` of `X` and `V` of `Y`. -/
def kunnethCoverMap (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U : FinAffineCover X) (V : FinAffineCover Y) (n : ℕ) :
    HdRTensor sX hX sY hY n →ₗ[K] H_dR sP hP (Int.ofNat n) :=
  (H_dR_equiv sP hP (D.cover U V) (Int.ofNat n)).toLinearMap ∘ₗ
    (kunnethChainMap D U V).mapH (Int.ofNat n) ∘ₗ
    kunnethAlgMap (cechDeRhamComplex sX U) (cechDeRhamComplex sY V)
      (cechDeRhamComplex_isNatSupported sX U) (cechDeRhamComplex_isNatSupported sY V) n ∘ₗ
    totTensorMap (fun p => (H_dR_equiv sX hX U (Int.ofNat p)).symm.toLinearMap)
      (fun q => (H_dR_equiv sY hY V (Int.ofNat q)).symm.toLinearMap) n

/-- **Canonical Künneth map** `⊕_{p+q=n} H^p_dR(X) ⊗_K H^q_dR(Y) → H^n_dR(P)`. -/
def H_dR_kunnethMap (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ) :
    HdRTensor sX hX sY hY n →ₗ[K] H_dR sP hP (Int.ofNat n) :=
  (H_dR_equiv sP hP (D.cover (Classical.choice hX) (Classical.choice hY)) (Int.ofNat n)).toLinearMap ∘ₗ
    (kunnethChainMap D (Classical.choice hX) (Classical.choice hY)).mapH (Int.ofNat n) ∘ₗ
    kunnethAlgMap (cechDeRhamComplex sX (Classical.choice hX))
      (cechDeRhamComplex sY (Classical.choice hY))
      (cechDeRhamComplex_isNatSupported sX _) (cechDeRhamComplex_isNatSupported sY _) n

theorem H_dR_kunnethMap_bijective (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ) :
    Function.Bijective (H_dR_kunnethMap D hX hY hP n) := by
  unfold H_dR_kunnethMap
  exact (H_dR_equiv sP hP (D.cover (Classical.choice hX) (Classical.choice hY))
      (Int.ofNat n)).bijective.comp
    ((kunnethChainMap_isQuasiIso D (Classical.choice hX) (Classical.choice hY) (Int.ofNat n)).comp
      (kunnethAlgMap_bijective (cechDeRhamComplex sX (Classical.choice hX))
        (cechDeRhamComplex sY (Classical.choice hY))
        (cechDeRhamComplex_isNatSupported sX _) (cechDeRhamComplex_isNatSupported sY _) n))

/-- **Künneth isomorphism** `⊕_{p+q=n} H^p_dR(X) ⊗_K H^q_dR(Y) ≃ H^n_dR(P)`. -/
def H_dR_kunnethEquiv (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ) :
    HdRTensor sX hX sY hY n ≃ₗ[K] H_dR sP hP (Int.ofNat n) :=
  LinearEquiv.ofBijective (H_dR_kunnethMap D hX hY hP n) (H_dR_kunnethMap_bijective D hX hY hP n)

lemma H_dR_kunnethEquiv_apply (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ)
    (z : HdRTensor sX hX sY hY n) :
    H_dR_kunnethEquiv D hX hY hP n z = H_dR_kunnethMap D hX hY hP n z :=
  rfl

end HdR

/-- Bundled cover-independence and naturality laws for `H_dR_kunnethMap`. -/
structure KunnethLawsBundle : Prop where
  H_dR_kunnethMap_eq_choice : ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ),
    H_dR_kunnethMap D hX hY hP n =
      kunnethCoverMap D hX hY hP (Classical.choice hX) (Classical.choice hY) n
  kunnethCoverMap_natural : ∀ {K : Type u} [Field K] {X Y P X' Y' P' : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} {sX' : X' ⟶ Spec (CommRingCat.of K)}
    {sY' : Y' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    [X'.IsSeparated] [Y'.IsSeparated] [P'.IsSeparated]
    {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hX' : Nonempty (FinAffineCover X')) (hY' : Nonempty (FinAffineCover Y'))
    (hP' : Nonempty (FinAffineCover P')) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U' : FinAffineCover X') (U : FinAffineCover X)
    (V' : FinAffineCover Y') (V : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m), (∀ i, U'.open_ i ≤ F.fX ⁻¹ᵁ U.open_ (ρU i)) →
    ∀ (ρV : Fin V'.m → Fin V.m), (∀ i, V'.open_ i ≤ F.fY ⁻¹ᵁ V.open_ (ρV i)) → ∀ (n : ℕ),
    H_dR_pullback F.hP hP' hP (Int.ofNat n) ∘ₗ kunnethCoverMap D hX hY hP U V n =
      kunnethCoverMap D' hX' hY' hP' U' V' n ∘ₗ
        totTensorMap (fun p => H_dR_pullback F.hX hX' hX (Int.ofNat p))
          (fun q => H_dR_pullback F.hY hY' hY (Int.ofNat q)) n
  kunnethCoverMap_eq : ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U₁ U₂ : FinAffineCover X) (V₁ V₂ : FinAffineCover Y) (n : ℕ),
    kunnethCoverMap D hX hY hP U₁ V₁ n = kunnethCoverMap D hX hY hP U₂ V₂ n
  H_dR_kunnethMap_eq_cover : ∀ {K : Type u} [Field K] {X Y P : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U : FinAffineCover X) (V : FinAffineCover Y) (n : ℕ),
    H_dR_kunnethMap D hX hY hP n =
      (H_dR_equiv sP hP (D.cover U V) (Int.ofNat n)).toLinearMap ∘ₗ
        (kunnethChainMap D U V).mapH (Int.ofNat n) ∘ₗ
        kunnethAlgMap (cechDeRhamComplex sX U) (cechDeRhamComplex sY V)
          (cechDeRhamComplex_isNatSupported sX U) (cechDeRhamComplex_isNatSupported sY V) n ∘ₗ
        totTensorMap (fun p => (H_dR_equiv sX hX U (Int.ofNat p)).symm.toLinearMap)
          (fun q => (H_dR_equiv sY hY V (Int.ofNat q)).symm.toLinearMap) n
  H_dR_kunnethMap_natural : ∀ {K : Type u} [Field K] {X Y P X' Y' P' : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} {sX' : X' ⟶ Spec (CommRingCat.of K)}
    {sY' : Y' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    [X'.IsSeparated] [Y'.IsSeparated] [P'.IsSeparated]
    {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hX' : Nonempty (FinAffineCover X')) (hY' : Nonempty (FinAffineCover Y'))
    (hP' : Nonempty (FinAffineCover P')) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ),
    H_dR_pullback F.hP hP' hP (Int.ofNat n) ∘ₗ H_dR_kunnethMap D hX hY hP n =
      H_dR_kunnethMap D' hX' hY' hP' n ∘ₗ
        totTensorMap (fun p => H_dR_pullback F.hX hX' hX (Int.ofNat p))
          (fun q => H_dR_pullback F.hY hY' hY (Int.ofNat q)) n

end HodgeComputer.CechDeRham


