-- Prove2me | Definitions.hex_66.hex_4b.Def_HodgeComputerFormal_CechDeRham_Complex
-- name    : HodgeComputerFormal_CechDeRham_Complex
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:07:02.631595+00:00
-- url     : https://prove2.me/theorems/664be877-5161-5ad3-ab14-f96d8b1e2e41
-- title:
--   # Part 5: Canonical `H_dR` and Functorial Pullback -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_Complex` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Complex.lean

import Definitions.hex_0f.hex_57.Def_HodgeComputerFormal_CechDeRham_Complex2
import Theorems.hex_f2.hex_52.Thm_HodgeComputer_Formal_CechDeRham_complex_doubleCech_swap_comm
import Theorems.hex_ce.hex_9b.Thm_HodgeComputer_Formal_CechDeRham_complex_doubleCech_incl_qi

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section CoverIndependenceMain

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

theorem doubleCechIncl_isQuasiIso [X.IsSeparated] (U V : FinAffineCover X) :
    (doubleCechIncl sX U V).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.complex_doubleCech_incl_qi sX U V

/-- The swap chain map `Tot(E(U, V)) → Tot(E(V, U))`. -/
def doubleCechSwap (U V : FinAffineCover X) :
    KChainMap (doubleCechBicomplex sX U V).tot (doubleCechBicomplex sX V U).tot where
  f := fun n => match n with
    | Int.ofNat m => doubleCechSwapLin sX U V m
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat m => HodgeComputer.Formal.CechDeRham.complex_doubleCech_swap_comm sX U V m
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      funext r' b' hrb' p a' hpa' β α
      change (0 : deRhamSec sX (V.inter β ⊓ U.inter α) p) =
        (-1 : ℤ) ^ (b' * a') •
          deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p 0
      rw [map_zero, smul_zero]
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma doubleCechSwap_comp_self (U V : FinAffineCover X) :
    (doubleCechSwap sX V U).comp (doubleCechSwap sX U V) =
      KChainMap.id (doubleCechBicomplex sX U V).tot := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat m =>
    refine LinearMap.ext fun x => ?_
    funext r b hrb p a hpa α β
    have hrbd : r + b = m := hrb.down
    have hr : p + a = r := hpa.down
    change (-1 : ℤ) ^ (b * a) •
        deRhamSecRes sX (le_of_eq (inf_comm (a := U.inter α) (b := V.inter β))) p
          ((-1 : ℤ) ^ (a * b) •
            deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
              (x (p + a) b ⟨by omega⟩ p a ⟨rfl⟩ α β)) = x r b hrb p a hpa α β
    rw [map_zsmul, smul_smul, mul_comm b a, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply]
    subst hr
    rfl
  | negSucc _ => exact LinearMap.ext fun _ => rfl

lemma doubleCechSwap_isQuasiIso (U V : FinAffineCover X) :
    (doubleCechSwap sX U V).IsQuasiIso := fun n => by
  have hL : ∀ x, (doubleCechSwap sX V U).mapH n ((doubleCechSwap sX U V).mapH n x) = x := by
    intro x
    have h1 := LinearMap.congr_fun
      (KChainMap.mapH_comp (doubleCechSwap sX V U) (doubleCechSwap sX U V) n).symm x
    have h2 : (((doubleCechSwap sX V U).comp (doubleCechSwap sX U V)).mapH n) x = x := by
      rw [doubleCechSwap_comp_self, KChainMap.mapH_id]; rfl
    exact h1.trans h2
  have hR : ∀ y, (doubleCechSwap sX U V).mapH n ((doubleCechSwap sX V U).mapH n y) = y := by
    intro y
    have h1 := LinearMap.congr_fun
      (KChainMap.mapH_comp (doubleCechSwap sX U V) (doubleCechSwap sX V U) n).symm y
    have h2 : (((doubleCechSwap sX U V).comp (doubleCechSwap sX V U)).mapH n) y = y := by
      rw [doubleCechSwap_comp_self, KChainMap.mapH_id]; rfl
    exact h1.trans h2
  exact ⟨Function.LeftInverse.injective hL, Function.RightInverse.surjective hR⟩

/-- **Canonical Cover-Independence Isomorphism**
`H^n(Tot(C•(U, Ω•))) ≃ₗ[K] H^n(Tot(C•(V, Ω•)))` for any two finite affine covers `U, V`
of a separated `K`-scheme `X`. -/
def coverIso [X.IsSeparated] (U V : FinAffineCover X) (n : ℤ) :
    (cechDeRhamComplex sX U).H n ≃ₗ[K] (cechDeRhamComplex sX V).H n :=
  ((doubleCechIncl_isQuasiIso sX U V).equiv n).trans
    (((doubleCechSwap_isQuasiIso sX U V).equiv n).trans
      ((doubleCechIncl_isQuasiIso sX V U).equiv n).symm)

/-! ## Part 5: Canonical `H_dR` and Functorial Pullback -/

/-- Canonical algebraic de Rham cohomology `H^n_{dR}(X/K)` of a separated `K`-scheme admitting
a finite affine cover (cover-independent via `coverIso`). -/
def H_dR {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (n : ℤ) : Type u :=
  (cechDeRhamComplex sX (Classical.choice hX)).H n

instance H_dR.addCommGroup {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (n : ℤ) : AddCommGroup (H_dR sX hX n) :=
  inferInstanceAs (AddCommGroup ((cechDeRhamComplex sX (Classical.choice hX)).H n))

instance H_dR.module {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (n : ℤ) : Module K (H_dR sX hX n) :=
  inferInstanceAs (Module K ((cechDeRhamComplex sX (Classical.choice hX)).H n))

/-- Canonical identification of `H^n(Tot(C•(U, Ω•)))` with `H_dR sX hX n` for any finite affine
cover `U`. -/
def H_dR_equiv {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (hX : Nonempty (FinAffineCover X)) (U : FinAffineCover X) (n : ℤ) :
    (cechDeRhamComplex sX U).H n ≃ₗ[K] H_dR sX hX n :=
  coverIso sX U (Classical.choice hX) n

/-- **Functorial Pullback `f^* : H^n_{dR}(Y/K) →ₗ[K] H^n_{dR}(X/K)`** for any `K`-morphism
`f : X ⟶ Y` between separated `K`-schemes admitting finite affine covers! -/
def H_dR_pullback {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR sY hY n →ₗ[K] H_dR sX hX n :=
  let V := Classical.choice hY
  let hcov := FinAffineCover.exists_refining_preimage hX f V
  let U := hcov.choose
  let ρ := hcov.choose_spec.choose
  let hρ := hcov.choose_spec.choose_spec
  (H_dR_equiv sX hX U n).toLinearMap ∘ₗ (pullbackChainMap hf U V ρ hρ).mapH n ∘ₗ
    (H_dR_equiv sY hY V n).symm.toLinearMap

end CoverIndependenceMain

/-- Bundled refinement-cover consistency and `coverIso` identity/symmetry laws. -/
structure ComplexRefinementBundle : Prop where
  refinementMap_mapH_eq_coverIso : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) [X.IsSeparated] (U V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) (n : ℤ),
    (refinementMap sX U V ρ hρ).mapH n = (coverIso sX U V n).toLinearMap
  coverIso_self : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) [X.IsSeparated] (U : FinAffineCover X) (n : ℤ),
    coverIso sX U U n = LinearEquiv.refl K _
  coverIso_symm : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) [X.IsSeparated] (U V : FinAffineCover X) (n : ℤ),
    (coverIso sX U V n).symm = coverIso sX V U n

/-- Bundled cocycle transitivity and functoriality laws for `H_dR` and `H_dR_pullback`. -/
structure ComplexFunctorialityBundle : Prop where
  coverIso_trans : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) [X.IsSeparated] (U V W : FinAffineCover X) (n : ℤ),
    (coverIso sX U V n).trans (coverIso sX V W n) = coverIso sX U W n
  H_dR_equiv_comp_coverIso : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X))
    (U V : FinAffineCover X) (n : ℤ),
    (coverIso sX U V n).trans (H_dR_equiv sX hX V n) = H_dR_equiv sX hX U n
  pullbackChainMap_wellDefined : ∀ {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U₁ U₂ : FinAffineCover X) (V₁ V₂ : FinAffineCover Y)
    (ρ₁ : Fin U₁.m → Fin V₁.m) (hρ₁ : ∀ i, U₁.open_ i ≤ f ⁻¹ᵁ V₁.open_ (ρ₁ i))
    (ρ₂ : Fin U₂.m → Fin V₂.m) (hρ₂ : ∀ i, U₂.open_ i ≤ f ⁻¹ᵁ V₂.open_ (ρ₂ i)) (n : ℤ),
    (H_dR_equiv sX hX U₁ n).toLinearMap ∘ₗ (pullbackChainMap hf U₁ V₁ ρ₁ hρ₁).mapH n ∘ₗ
      (H_dR_equiv sY hY V₁ n).symm.toLinearMap =
    (H_dR_equiv sX hX U₂ n).toLinearMap ∘ₗ (pullbackChainMap hf U₂ V₂ ρ₂ hρ₂).mapH n ∘ₗ
      (H_dR_equiv sY hY V₂ n).symm.toLinearMap
  H_dR_pullback_eq_pullbackChainMap : ∀ {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) (n : ℤ),
    H_dR_pullback hf hX hY n =
      (H_dR_equiv sX hX U n).toLinearMap ∘ₗ (pullbackChainMap hf U V ρ hρ).mapH n ∘ₗ
        (H_dR_equiv sY hY V n).symm.toLinearMap
  H_dR_pullback_id : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X)) (n : ℤ),
    H_dR_pullback (f := 𝟙 X) (Category.id_comp sX) hX hX n = LinearMap.id
  H_dR_pullback_comp : ∀ {K : Type u} [CommRing K] {X Y Z : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ),
    H_dR_pullback (f := f ≫ g) (by rw [Category.assoc, hg, hf]) hX hZ n =
      (H_dR_pullback hf hX hY n).comp (H_dR_pullback hg hY hZ n)

end HodgeComputer.CechDeRham


