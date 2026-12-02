-- Prove2me | Definitions.hex_28.hex_d7.Def_HodgeComputerFPT_Cyclic_AlgebraAPI
-- name    : HodgeComputerFPT_Cyclic_AlgebraAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:00:48.131172+00:00
-- url     : https://prove2.me/theorems/28d72812-ef9d-54c1-9b20-431a615099fe
-- title:
--   HodgeComputer definitions: Cyclic AlgebraAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_AlgebraAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_51.hex_a3.Def_HodgeComputerFPT_Cyclic_Algebra
import Theorems.hex_e7.hex_2b.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_algebra_props
import Theorems.hex_9e.hex_ae.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_deck_props
import Theorems.hex_f0.hex_73.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_etale

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u v

namespace CubicExt

lemma uElem_sq {A : Type u} [CommRing A] {h : A} :
    (uElem (h := h)) ^ 2 = ⟨0, 0, 1⟩ := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.uElem_sq

lemma uElem_cube {A : Type u} [CommRing A] {h : A} :
    (uElem (h := h)) ^ 3 = -algebraMap A (CubicExt h) h := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.uElem_cube

lemma uElem_cube_add_h {A : Type u} [CommRing A] {h : A} :
    (uElem (h := h)) ^ 3 + algebraMap A (CubicExt h) h = 0 := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.uElem_cube_add_h

lemma mk_eq_decomp {A : Type u} [CommRing A] {h : A} (x : CubicExt h) :
    x = algebraMap A (CubicExt h) x.p0 +
        algebraMap A (CubicExt h) x.p1 * uElem +
        algebraMap A (CubicExt h) x.p2 * uElem ^ 2 := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.mk_eq_decomp x

lemma ofBase_injective {A : Type u} [CommRing A] {h : A} :
    Function.Injective (algebraMap A (CubicExt h)) := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.ofBase_injective

lemma isSMulRegular_ofBase {A : Type u} [CommRing A] {h : A} {a : A} (ha : IsSMulRegular A a) :
    IsSMulRegular (CubicExt h) (algebraMap A (CubicExt h) a) := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.isSMulRegular_ofBase ha

lemma deckAut_comp_deckAut_comp_deckAut {K : Type u} [CommRing K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 3 = 1) :
    ((deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp
      ((deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp
        (deckAut (K := K) (h := h) ζ hζ).toAlgHom)) = AlgHom.id K (CubicExt h) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.deckAut_comp_deckAut_comp_deckAut ζ hζ

lemma map_comp_deckAut {K : Type u} [CommRing K] {A B : Type u} [CommRing A] [Algebra K A]
    {h : A} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (ζ : K) (hζ : ζ ^ 3 = 1) :
    (map (h := h) f).comp (deckAut ζ hζ).toAlgHom = (deckAut ζ hζ).toAlgHom.comp (map (h := h) f) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.map_comp_deckAut f ζ hζ

lemma isLocalization_map_of_isLocalization {K : Type u} [CommRing K] {A : Type u}
    [CommRing A] [Algebra K A] {h : A} {B : Type u} [CommRing B] [Algebra K B]
    (M : Submonoid A) (f : A →ₐ[K] B)
    (hLoc : letI : Algebra A B := f.toRingHom.toAlgebra; IsLocalization M B) :
    letI : Algebra (CubicExt h) (CubicExt (f h)) := (map (h := h) f).toRingHom.toAlgebra
    IsLocalization (M.map (ofBase (K := K) (h := h)).toRingHom) (CubicExt (f h)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.isLocalization_map_of_isLocalization M f hLoc

theorem formallyEtale_of_isUnit {A : Type u} [CommRing A] {h : A}
    (h3A : IsUnit (3 : A)) (hu : IsUnit h) : Algebra.FormallyEtale A (CubicExt h) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_etale.{u}.formallyEtale_of_isUnit h3A hu

end CubicExt

lemma interiorContraction_mul {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (x y : DeRhamAlg K A) :
    interiorContraction φ (x * y) =
      interiorContraction φ x * y + deRhamParity K A x * interiorContraction φ y :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, v}.interiorContraction_mul φ x y

lemma interiorContraction_parity {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    interiorContraction φ (deRhamParity K A x) = -deRhamParity K A (interiorContraction φ x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, v}.interiorContraction_parity φ x

lemma interiorContraction_comp_self {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    interiorContraction φ (interiorContraction φ x) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, v}.interiorContraction_comp_self φ x

lemma interiorContraction_mem_exteriorPower_zero {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) {x : DeRhamAlg K A}
    (hx : x ∈ ⋀[A]^0 (KaehlerDifferential K A)) : interiorContraction φ x = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, v}.interiorContraction_mem_exteriorPower_zero φ hx

lemma interiorContraction_mem_exteriorPower {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) {p : ℕ} {x : DeRhamAlg K A}
    (hx : x ∈ ⋀[A]^(p + 1) (KaehlerDifferential K A)) :
    interiorContraction φ x ∈ ⋀[A]^p (KaehlerDifferential K A) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, v}.interiorContraction_mem_exteriorPower φ hx

lemma lieDeriv_algebraMap {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) :
    lieDeriv φ (algebraMap A (DeRhamAlg K A) a) =
      algebraMap A (DeRhamAlg K A) (φ (KaehlerDifferential.D K A a)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, v}.lieDeriv_algebraMap φ a

lemma lieDeriv_ι_D {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) :
    lieDeriv φ (ExteriorAlgebra.ι A (KaehlerDifferential.D K A a)) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (φ (KaehlerDifferential.D K A a))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, v}.lieDeriv_ι_D φ a

lemma lieDeriv_mul {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (x y : DeRhamAlg K A) :
    lieDeriv φ (x * y) = lieDeriv φ x * y + x * lieDeriv φ y :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, v}.lieDeriv_mul φ x y

lemma projKer_add_wedge_contraction {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (ω₀ : KaehlerDifferential K A) (x : DeRhamAlg K A) :
    projKer φ ω₀ x + ExteriorAlgebra.ι A ω₀ * interiorContraction φ x = x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, v}.projKer_add_wedge_contraction φ ω₀ x

lemma interiorContraction_projKer {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (ω₀ : KaehlerDifferential K A)
    (h1 : φ ω₀ = 1) (x : DeRhamAlg K A) : interiorContraction φ (projKer φ ω₀ x) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, v}.interiorContraction_projKer φ ω₀ h1 x

lemma poly3KaehlerBasis_D (K : Type u) [Field K] (p : MvPolynomial (Fin 3) K) :
    KaehlerDifferential.D K (MvPolynomial (Fin 3) K) p =
      ∑ k : Fin 3, MvPolynomial.pderiv k p •
        KaehlerDifferential.D K (MvPolynomial (Fin 3) K) (MvPolynomial.X k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_algebra_props.{u, u}.poly3KaehlerBasis_D K p

lemma zeta_ne_one {K : Type u} [Field K] [CharZero K] {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ≠ 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.zeta_ne_one hζ

lemma one_sub_three_mul_ne_zero {K : Type u} [Field K] [CharZero K] (m : ℕ) : (1 - 3 * (m : K)) ≠ 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.one_sub_three_mul_ne_zero m

lemma SmoothCoordData.D_ofBase_h {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A] {h : A} :
    KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) h) =
      -((3 : CubicExt h) * CubicExt.uElem ^ 2) •
        KaehlerDifferential.D K (CubicExt h) CubicExt.uElem :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.D_ofBase_h

lemma exteriorPower_basis_induction {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
    [Module R M] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (p : ℕ)
    (P : ExteriorAlgebra R M → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) (x : ExteriorAlgebra R M), P x → P (r • x))
    (hι : ∀ (idx : Fin p → ι), P (ExteriorAlgebra.ιMulti R p (b ∘ idx)))
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) : P x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.exteriorPower_basis_induction b p P h0 hadd hsmul hι hx

lemma exteriorPower_basis_add_induction {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
    [Module R M] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (p : ℕ)
    (P : ExteriorAlgebra R M → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hι : ∀ (r : R) (idx : Fin p → ι), P (r • ExteriorAlgebra.ιMulti R p (b ∘ idx)))
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) : P x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.exteriorPower_basis_add_induction b p P h0 hadd hι hx

lemma deckDeRhamAlg_cube {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (x : DeRhamAlg K (CubicExt h)) :
    deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x)) = x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckDeRhamAlg_cube ζ hζ x

lemma deckDeRhamChain_cube {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (deckDeRhamChain (A := A) (h := h) ζ hζ).comp
      ((deckDeRhamChain (A := A) (h := h) ζ hζ).comp
        (deckDeRhamChain (A := A) (h := h) ζ hζ)) = KChainMap.id _ :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckDeRhamChain_cube ζ hζ

lemma deckDeRhamAlg_parity {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (x : DeRhamAlg K (CubicExt h)) :
    deckDeRhamAlg ζ hζ (deRhamParity K (CubicExt h) x) =
      deRhamParity K (CubicExt h) (deckDeRhamAlg ζ hζ x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckDeRhamAlg_parity ζ hζ x

lemma deckDeRhamAlg_du {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    deckDeRhamAlg (h := h) ζ hζ
      (ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) =
      ζ • ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckDeRhamAlg_du ζ hζ

lemma deckDeRhamAlg_D_ofBase {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (a : A) :
    deckDeRhamAlg (h := h) ζ hζ
      (ExteriorAlgebra.ι (CubicExt h)
        (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) a))) =
      ExteriorAlgebra.ι (CubicExt h)
        (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) a)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckDeRhamAlg_D_ofBase ζ hζ a

lemma deckProjAlg_smul_ofBase {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (μ : K) (a : A)
    (x : DeRhamAlg K (CubicExt h)) :
    deckProjAlg ζ hζ μ (CubicExt.ofBase (K := K) (h := h) a • x) =
      CubicExt.ofBase (K := K) (h := h) a • deckProjAlg ζ hζ μ x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckProjAlg_smul_ofBase ζ hζ μ a x

lemma deckProjAlg_of_eq {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) {μ : K} (hμ3 : μ ^ 3 = 1)
    {x : DeRhamAlg K (CubicExt h)} (hx : deckDeRhamAlg ζ hζ x = μ • x) :
    deckProjAlg ζ hζ μ x = x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckProjAlg_of_eq ζ hζ hμ3 hx

lemma deckProjAlg_eigen {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) {μ : K} (hμ3 : μ ^ 3 = 1)
    (x : DeRhamAlg K (CubicExt h)) :
    deckDeRhamAlg ζ hζ (deckProjAlg ζ hζ μ x) = μ • deckProjAlg ζ hζ μ x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckProjAlg_eigen ζ hζ hμ3 x

lemma deckProj_coeff_zeta {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h) :
    (3 : K)⁻¹ • (b + ζ ^ 2 • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      ζ • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨0, b.p1, 0⟩ :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckProj_coeff_zeta ζ hζ b

lemma deckProj_coeff_one {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h) :
    (3 : K)⁻¹ • (b + CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨b.p0, 0, 0⟩ :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckProj_coeff_one ζ hζ b

lemma deckProj_coeff_zetaSq {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h) :
    (3 : K)⁻¹ • (b + ζ • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      ζ ^ 2 • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨0, 0, b.p2⟩ :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckProj_coeff_zetaSq ζ hζ b

lemma deckProjAlg_smul_of_fix {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h)
    {w : DeRhamAlg K (CubicExt h)} (hw : deckDeRhamAlg ζ hζ w = w) :
    deckProjAlg ζ hζ ζ (b • w) = (⟨0, b.p1, 0⟩ : CubicExt h) • w ∧
    deckProjAlg ζ hζ 1 (b • w) = (⟨b.p0, 0, 0⟩ : CubicExt h) • w :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckProjAlg_smul_of_fix ζ hζ b hw

lemma deckProjAlg_smul_of_zeta {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h)
    {w : DeRhamAlg K (CubicExt h)} (hw : deckDeRhamAlg ζ hζ w = ζ • w) :
    deckProjAlg ζ hζ ζ (b • w) = (⟨b.p0, 0, 0⟩ : CubicExt h) • w ∧
    deckProjAlg ζ hζ 1 (b • w) = (⟨0, 0, b.p2⟩ : CubicExt h) • w :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deckProjAlg_smul_of_zeta ζ hζ b hw

lemma deRhamAlgMap_ιMulti {K : Type u} [Field K] {R S : Type u} [CommRing R]
    [CommRing S] [Algebra K R] [Algebra K S] (g : R →ₐ[K] S) (p : ℕ)
    (v : Fin p → KaehlerDifferential K R) :
    deRhamAlgMap g (ExteriorAlgebra.ιMulti R p v) = ExteriorAlgebra.ιMulti S p (fun k => kaehlerMap g (v k)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deRhamAlgMap_ιMulti g p v

@[simp] lemma projSubset_ι {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R))
    (T : Finset ι) (ω : KaehlerDifferential K R) :
    projSubset b T (ExteriorAlgebra.ι R ω) =
      ExteriorAlgebra.ι R (∑ i ∈ T, b.coord i ω • b i) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.projSubset_ι b T ω

lemma projSubset_univ {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R))
    (x : DeRhamAlg K R) : projSubset b Finset.univ x = x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.projSubset_univ b x

lemma projSubset_empty {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R))
    (x : DeRhamAlg K R) : ∃ r : R, projSubset b ∅ x = algebraMap R (DeRhamAlg K R) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.projSubset_empty b x

lemma projKer_comp_projSubset_insert {K : Type u} [Field K] {R : Type u} [CommRing R]
    [Algebra K R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R (KaehlerDifferential K R)) {i : ι} {T : Finset ι} (hi : i ∉ T)
    (x : DeRhamAlg K R) :
    projKer (b.coord i) (b i) (projSubset b (insert i T) x) = projSubset b T x :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.projKer_comp_projSubset_insert b hi x

lemma projSubset_interiorContraction_insert {K : Type u} [Field K] {R : Type u}
    [CommRing R] [Algebra K R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R (KaehlerDifferential K R)) {i : ι} {T : Finset ι} (hi : i ∉ T)
    (x : DeRhamAlg K R) :
    projSubset b T (interiorContraction (b.coord i) (projSubset b (insert i T) x)) =
      interiorContraction (b.coord i) (projSubset b (insert i T) x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.projSubset_interiorContraction_insert b hi x

lemma deRhamAlgMap_injective_of_basis {K : Type u} [Field K] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] {ι : Type} [Fintype ι] [DecidableEq ι]
    (bR : Module.Basis ι R (KaehlerDifferential K R))
    (bS : Module.Basis ι S (KaehlerDifferential K S))
    (g : R →ₐ[K] S) (hginj : Function.Injective g) (hg : ∀ i : ι, kaehlerMap g (bR i) = bS i) :
    Function.Injective (deRhamAlgMap g) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_deck_props.{u}.deRhamAlgMap_injective_of_basis bR bS g hginj hg

def etale_tr_equiv {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    deRhamModule K A p ≃ₗ[K]
      eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) 1 (Int.ofNat p) :=
  LinearEquiv.ofBijective (smoothTrFwd (K := K) (A := A) (h := h) ζ hζ p)
    (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_etale.{u}.etaleTrFwd_bijective hu ζ hζ p)

lemma D_uElem_eq_of_isUnit {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (hu : IsUnit h) :
    KaehlerDifferential.D K (CubicExt h) (CubicExt.uElem (h := h)) =
      (3 : K)⁻¹ • (CubicExt.uElem (h := h) * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A)) •
        KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) h) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_etale.{u}.D_uElem_eq_of_isUnit hu

lemma twistedDiff_comp_eq_zero {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (hu : IsUnit h) (p : ℕ) :
    (twistedDiff (K := K) hu (p + 1)).comp (twistedDiff (K := K) hu p) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_etale.{u}.twistedDiff_comp_eq_zero hu p

def twistedDeRhamComplex {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (hu : IsUnit h) : KComplex.{u, u} K :=
  KComplex.ofNat (fun p => deRhamModule K A p) (twistedDiff (K := K) hu)
    (twistedDiff_comp_eq_zero (K := K) hu)

def etale_twisted_equiv {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    deRhamModule K A p ≃ₗ[K]
      eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) :=
  LinearEquiv.ofBijective (etaleTwistedFwd (K := K) (A := A) (h := h) ζ hζ p)
    (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_etale.{u}.etaleTwistedFwd_bijective hu ζ hζ p)

def etaleTwistedChainMap {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    KChainMap (twistedDeRhamComplex (K := K) hu)
      (eigenComplex (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ) where
  f n := match n with
    | Int.ofNat p => (etale_twisted_equiv hu ζ hζ p).toLinearMap
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => HodgeComputer.FourPlusTwoResidual.Proof.cyclic_etale.{u}.etaleTwistedFwd_comm hu ζ hζ p
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext (Subtype.ext (by
        change (0 : DeRhamAlg K (CubicExt h)) = ((etale_twisted_equiv hu ζ hζ 0) 0).1.1
        rw [map_zero]; rfl))
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => Subtype.ext rfl

end FptCyclicHomotopy


