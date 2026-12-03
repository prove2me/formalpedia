-- Prove2me | Definitions.hex_5c.hex_33.Def_HodgeComputerFPT_NonemptyFrac_Core
-- name    : HodgeComputerFPT_NonemptyFrac_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:03:17.359153+00:00
-- url     : https://prove2.me/theorems/5c339655-7567-5491-b597-ff4157e67059
-- title:
--   HodgeComputer definitions: NonemptyFrac Core
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_NonemptyFrac_Core` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNonemptyFrac.lean

import Definitions.hex_f9.hex_33.Def_HodgeComputerFPT_CyclicHomotopyAPI
import Definitions.hex_a9.hex_a6.Def_HodgeComputerFPT_Symbols

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham FptCyclicHomotopy FptSymbols

namespace FptNonemptyFrac

universe u

section BasisAndForms

variable (L : Type u) [Field L]

/-- The rational function field `Frac(L[x₀, x₁, x₂, x₃])`. -/
abbrev Frac4 : Type u := FractionRing (MvPolynomial (Fin 4) L)

/-- The canonical embedding `L[x₀, x₁, x₂, x₃] →+* Frac(L[x₀, x₁, x₂, x₃])`. -/
abbrev ιFrac : MvPolynomial (Fin 4) L →+* Frac4 L :=
  algebraMap (MvPolynomial (Fin 4) L) (Frac4 L)

/-- Spatial partial derivative `∂_i` promoted to an `L`-linear derivation on `Frac4 L`. -/
def fracDeriv (i : Fin 4) : Derivation L (Frac4 L) (Frac4 L) where
  toFun := spatialPartial L i
  map_add' := map_add (spatialPartial L i)
  map_smul' a f := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
    exact spatialPartial_smul L i a f
  map_one_eq_zero' := (spatialPartial L i).map_one_eq_zero
  leibniz' f g := (spatialPartial L i).leibniz f g

@[simp] lemma fracDeriv_apply (i : Fin 4) (f : Frac4 L) :
    fracDeriv L i f = spatialPartial L i f := rfl

/-- Coordinate extraction `Ω¹_{Frac4 L / L} →ₗ[Frac4 L] Frac4 L` dual to `d(x_i)`. -/
def fracCoord (i : Fin 4) : KaehlerDifferential L (Frac4 L) →ₗ[Frac4 L] Frac4 L :=
  (fracDeriv L i).liftKaehlerDifferential

@[simp] lemma fracCoord_D (i : Fin 4) (f : Frac4 L) :
    fracCoord L i (KaehlerDifferential.D L (Frac4 L) f) = spatialPartial L i f :=
  Derivation.liftKaehlerDifferential_comp_D (fracDeriv L i) f

private lemma D_ιFrac_eq_sum (P : MvPolynomial (Fin 4) L) :
    KaehlerDifferential.D L (Frac4 L) (ιFrac L P) =
      ∑ i : Fin 4, ιFrac L (MvPolynomial.pderiv i P) •
        KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hC : ιFrac L (MvPolynomial.C a) = algebraMap L (Frac4 L) a := rfl
    rw [hC, Derivation.map_algebraMap]
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, ← Finset.sum_add_distrib, add_smul]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, Finset.smul_sum]
    have hsum : ∀ i : Fin 4,
        ιFrac L (MvPolynomial.pderiv i (p * MvPolynomial.X j)) •
          KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) =
        (ιFrac L (MvPolynomial.X j) * ιFrac L (MvPolynomial.pderiv i p)) •
          KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) +
        (if i = j then ιFrac L p • KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X j))
         else 0) := fun i => by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul]
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, map_one, mul_one, ↓reduceIte, add_smul,
          add_comm, mul_comm (ιFrac L (MvPolynomial.X i))]
      · simp only [Pi.single_eq_of_ne (Ne.symm hij), hij, map_zero, mul_zero, zero_add, ↓reduceIte,
          add_zero, mul_comm (ιFrac L (MvPolynomial.X j))]
    simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      smul_smul, add_comm]

private lemma D_frac_eq_sum (f : Frac4 L) :
    KaehlerDifferential.D L (Frac4 L) f =
      ∑ i : Fin 4, spatialPartial L i f •
        KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) := by
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 4) L) f
  have hQ0 : ιFrac L Q ≠ 0 := fun h0 =>
    (nonZeroDivisors.ne_zero hQ)
      (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4 L) (h0.trans (map_zero _).symm))
  have hmul : ιFrac L Q * (ιFrac L P / ιFrac L Q) = ιFrac L P := mul_div_cancel₀ _ hQ0
  have hD := congrArg (KaehlerDifferential.D L (Frac4 L)) hmul
  rw [Derivation.leibniz] at hD
  have hD_iso : ιFrac L Q • KaehlerDifferential.D L (Frac4 L) (ιFrac L P / ιFrac L Q) =
      KaehlerDifferential.D L (Frac4 L) (ιFrac L P) -
        (ιFrac L P / ιFrac L Q) • KaehlerDifferential.D L (Frac4 L) (ιFrac L Q) := by
    apply eq_sub_of_add_eq
    simpa only [add_comm] using hD
  have hpart : ∀ i : Fin 4,
      ιFrac L Q * spatialPartial L i (ιFrac L P / ιFrac L Q) =
        ιFrac L (MvPolynomial.pderiv i P) -
          (ιFrac L P / ιFrac L Q) * ιFrac L (MvPolynomial.pderiv i Q) := fun i => by
    have hp := congrArg (spatialPartial L i) hmul
    rw [(spatialPartial L i).leibniz, spatialPartial_algebraMap, spatialPartial_algebraMap] at hp
    apply eq_sub_of_add_eq
    simpa only [smul_eq_mul, add_comm] using hp
  have hscale : ιFrac L Q • KaehlerDifferential.D L (Frac4 L) (ιFrac L P / ιFrac L Q) =
      ιFrac L Q • ∑ i : Fin 4, spatialPartial L i (ιFrac L P / ιFrac L Q) •
        KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) := by
    rw [hD_iso, D_ιFrac_eq_sum, D_ιFrac_eq_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, hpart i, sub_smul]
  have hinv := congrArg ((ιFrac L Q)⁻¹ • ·) hscale
  simpa only [smul_smul, inv_mul_cancel₀ hQ0, one_smul] using hinv

/-- Standard coordinate basis `dx₀, dx₁, dx₂, dx₃` of `Ω¹_{Frac4 L / L}`. -/
def fracBasis : Module.Basis (Fin 4) (Frac4 L) (KaehlerDifferential L (Frac4 L)) :=
  Module.Basis.ofRepr
    { toFun := fun ω => Finsupp.equivFunOnFinite.symm fun i => fracCoord L i ω
      map_add' := fun ω₁ ω₂ => by ext i; simp [map_add]
      map_smul' := fun a ω => by ext i; simp [map_smul]
      invFun := fun c => ∑ i : Fin 4, c i •
        KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i))
      left_inv := fun ω => by
        have hspan : ω ∈ Submodule.span (Frac4 L)
            (Set.range (KaehlerDifferential.D L (Frac4 L))) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
        · rintro _ ⟨f, rfl⟩
          change ∑ i : Fin 4, fracCoord L i (KaehlerDifferential.D L (Frac4 L) f) •
              KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) = _
          simp only [fracCoord_D]
          exact (D_frac_eq_sum L f).symm
        · simp
        · intro x y _ _ hx hy
          change ∑ i : Fin 4, fracCoord L i (x + y) •
              KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) = x + y
          simp only [map_add, add_smul, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) hx hy
        · intro a x _ hx
          change ∑ i : Fin 4, fracCoord L i (a • x) •
              KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) = a • x
          simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
          exact congrArg (a • ·) hx
      right_inv := fun c => by
        ext i
        change fracCoord L i (∑ j : Fin 4, c j •
            KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X j))) = c i
        rw [map_sum, Finset.sum_eq_single i]
        · rw [map_smul, fracCoord_D, spatialPartial_algebraMap, MvPolynomial.pderiv_X_self,
            map_one, smul_eq_mul, mul_one]
        · intro j _ hji
          rw [map_smul, fracCoord_D, spatialPartial_algebraMap, MvPolynomial.pderiv_X_of_ne hji,
            map_zero, smul_eq_mul, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot }

@[simp] lemma fracBasis_apply (i : Fin 4) :
    fracBasis L i = KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X i)) := by
  change ∑ j : Fin 4, (Finsupp.single i (1 : Frac4 L) j) •
      KaehlerDifferential.D L (Frac4 L) (ιFrac L (MvPolynomial.X j)) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

@[simp] lemma fracBasis_coord (i : Fin 4) (ω : KaehlerDifferential L (Frac4 L)) :
    (fracBasis L).coord i ω = fracCoord L i ω := rfl

lemma fracBasis_coord_D (i : Fin 4) (f : Frac4 L) :
    (fracBasis L).coord i (KaehlerDifferential.D L (Frac4 L) f) = spatialPartial L i f :=
  fracCoord_D L i f

/-- Augmentation `DeRhamAlg L (Frac4 L) →ₐ[Frac4 L] Frac4 L`. -/
def deRhamAugF : DeRhamAlg L (Frac4 L) →ₐ[Frac4 L] Frac4 L :=
  ExteriorAlgebra.lift (Frac4 L) ⟨0, fun _ => by simp⟩

@[simp] lemma deRhamAugF_algebraMap (a : Frac4 L) :
    deRhamAugF L (algebraMap (Frac4 L) (DeRhamAlg L (Frac4 L)) a) = a :=
  AlgHom.commutes _ a

@[simp] lemma deRhamAugF_ι (ω : KaehlerDifferential L (Frac4 L)) :
    deRhamAugF L (ExteriorAlgebra.ι (Frac4 L) ω) = 0 := by
  simp [deRhamAugF]

/-- Extract the coefficient of `dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃` in `DeRhamAlg L (Frac4 L)`. -/
def topCoeffF : DeRhamAlg L (Frac4 L) →ₗ[Frac4 L] Frac4 L :=
  (deRhamAugF L).toLinearMap.comp
    ((interiorContraction ((fracBasis L).coord 3)).comp
      ((interiorContraction ((fracBasis L).coord 2)).comp
        ((interiorContraction ((fracBasis L).coord 1)).comp
          (interiorContraction ((fracBasis L).coord 0)))))

/-- Extract the signed coefficient of `(-1)^i dx_{\hat i}` from a 3-form in `DeRhamAlg L (Frac4 L)`. -/
def hatCoeffF : Fin 4 → DeRhamAlg L (Frac4 L) →ₗ[Frac4 L] Frac4 L
  | ⟨0, _⟩ => (deRhamAugF L).toLinearMap.comp
      ((interiorContraction ((fracBasis L).coord 3)).comp
        ((interiorContraction ((fracBasis L).coord 2)).comp
          (interiorContraction ((fracBasis L).coord 1))))
  | ⟨1, _⟩ => -((deRhamAugF L).toLinearMap.comp
      ((interiorContraction ((fracBasis L).coord 3)).comp
        ((interiorContraction ((fracBasis L).coord 2)).comp
          (interiorContraction ((fracBasis L).coord 0)))))
  | ⟨2, _⟩ => (deRhamAugF L).toLinearMap.comp
      ((interiorContraction ((fracBasis L).coord 3)).comp
        ((interiorContraction ((fracBasis L).coord 1)).comp
          (interiorContraction ((fracBasis L).coord 0))))
  | ⟨3, _⟩ => -((deRhamAugF L).toLinearMap.comp
      ((interiorContraction ((fracBasis L).coord 2)).comp
        ((interiorContraction ((fracBasis L).coord 1)).comp
          (interiorContraction ((fracBasis L).coord 0)))))

/-- Compatibility of `interiorContraction` with an algebra map sending a basis to `fracBasis L`. -/
lemma interiorContraction_deRhamAlgMap {A : Type u} [CommRing A] [Algebra L A]
    (φ : A →ₐ[L] Frac4 L) (b : Module.Basis (Fin 4) A (KaehlerDifferential L A))
    (hb : ∀ i : Fin 4, kaehlerMap φ (b i) = fracBasis L i)
    (i : Fin 4) (ω : DeRhamAlg L A) :
    interiorContraction ((fracBasis L).coord i) (deRhamAlgMap φ ω) =
      deRhamAlgMap φ (interiorContraction (b.coord i) ω) := by
  induction ω using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap,
      map_zero]
  | ι η =>
    rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι, deRhamAlgMap_algebraMap]
    congr 1
    conv_lhs => rw [← b.sum_repr η]
    conv_rhs => rw [← b.sum_repr η]
    simp only [map_sum, kaehlerMap_smul, map_smul, hb, Module.Basis.coord_apply,
      Module.Basis.repr_self, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
  | add u v hu hv =>
    simp only [map_add, hu, hv]
  | mul u v hu hv =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul, map_add, map_mul, map_mul,
      deRhamAlgMap_parity, hu, hv]

/-- Compatibility of `topCoeffF` with any `L`-algebra map `A →ₐ[L] Frac4 L` preserving the
4-element coordinate basis of Kähler differentials. -/
theorem topCoeffF_deRhamAlgMap {A : Type u} [CommRing A] [Algebra L A]
    (φ : A →ₐ[L] Frac4 L) (b : Module.Basis (Fin 4) A (KaehlerDifferential L A))
    (hb : ∀ i : Fin 4, kaehlerMap φ (b i) = fracBasis L i)
    (ω : DeRhamAlg L A) :
    topCoeffF L (deRhamAlgMap φ ω) =
      φ ((ExteriorAlgebra.lift A ⟨0, fun _ => by simp⟩).toLinearMap
        (interiorContraction (b.coord 3)
          (interiorContraction (b.coord 2)
            (interiorContraction (b.coord 1)
              (interiorContraction (b.coord 0) ω))))) := by
  have haug : ∀ x : DeRhamAlg L A,
      deRhamAugF L (deRhamAlgMap φ x) = φ (ExteriorAlgebra.lift A ⟨0, fun _ => by simp⟩ x) := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap a =>
      rw [deRhamAlgMap_algebraMap, deRhamAugF_algebraMap, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply]
    | ι η =>
      rw [deRhamAlgMap_ι, deRhamAugF_ι, ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply,
        map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul u v hu hv => simp only [map_mul, hu, hv]
  dsimp only [topCoeffF]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [interiorContraction_deRhamAlgMap L φ b hb 0,
    interiorContraction_deRhamAlgMap L φ b hb 1,
    interiorContraction_deRhamAlgMap L φ b hb 2,
    interiorContraction_deRhamAlgMap L φ b hb 3,
    haug]

end BasisAndForms

section KappaDef

variable {L : Type u} [Field L]

def kappaF (H : MvPolynomial (Fin 4) L) (α : DeRhamAlg L (Frac4 L)) : DeRhamAlg L (Frac4 L) :=
  (6 : L)⁻¹ • ((ιFrac L H)⁻¹ •
    ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) * α

lemma kappaF_mem_exteriorPower (H : MvPolynomial (Fin 4) L) {p : ℕ}
    (α : deRhamModule L (Frac4 L) p) :
    kappaF H α.1 ∈ ⋀[Frac4 L]^(p + 1) (KaehlerDifferential L (Frac4 L)) := by
  have h1 : (6 : L)⁻¹ • ((ιFrac L H)⁻¹ •
      ExteriorAlgebra.ι (Frac4 L) (KaehlerDifferential.D L (Frac4 L) (ιFrac L H))) ∈
      ⋀[Frac4 L]^1 (KaehlerDifferential L (Frac4 L)) := by
    rw [← algebraMap_smul (Frac4 L) (6 : L)⁻¹]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (by simp))
  have hmul := (deRhamWedge L (Frac4 L) 1 p ⟨_, h1⟩ α).2
  rw [deRhamWedge_coe, Nat.add_comm 1 p] at hmul
  exact hmul

end KappaDef

end FptNonemptyFrac


