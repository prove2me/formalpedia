-- Prove2me | Definitions.hex_b0.hex_e3.Def_HodgeComputerFPT_Cyclic_Threefold
-- name    : HodgeComputerFPT_Cyclic_Threefold
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:10:04.643736+00:00
-- url     : https://prove2.me/theorems/b0e3b235-9188-5042-9787-40d90cf48cee
-- title:
--   HodgeComputer definitions: Cyclic Threefold
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_Threefold` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_52.hex_40.Def_HodgeComputerFPT_Cyclic_Proj
import Theorems.hex_2e.hex_90.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_proj_p3

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u v

section ProjAPI

theorem irrelevant_le_map_of_graded_bij {A : Type u} [CommRing A]
    {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (φ : 𝒜 →+*ᵍ 𝒜) (hφ : Function.Bijective φ) :
    HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_proj_p3.{u}.irrelevant_le_map_of_graded_bij φ hφ

private lemma fromZeroRingHom_comp_awayToSection {A : Type u} [CommRing A]
    {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
        Proj.awayToSection 𝒜 f =
      (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv ≫
        (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_proj_p3.{u}.fromZeroRingHom_comp_awayToSection hf hm

/-- Canonical `R`-algebra isomorphism `ProjSecAway e₀ f ≃ₐ[R] Sec (sProj e₀) (Proj.basicOpen 𝒜 f)`
for any homogeneous `f ∈ 𝒜 m` of positive degree `0 < m`. -/
def projBasicOpenSecEquiv {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    ProjSecAway e₀ f ≃ₐ[R] Sec (sProj e₀) (Proj.basicOpen 𝒜 f) where
  toFun z := (Proj.basicOpenIsoAway 𝒜 f hf hm).hom.hom z
  invFun s := (Proj.basicOpenIsoAway 𝒜 f hf hm).inv.hom s
  left_inv z := by
    change ((Proj.basicOpenIsoAway 𝒜 f hf hm).hom ≫ (Proj.basicOpenIsoAway 𝒜 f hf hm).inv).hom z = z
    rw [Iso.hom_inv_id]; rfl
  right_inv s := by
    change ((Proj.basicOpenIsoAway 𝒜 f hf hm).inv ≫ (Proj.basicOpenIsoAway 𝒜 f hf hm).hom).hom s = s
    rw [Iso.inv_hom_id]; rfl
  map_mul' _ _ := map_mul _ _ _
  map_add' _ _ := map_add _ _ _
  commutes' r := by
    change (CommRingCat.ofHom e₀.toRingHom ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)) ≫
        Proj.awayToSection 𝒜 f).hom r =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (sProj e₀).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _)).hom r
    rw [fromZeroRingHom_comp_awayToSection hf hm]
    have hcomm : (CommRingCat.ofHom e₀.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv) ≫
        (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (sProj e₀).appLE ⊤ (Proj.basicOpen 𝒜 f) (le_preimage_top _ _) := by
      rw [Scheme.ΓSpecIso_inv_naturality, Category.assoc]
      congr 1
    exact congrArg (fun ψ => ψ.hom r) hcomm

lemma projBasicOpenSecEquiv_res {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m m' : ℕ} {f g x : A} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (hg : g ∈ 𝒜 m') (hx : x = f * g)
    (hxf : Proj.basicOpen 𝒜 x ≤ Proj.basicOpen 𝒜 f)
    (z : ProjSecAway e₀ f) :
    secRes (sProj e₀) hxf (projBasicOpenSecEquiv e₀ hf hm z) =
      projBasicOpenSecEquiv e₀ (hx ▸ SetLike.mul_mem_graded hf hg)
        (Nat.lt_of_lt_of_le hm (Nat.le_add_right m m'))
        (projAwayMapAlg e₀ hg hx z) := by
  have h := Proj.awayMap_awayToSection 𝒜 hg hx
  have hpt := congrArg (fun φ => φ.hom z) h.symm
  exact hpt

lemma projBasicOpenSecEquiv_map {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {σA σB : Type u} [SetLike σA A] [AddSubgroupClass σA A]
    [SetLike σB B] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (e₀A : R ≃+* 𝒜 0) (e₀B : R ≃+* ℬ 0)
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hφe : ∀ r : R, φ (e₀A r : A) = (e₀B r : B))
    (hs : Proj.map φ hφ ≫ sProj e₀A = sProj e₀B)
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (hle : Proj.basicOpen ℬ (φ f) ≤ Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen 𝒜 f)
    (z : ProjSecAway e₀A f) :
    secPullback hs hle (projBasicOpenSecEquiv e₀A hf hm z) =
      projBasicOpenSecEquiv e₀B (φ.map_mem hf) hm (projAwayMapGraded e₀A e₀B φ hφe f z) := by
  have h := Proj.awayToSection_comp_appLE φ hφ hf
  exact congrArg (fun ψ => ψ.hom z) h

section P3API

variable (R : Type u) [CommRing R]

lemma sigmaP3Poly_monomial (m : Fin 4 →₀ ℕ) (c : R) :
    sigmaP3Poly R (MvPolynomial.monomial m c) =
      MvPolynomial.monomial m (((-1 : R) ^ (m 2 + m 3)) * c) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_proj_p3.{u}.sigmaP3Poly_monomial R m c

lemma sigmaP3Poly_isHomogeneous {n : ℕ} {p : MvPolynomial (Fin 4) R} (hp : p.IsHomogeneous n) :
    (sigmaP3Poly R p).IsHomogeneous n :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_proj_p3.{u}.sigmaP3Poly_isHomogeneous R hp

/-- Graded automorphism `σ` of `P3Grad R`. -/
def sigmaP3Graded : P3Grad R →+*ᵍ P3Grad R where
  __ := (sigmaP3Poly R).toRingHom
  map_mem hx := sigmaP3Poly_isHomogeneous R hx

lemma sigmaP3Graded_bijective : Function.Bijective (sigmaP3Graded R) :=
  (sigmaP3Poly R).bijective

/-- Involution `σ : ℙ³_R ⟶ ℙ³_R` (`(x₀ : x₁ : x₂ : x₃) ↦ (x₀ : x₁ : -x₂ : -x₃)`). -/
def sigmaP3 : P3 R ⟶ P3 R :=
  Proj.map (sigmaP3Graded R) (irrelevant_le_map_of_graded_bij (sigmaP3Graded R) (sigmaP3Graded_bijective R))

lemma sigmaP3_sq : sigmaP3 R ≫ sigmaP3 R = 𝟙 (P3 R) := by
  have hcomp : (sigmaP3Graded R).comp (sigmaP3Graded R) = GradedRingHom.id (P3Grad R) := by
    apply GradedRingHom.ext; intro p
    exact (sigmaP3Poly R).left_inv p
  rw [sigmaP3, ← Proj.map_comp]
  have hcongr : ∀ {f g : P3Grad R →+*ᵍ P3Grad R} (h : f = g) hf hg, Proj.map f hf = Proj.map g hg := by
    intro f g h hf hg; subst h; rfl
  exact (hcongr hcomp _ _).trans Proj.map_id

lemma pderiv_dehomogPoly (i : Fin 4) (k : Fin 3) (P : MvPolynomial (Fin 4) R) :
    MvPolynomial.pderiv k (dehomogPoly R i P) =
      dehomogPoly R i (MvPolynomial.pderiv (i.succAbove k) P) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_proj_p3.{u}.pderiv_dehomogPoly R i k P

/-- Canonical `R`-algebra isomorphism `ProjSecAway (p3ZeroEquiv R) (X i) ≃ₐ[R] R[t₀, t₁, t₂]`. -/
def p3AwayEquivPoly (i : Fin 4) :
    ProjSecAway (p3ZeroEquiv R) (MvPolynomial.X i) ≃ₐ[R] MvPolynomial (Fin 3) R :=
  AlgEquiv.ofAlgHom (p3AwayEquivPolyFwd R i) (p3AwayEquivPolyBwd R i)
    (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_proj_p3.{u}.p3AwayEquivPoly_right_inv R i)
    (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_proj_p3.{u}.p3AwayEquivPoly_left_inv R i)

/-- Affine chart isomorphism `Sec (sP3 R) (p3Open R i) ≃ₐ[R] R[t₀, t₁, t₂]`. -/
def p3ChartEquiv (i : Fin 4) : Sec (sP3 R) (p3Open R i) ≃ₐ[R] MvPolynomial (Fin 3) R :=
  (projBasicOpenSecEquiv (p3ZeroEquiv R) (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one).symm.trans
    (p3AwayEquivPoly R i)

end P3API

end ProjAPI

section CyclicThreefoldDefs

variable (K : Type u) [Field K] [CharZero K]
variable (H : MvPolynomial (Fin 4) K) (hH : H.IsHomogeneous 6)

include hH in
lemma cyclicGradedMonoid : SetLike.GradedMonoid (cyclicGrading K H) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_proj_p3.{u}.cyclicGradedMonoid K H hH

@[instance_reducible]
def cyclicGradedRing : GradedRing (cyclicGrading K H) where
  toGradedMonoid := cyclicGradedMonoid K H hH
  decompose' := cyclicGradedDecomp K H
  left_inv := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_proj_p3.{u}.cyclicGradedDecomp_left_inv K H hH
  right_inv := HodgeComputer.FourPlusTwoResidual.Proof.cyclic_proj_p3.{u}.cyclicGradedDecomp_right_inv K H hH

/-- Smooth weighted-projective cyclic threefold `T = Proj (K[x₀..x₃, u] / (u³ + H))`. -/
abbrev CyclicThreefold : Scheme.{u} :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  Proj (cyclicGrading K H)

/-- Ring isomorphism `K ≃+* (cyclicGrading K H 0)`. -/
def tkZeroEquiv [SetLike.GradedMonoid (cyclicGrading K H)] : K ≃+* cyclicGrading K H 0 where
  toFun c := ⟨⟨MvPolynomial.C c, 0, 0⟩, by
    refine ⟨MvPolynomial.isHomogeneous_C (Fin 4) c, ?_, ?_⟩ <;> simp⟩
  invFun x := x.1.p0.coeff 0
  left_inv c := by simp [MvPolynomial.coeff_C]
  right_inv x := by
    apply Subtype.ext
    apply CubicExt.ext
    · ext m
      by_cases hm : m = 0
      · subst hm; simp [MvPolynomial.coeff_C]
      · change (MvPolynomial.C (x.1.p0.coeff 0)).coeff m = x.1.p0.coeff m
        rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
        symm
        by_contra hne
        have hdeg := x.2.1 hne
        rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
        simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
        exact hm (Finsupp.ext fun i =>
          if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
    · have hp1 := x.2.2.1
      simp only [show ¬(2 ≤ 0) by decide, ↓reduceIte] at hp1
      exact hp1.symm
    · have hp2 := x.2.2.2
      simp only [show ¬(4 ≤ 0) by decide, ↓reduceIte] at hp2
      exact hp2.symm
  map_mul' c d := Subtype.ext (by
    apply CubicExt.ext <;> simp [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2])
  map_add' c d := Subtype.ext (by
    apply CubicExt.ext <;> simp)

/-- Structure morphism `sT : CyclicThreefold K H hH ⟶ Spec K`. -/
def sT : CyclicThreefold K H hH ⟶ Spec (CommRingCat.of K) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  sProj (tkZeroEquiv K H)

instance : (CyclicThreefold K H hH).IsSeparated := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  exact inferInstanceAs (Proj (cyclicGrading K H)).IsSeparated

/-- Graded ring hom `ofBase : P3Grad K →+*ᵍ cyclicGrading K H`. -/
def ofBaseGraded : P3Grad K →+*ᵍ cyclicGrading K H where
  __ := (CubicExt.ofBase (K := K) (h := H)).toRingHom
  map_mem {d x} hx := by
    refine ⟨hx, ?_, ?_⟩
    · split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]
    · split_ifs <;> [exact MvPolynomial.isHomogeneous_zero _ _ _; rfl]

omit [CharZero K] in
lemma ofBase_mem_cyclicGrading {d : ℕ} {P : MvPolynomial (Fin 4) K} (hP : P ∈ P3Grad K d) :
    ofBaseGraded K H P ∈ cyclicGrading K H d :=
  (ofBaseGraded K H).map_mem hP

omit [CharZero K] in
lemma ofBaseGraded_zeroEquiv [SetLike.GradedMonoid (cyclicGrading K H)] (c : K) :
    ofBaseGraded K H (p3ZeroEquiv K c : MvPolynomial (Fin 4) K) = (tkZeroEquiv K H c : CubicExt H) :=
  rfl

omit [CharZero K] in
lemma uElem_mem_cyclicGrading :
    CubicExt.uElem (h := H) ∈ cyclicGrading K H 2 := by
  refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, ?_, ?_⟩
  · simp [CubicExt.uElem, MvPolynomial.isHomogeneous_one]
  · simp [CubicExt.uElem]

/-- Standard coordinate affine open `D_+(ofBase x_i) ⊂ CyclicThreefold K H hH`. -/
def tkOpen4 (i : Fin 4) : (CyclicThreefold K H hH).Opens :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))

lemma isAffineOpen_tkOpen4 (i : Fin 4) : IsAffineOpen (tkOpen4 K H hH i) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) _
    (ofBase_mem_cyclicGrading K H (MvPolynomial.isHomogeneous_X K i)) Nat.zero_lt_one

/-- Graded deck automorphism `ω_T` of `cyclicGrading K H` (`u ↦ ζ • u`). -/
def omegaGraded (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    cyclicGrading K H →+*ᵍ cyclicGrading K H where
  __ := (CubicExt.deckAut (K := K) (h := H) ζ (zeta_cube hζ)).toRingHom
  map_mem {d x} hx := by
    refine ⟨hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1
      by_cases h2 : 2 ≤ d
      · simp only [h2, ↓reduceIte] at hx1 ⊢
        change (ζ • x.p1).IsHomogeneous (d - 2)
        rw [MvPolynomial.smul_eq_C_mul]
        have h := (MvPolynomial.isHomogeneous_C (Fin 4) ζ).mul hx1
        rw [zero_add] at h
        exact h
      · simp only [h2, ↓reduceIte] at hx1 ⊢
        change ζ • x.p1 = 0; rw [hx1, smul_zero]
    · have hx2 := hx.2.2
      by_cases h4 : 4 ≤ d
      · simp only [h4, ↓reduceIte] at hx2 ⊢
        change (ζ ^ 2 • x.p2).IsHomogeneous (d - 4)
        rw [MvPolynomial.smul_eq_C_mul]
        have h := (MvPolynomial.isHomogeneous_C (Fin 4) (ζ ^ 2)).mul hx2
        rw [zero_add] at h
        exact h
      · simp only [h4, ↓reduceIte] at hx2 ⊢
        change ζ ^ 2 • x.p2 = 0; rw [hx2, smul_zero]

omit [CharZero K] in
lemma omegaGraded_ofBaseGraded (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : MvPolynomial (Fin 4) K) :
    omegaGraded K H ζ hζ (ofBaseGraded K H p) = ofBaseGraded K H p := by
  apply CubicExt.ext
  · rfl
  · exact smul_zero ζ
  · exact smul_zero (ζ ^ 2)

omit [CharZero K] in
lemma omegaGraded_zeroEquiv [SetLike.GradedMonoid (cyclicGrading K H)] (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (c : K) :
    omegaGraded K H ζ hζ (tkZeroEquiv K H c : CubicExt H) = (tkZeroEquiv K H c : CubicExt H) :=
  omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.C c)

omit [CharZero K] in
lemma omegaGraded_bijective (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Function.Bijective (omegaGraded K H ζ hζ) :=
  (CubicExt.deckAut (K := K) (h := H) ζ (zeta_cube hζ)).bijective

/-- Deck automorphism `ω_T : CyclicThreefold K H hH ⟶ CyclicThreefold K H hH` (`u ↦ ζ • u`). -/
def omegaTK (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    CyclicThreefold K H hH ⟶ CyclicThreefold K H hH :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  Proj.map (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))

/-- Involution `σ_T` on `CubicExt H` when `σ(H) = H`: `(x₀, x₁, x₂, x₃, u) ↦ (x₀, x₁, -x₂, -x₃, u)`. -/
def sigmaCubicAut (hσH : sigmaP3Poly K H = H) :
    CubicExt (A := MvPolynomial (Fin 4) K) H ≃ₐ[K] CubicExt (A := MvPolynomial (Fin 4) K) H where
  toFun x := ⟨sigmaP3Poly K x.p0, sigmaP3Poly K x.p1, sigmaP3Poly K x.p2⟩
  invFun x := ⟨sigmaP3Poly K x.p0, sigmaP3Poly K x.p1, sigmaP3Poly K x.p2⟩
  left_inv x := CubicExt.ext ((sigmaP3Poly K).left_inv x.p0)
    ((sigmaP3Poly K).left_inv x.p1) ((sigmaP3Poly K).left_inv x.p2)
  right_inv x := CubicExt.ext ((sigmaP3Poly K).right_inv x.p0)
    ((sigmaP3Poly K).right_inv x.p1) ((sigmaP3Poly K).right_inv x.p2)
  map_add' x y := CubicExt.ext (map_add _ _ _) (map_add _ _ _) (map_add _ _ _)
  map_mul' x y := by
    apply CubicExt.ext <;>
      simp [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, map_sub, map_add, map_mul, hσH]
  commutes' c := by
    apply CubicExt.ext
    · exact (sigmaP3Poly K).commutes c
    · exact map_zero (sigmaP3Poly K)
    · exact map_zero (sigmaP3Poly K)

/-- Graded involution `σ_T` of `cyclicGrading K H` when `σ(H) = H`. -/
def sigmaGraded (hσH : sigmaP3Poly K H = H) :
    cyclicGrading K H →+*ᵍ cyclicGrading K H where
  __ := (sigmaCubicAut K H hσH).toRingHom
  map_mem {d x} hx := by
    refine ⟨sigmaP3Poly_isHomogeneous K hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1
      split_ifs at hx1 ⊢
      · exact sigmaP3Poly_isHomogeneous K hx1
      · change sigmaP3Poly K x.p1 = 0; rw [hx1, map_zero]
    · have hx2 := hx.2.2
      split_ifs at hx2 ⊢
      · exact sigmaP3Poly_isHomogeneous K hx2
      · change sigmaP3Poly K x.p2 = 0; rw [hx2, map_zero]

omit [CharZero K] in
lemma sigmaGraded_bijective (hσH : sigmaP3Poly K H = H) :
    Function.Bijective (sigmaGraded K H hσH) :=
  (sigmaCubicAut K H hσH).bijective

/-- Involution `σ_T : CyclicThreefold K H hH ⟶ CyclicThreefold K H hH` when `σ(H) = H`. -/
def sigmaTK (hσH : sigmaP3Poly K H = H) :
    CyclicThreefold K H hH ⟶ CyclicThreefold K H hH :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  Proj.map (sigmaGraded K H hσH)
    (irrelevant_le_map_of_graded_bij (sigmaGraded K H hσH) (sigmaGraded_bijective K H hσH))

instance isSeparated_P3 : (P3 K).IsSeparated :=
  inferInstanceAs (Proj (P3Grad K)).IsSeparated

/-- `H / x_i^6 = (H · G^6) / (x_i · G)^6` in `ProjSecAway (p3ZeroEquiv K) (x_i · G)`. -/
def hInAway (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
  HomogeneousLocalization.Away.mk (P3Grad K)
    (show MvPolynomial.X i * G ∈ P3Grad K (1 + e) from
      SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X K i) hG)
    6 (H * G ^ 6)
    (by
      have hG6 : G ^ 6 ∈ P3Grad K (6 * e) := by
        simpa [smul_eq_mul] using SetLike.pow_mem_graded 6 hG
      have hprod := SetLike.mul_mem_graded hH hG6
      simpa [smul_eq_mul, mul_add, mul_one] using hprod)

/-- `u / x_i^2 = (u · G^2) / (x_i · G)^2` in `ProjSecAway (tkZeroEquiv K H) (ofBase (x_i · G))`. -/
def uInAway (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  HomogeneousLocalization.Away.mk (cyclicGrading K H)
    ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X K i) hG))
    2 (CubicExt.uElem (h := H) * ofBaseGraded K H (G ^ 2))
    (by
      have hG2 : ofBaseGraded K H (G ^ 2) ∈ cyclicGrading K H (2 * e) := by
        have : G ^ 2 ∈ P3Grad K (2 * e) := by
          simpa [smul_eq_mul] using SetLike.pow_mem_graded 2 hG
        exact (ofBaseGraded K H).map_mem this
      have hprod := SetLike.mul_mem_graded (uElem_mem_cyclicGrading K H) hG2
      simpa [smul_eq_mul, mul_add, mul_one] using hprod)

/-- Cast a `CubicExt h₁` to `CubicExt h₂` along `h₁ = h₂`. -/
@[simp] def CubicExt.cast {A : Type u} [CommRing A] {h₁ h₂ : A} (x : CubicExt h₁) (_ : h₁ = h₂) : CubicExt h₂ :=
  ⟨x.p0, x.p1, x.p2⟩

end CyclicThreefoldDefs

section GlobalDataDefs

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}

/-- Smoothness hypothesis for a homogeneous degree-6 sextic `H ∈ K[x₀, x₁, x₂, x₃]`:
the Jacobian ideal `(∂₀ H, ∂₁ H, ∂₂ H, ∂₃ H)` contains all `D`-th powers of coordinates. -/
structure SmoothSextic (K : Type u) [Field K] (H : MvPolynomial (Fin 4) K) : Prop where
  isHomog : H.IsHomogeneous 6
  jac_irrel : ∃ D : ℕ, ∀ j : Fin 4,
    (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)

/-- Pair `(i, j) ∈ Fin 4 × Fin 4` indexing the `a`-th open of the 16-open cover `W_16`. -/
def w16Pair (a : Fin 16) : Fin 4 × Fin 4 :=
  (finProdFinEquiv (m := 4) (n := 4)).symm a

/-- Factor `G_{i,j}` of the 16-open cover `W_{i,j} = D_+(x_i · G_{i,j})`: `H` if `i = j`, `∂_j H` if `i ≠ j`. -/
def w16Factor (H : MvPolynomial (Fin 4) K) (p : Fin 4 × Fin 4) : MvPolynomial (Fin 4) K :=
  if p.1 = p.2 then H else MvPolynomial.pderiv p.2 H

def w16FactorDeg (p : Fin 4 × Fin 4) : ℕ :=
  if p.1 = p.2 then 6 else 5

/-- Polynomial `x_i · G_{i,j}` defining the `a`-th open of the 16-open cover `W_16`. -/
def w16Poly (H : MvPolynomial (Fin 4) K) (a : Fin 16) : MvPolynomial (Fin 4) K :=
  let p := w16Pair a
  MvPolynomial.X p.1 * w16Factor H p

def w16PolyDeg (a : Fin 16) : ℕ :=
  1 + w16FactorDeg (w16Pair a)

lemma w16PolyDeg_pos (a : Fin 16) : 0 < w16PolyDeg a := by
  unfold w16PolyDeg; omega

/-- Product polynomial `G_α` such that `∏_{k} w16Poly (α k) = X_i · G_α` where `i = (α 0).1`. -/
def w16InterTail (H : MvPolynomial (Fin 4) K) {q : ℕ} (α : Fin (q + 1) → Fin 16) :
    MvPolynomial (Fin 4) K :=
  w16Factor H (w16Pair (α 0)) * ∏ k : Fin q, w16Poly H (α k.succ)

def w16InterTailDeg {q : ℕ} (α : Fin (q + 1) → Fin 16) : ℕ :=
  w16FactorDeg (w16Pair (α 0)) + ∑ k : Fin q, w16PolyDeg (α k.succ)

section Order3Defs

variable {C D : KComplex.{u, v} K}

/-- Order-3 Reynolds projector onto the `μ`-eigenspace (`μ³ = 1`, `μ ∈ {1, ζ, ζ²}`):
`P_μ := (1/3) • (id + μ² • ω + μ • ω²)`. -/
def reynoldsProj (ω : KChainMap C C) (μ : K) : KChainMap C C where
  f n := (3 : K)⁻¹ • (LinearMap.id + (μ ^ 2) • ω.f n + μ • (ω.comp ω).f n)
  comm n := by
    ext x
    have h1 := LinearMap.congr_fun (ω.comm n) x
    have h2 := LinearMap.congr_fun ((ω.comp ω).comm n) x
    simp only [LinearMap.comp_apply] at h1 h2
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, h1, h2]

omit [CharZero K] in
lemma reynoldsProj_apply (ω : KChainMap C C) (μ : K) (n : ℤ) (x : C.obj n) :
    (reynoldsProj ω μ).f n x = (3 : K)⁻¹ • (x + μ ^ 2 • ω.f n x + μ • ω.f n (ω.f n x)) := rfl

end Order3Defs

/-- Canonical `K`-algebra isomorphism `Sec sX U ≃ₐ[K] Sec sX V` from an equality of opens `U = V`. -/
def secEquivOfEq {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (h : U = V) : Sec sX U ≃ₐ[K] Sec sX V :=
  AlgEquiv.ofAlgHom (secRes sX (le_of_eq h.symm)) (secRes sX (le_of_eq h))
    (by ext x; change (secRes sX (le_of_eq h.symm)).comp (secRes sX (le_of_eq h)) x = x; rw [secRes_comp, secRes_id]; rfl)
    (by ext x; change (secRes sX (le_of_eq h)).comp (secRes sX (le_of_eq h.symm)) x = x; rw [secRes_comp, secRes_id]; rfl)

private lemma openImmersion_le_preimage_image {X : Scheme.{u}} (U : X.Opens) (W : U.toScheme.Opens) :
    W ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ W) :=
  fun x hx => ⟨x, hx, rfl⟩

/-- Canonical `K`-algebra isomorphism `Sec sX V ≃ₐ[K] Sec (U.ι ≫ sX) W` induced by an open
immersion `U.ι` whenever `U.ι ''ᵁ W = V`. -/
def secEquivOfOpenImmersion {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : X.Opens) (W : U.toScheme.Opens) (V : X.Opens) (h : U.ι ''ᵁ W = V) :
    Sec sX V ≃ₐ[K] Sec (U.ι ≫ sX) W := by
  have hle : W ≤ U.ι ⁻¹ᵁ V := by
    rw [← h]; exact openImmersion_le_preimage_image U W
  let fwd : Sec sX V →ₐ[K] Sec (U.ι ≫ sX) W := secPullback (f := U.ι) rfl hle
  have hbij : Function.Bijective fwd := by
    have heq : fwd.toRingHom =
        ((X.presheaf.map (eqToHom h).op ≫ (U.ι.appIso W).hom).hom : Γ(X, V) →+* Γ(U.toScheme, W)) := by
      ext x
      change (U.ι.appLE V W hle).hom x = ((X.presheaf.map (eqToHom h).op ≫ (U.ι.appIso W).hom).hom) x
      rw [Scheme.Hom.appIso_hom' U.ι W, Scheme.Hom.map_appLE]
    have : IsIso (X.presheaf.map (eqToHom h).op ≫ (U.ι.appIso W).hom) := inferInstance
    rw [show (fwd : Sec sX V → Sec (U.ι ≫ sX) W) =
        (X.presheaf.map (eqToHom h).op ≫ (U.ι.appIso W).hom).hom from congrArg DFunLike.coe heq]
    exact (ConcreteCategory.isIso_iff_bijective _).mp this
  exact AlgEquiv.ofBijective fwd hbij

variable (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

end GlobalDataDefs

/-- Bundled core `CyclicThreefold` scheme, gluing, `SmoothSextic` cover, and Reynolds lemmas. -/
structure CyclicThreefoldCoreProp : Prop where
  sigmaP3_comp_sP3 : ∀ (R : Type u) [CommRing R], sigmaP3 R ≫ sP3 R = sP3 R
  iSup_tkOpen4_eq_top : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6), ⨆ i : Fin 4, tkOpen4 K H hH i = ⊤
  piTK_glue_compat : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (i j : Fin 4),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    Limits.pullback.fst
        (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one)
        (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X j))
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j)) Nat.zero_lt_one) ≫
      (Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i))) ≫
        Proj.awayι (P3Grad K) (MvPolynomial.X i) (mem_P3Grad_X K i) Nat.zero_lt_one) =
    Limits.pullback.snd
        (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one)
        (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X j))
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j)) Nat.zero_lt_one) ≫
      (Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X j))) ≫
        Proj.awayι (P3Grad K) (MvPolynomial.X j) (mem_P3Grad_X K j) Nat.zero_lt_one)
  omegaTK_pow_three : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0),
    omegaTK K H hH ζ hζ ≫ omegaTK K H hH ζ hζ ≫ omegaTK K H hH ζ hζ = 𝟙 (CyclicThreefold K H hH)
  sigmaTK_sq : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (hσH : sigmaP3Poly K H = H),
    sigmaTK K H hH hσH ≫ sigmaTK K H hH hσH = 𝟙 (CyclicThreefold K H hH)
  omegaTK_comm_sigmaTK : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (hσH : sigmaP3Poly K H = H),
    omegaTK K H hH ζ hζ ≫ sigmaTK K H hH hσH = sigmaTK K H hH hσH ≫ omegaTK K H hH ζ hζ
  uInAway_cube : ∀ (K : Type u) [Field K] [CharZero K] (H : MvPolynomial (Fin 4) K)
    (hH : H.IsHomogeneous 6) (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    (uInAway K H hH i G hG) ^ 3 =
      -(projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
        (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) (hInAway K H hH i G hG))
  pderiv_isHomog_five : ∀ {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K},
    H.IsHomogeneous 6 → ∀ j : Fin 4, (MvPolynomial.pderiv j H).IsHomogeneous 5
  euler_identity_poly : ∀ {K : Type u} [Field K] [CharZero K] {d : ℕ}
    (P : MvPolynomial (Fin 4) K), P.IsHomogeneous d →
    ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.pderiv k P = (d : K) • P
  smoothCover16_covers : ∀ {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (_hS : SmoothSextic K H), (⨆ a : Fin 16, Proj.basicOpen (P3Grad K) (w16Poly H a)) = ⊤
  reynoldsProj_mem_eigen : ∀ {K : Type u} [Field K] [CharZero K] {C : KComplex.{u, v} K}
    (ω : KChainMap C C), ω.comp (ω.comp ω) = KChainMap.id C →
    ∀ (μ : K), μ ^ 3 = 1 → ∀ (n : ℤ) (x : C.obj n),
    (reynoldsProj ω μ).f n x ∈ eigenSubmodule C ω μ n
  reynoldsToEigen_comp_incl : ∀ {K : Type u} [Field K] [CharZero K] {C : KComplex.{u, v} K}
    (ω : KChainMap C C) (_hω3 : ω.comp (ω.comp ω) = KChainMap.id C)
    (μ : K) (_hμ3 : μ ^ 3 = 1) (n : ℤ) (x : eigenSubmodule C ω μ n),
    (reynoldsProj ω μ).f n x.1 = x.1

end FptCyclicHomotopy


