-- Prove2me | Definitions.hex_c2.hex_3e.Def_HodgeComputerFPT_NormContactMap_Threefold
-- name    : HodgeComputerFPT_NormContactMap_Threefold
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:10:50.690933+00:00
-- url     : https://prove2.me/theorems/c23e1471-d7ae-51ee-a34b-cea5c4136606
-- title:
--   ## 4.1 Projective Space `ℙ³_K`, Weighted Threefold `T_K`, Cover `π`, and `G₆ = ⟨ω_T, σ_T⟩` -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_NormContactMap_Threefold` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactMap.lean

import Definitions.hex_18.hex_8e.Def_HodgeComputerFPT_NormContactMap_R1
import Theorems.hex_6b.hex_b7.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactMap_derR1
import Theorems.hex_57.hex_37.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactMap_offGraph_poly

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

theorem locR0ToR1_bijective : Function.Bijective locR0ToR1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_derR1.locR0ToR1_bijective

theorem psiPoly_zVarsR1_eq_genericH :
    psiPoly zVarsR1 = MvPolynomial.map (algebraMap K R1) FptSymbols.genericH :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_derR1.psiPoly_zVarsR1_eq_genericH

theorem exists_derR1 :
    ∃ D : Derivation K R1 R1,
      ∀ j : Fin 45, D (zVarsR1 j) = zPolyToR1 (vPoly j) * isUnit_zPolyToR1_deltaJac.unit⁻¹.1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_derR1.exists_derR1

/-- The canonical `K`-derivation `d/dt` on the smooth affine open `U₁ = Spec R₁`. -/
def derR1 : Derivation K R1 R1 := Classical.choose exists_derR1

theorem derR1_zVarsR1 (j : Fin 45) :
    derR1 (zVarsR1 j) = zPolyToR1 (vPoly j) * isUnit_zPolyToR1_deltaJac.unit⁻¹.1 :=
  Classical.choose_spec exists_derR1 j

theorem derR1_tParamR1 : derR1 tParamR1 = 1 := by
  rw [tParamR1, derR1_zVarsR1]
  have hv43 : vPoly ⟨43, by omega⟩ = deltaJac := by simp [vPoly]
  rw [hv43]
  exact isUnit_zPolyToR1_deltaJac.mul_val_inv

/-- Universal `R₁`-linear trivialization `Ω¹_{R₁/K} ≃ₗ[R₁] R₁` sending `dt ↦ 1`. -/
def omega1R1Equiv : KaehlerDifferential K R1 ≃ₗ[R1] R1 := by
  let phi : KaehlerDifferential K R1 →ₗ[R1] R1 := derR1.liftKaehlerDifferential
  let psi : R1 →ₗ[R1] KaehlerDifferential K R1 :=
    { toFun := fun r => r • KaehlerDifferential.D K R1 tParamR1
      map_add' := fun r s => add_smul r s _
      map_smul' := fun r s => by simp [smul_smul] }
  have hright : ∀ r : R1, phi (psi r) = r := fun r => by
    change derR1.liftKaehlerDifferential (r • KaehlerDifferential.D K R1 tParamR1) = r
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, derR1_tParamR1, smul_eq_mul, mul_one]
  have hleft : ∀ ω : KaehlerDifferential K R1, psi (phi ω) = ω := by
    have hcomp : psi.comp phi = LinearMap.id := by
      apply Derivation.liftKaehlerDifferential_unique
      ext x
      change (derR1.liftKaehlerDifferential (KaehlerDifferential.D K R1 x)) • KaehlerDifferential.D K R1 tParamR1 =
        KaehlerDifferential.D K R1 x
      rw [Derivation.liftKaehlerDifferential_comp_D]
      exact (HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_derR1.kaehler_D_eq_der_smul derR1 derR1_zVarsR1 x).symm
    intro ω
    exact congrFun (congrArg DFunLike.coe hcomp) ω
  exact LinearEquiv.ofLinearMap phi psi (LinearMap.ext hright) (LinearMap.ext hleft)

section SchemesOverK

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
open scoped TensorProduct

/-- Base point `Spec K` in `Scheme.{0}`. -/
abbrev SpecK : Scheme.{0} := Spec (CommRingCat.of K)

/-! ### 4.1 Projective Space `ℙ³_K`, Weighted Threefold `T_K`, Cover `π`, and `G₆ = ⟨ω_T, σ_T⟩` -/

/-- Homogeneous grading of `K[a, b, c, d]`. -/
abbrev P3Grad := MvPolynomial.homogeneousSubmodule (Fin 4) K

instance : GradedRing P3Grad := MvPolynomial.gradedAlgebra

/-- Projective 3-space `ℙ³_K = Proj K[a, b, c, d]` in `Scheme.{0}`. -/
abbrev P3_K : Scheme.{0} := Proj P3Grad

/-- Ring isomorphism `K ≃+* (P3Grad 0)`. -/
def p3ZeroEquiv : K ≃+* P3Grad 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 4) c⟩
  invFun x := x.1.coeff 0
  left_inv c := by simp [MvPolynomial.coeff_C]
  right_inv x := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp [MvPolynomial.coeff_C]
    · have hne0 : (0 : Fin 4 →₀ ℕ) ≠ m := Ne.symm hm
      change (MvPolynomial.C (x.1.coeff 0)).coeff m = x.1.coeff m
      rw [MvPolynomial.coeff_C]; simp only [hne0, ↓reduceIte]
      symm
      by_contra hne
      have hdeg := x.2 hne
      rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
      exact hm (Finsupp.ext fun i =>
        if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
  map_mul' c d := Subtype.ext (map_mul MvPolynomial.C c d)
  map_add' c d := Subtype.ext (map_add MvPolynomial.C c d)

/-- Structure morphism `sP3 : ℙ³_K ⟶ Spec K`. -/
def sP3 : P3_K ⟶ SpecK :=
  Proj.toSpecZero P3Grad ≫ Spec.map (CommRingCat.ofHom p3ZeroEquiv.toRingHom)

instance : P3_K.IsSeparated := inferInstance

instance : Algebra.FiniteType (P3Grad 0) (MvPolynomial (Fin 4) K) := by
  refine ⟨⟨Finset.univ.image (fun i : Fin 4 => (MvPolynomial.X i : MvPolynomial (Fin 4) K)), ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : MvPolynomial.C c = algebraMap (P3Grad 0) (MvPolynomial (Fin 4) K) (p3ZeroEquiv c) := rfl
    rw [hC]; exact Subalgebra.algebraMap_mem _ _
  | add u v hu hv => exact add_mem (hu trivial) (hv trivial)
  | mul_X u i hu =>
    exact mul_mem (hu trivial)
      (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))

instance : IsProper sP3 := by
  have : IsIso (CommRingCat.ofHom (R := K) (S := P3Grad 0) p3ZeroEquiv.toRingHom) :=
    ⟨CommRingCat.ofHom (R := P3Grad 0) (S := K) p3ZeroEquiv.symm.toRingHom,
      by apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact p3ZeroEquiv.left_inv x,
      by apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact p3ZeroEquiv.right_inv x⟩
  have : IsIso (Spec.map (CommRingCat.ofHom (R := K) (S := P3Grad 0) p3ZeroEquiv.toRingHom)) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

/-- Standard 4-open affine cover `{D_+(x_i)}` of `ℙ³_K`. -/
def p3Open (i : Fin 4) : P3_K.Opens := Proj.basicOpen P3Grad (MvPolynomial.X i)

theorem isAffineOpen_p3Open (i : Fin 4) : IsAffineOpen (p3Open i) :=
  Proj.isAffineOpen_basicOpen P3Grad (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X K i) Nat.zero_lt_one

theorem iSup_p3Open_eq_top : ⨆ i : Fin 4, p3Open i = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' P3Grad (fun i : Fin 4 => MvPolynomial.X i)
    (fun i => ⟨1, MvPolynomial.isHomogeneous_X K i⟩) ?_
  rw [eq_top_iff]
  intro p _
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : MvPolynomial.C c = algebraMap (P3Grad 0) (MvPolynomial (Fin 4) K) (p3ZeroEquiv c) := rfl
    rw [hC]; exact Subalgebra.algebraMap_mem _ _
  | add u v hu hv => exact add_mem (hu trivial) (hv trivial)
  | mul_X u i hu => exact mul_mem (hu trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- Smooth sextic complement `U_H = D_+(H_t) ⊂ ℙ³_K` (affine!). -/
def U_H : P3_K.Opens := Proj.basicOpen P3Grad FptSymbols.genericH

theorem genericH_isHomogeneous : FptSymbols.genericH.IsHomogeneous 6 := by
  change (MvPolynomial.map (algebraMap FptSymbols.ParamPoly K) (FptMonomials.universalH ℂ)).IsHomogeneous 6
  apply MvPolynomial.IsHomogeneous.map
  apply MvPolynomial.IsHomogeneous.sum
  intro idx _
  exact isHomogeneous_monomial_toExp (E44 idx) _ 6 (E44_deg idx)

theorem isAffineOpen_U_H : IsAffineOpen U_H :=
  Proj.isAffineOpen_basicOpen P3Grad FptSymbols.genericH genericH_isHomogeneous (by omega)

/-- Weighted homogeneous grading of `S(T_K) = K[a, b, c, d, u] / (u³ + H_t)`. -/
abbrev TKGrad := CyclicGradRing.grade K FptSymbols.genericH

instance : GradedRing TKGrad := CyclicGradRing.gradedRing genericH_isHomogeneous

/-- Smooth weighted-projective Calabi-Yau threefold `T_K = Proj S(T_K)` in `Scheme.{0}`. -/
abbrev T_K : Scheme.{0} := Proj TKGrad

/-- Degree-2 cyclic generator `u` in `CyclicGradRing K genericH`. -/
abbrev uTK : CyclicGradRing K FptSymbols.genericH := CyclicGradRing.uGen

/-- Ring isomorphism `K ≃+* (TKGrad 0)`. -/
def tkZeroEquiv : K ≃+* TKGrad 0 where
  toFun c := ⟨CyclicGradRing.ofBase (MvPolynomial.C c), by
    refine ⟨MvPolynomial.isHomogeneous_C (Fin 4) c, ?_, ?_⟩
    · change (if 2 ≤ 0 then _ else (0 : MvPolynomial (Fin 4) K) = 0); simp
    · change (if 4 ≤ 0 then _ else (0 : MvPolynomial (Fin 4) K) = 0); simp⟩
  invFun x := x.1.p0.coeff 0
  left_inv c := by simp [CyclicGradRing.ofBase, MvPolynomial.coeff_C]
  right_inv x := by
    apply Subtype.ext
    apply CyclicGradRing.ext
    · ext m
      by_cases hm : m = 0
      · subst hm; simp [CyclicGradRing.ofBase, MvPolynomial.coeff_C]
      · have hne0 : (0 : Fin 4 →₀ ℕ) ≠ m := Ne.symm hm
        change (MvPolynomial.C (x.1.p0.coeff 0)).coeff m = x.1.p0.coeff m
        rw [MvPolynomial.coeff_C]; simp only [hne0, ↓reduceIte]
        symm
        by_contra hne
        have hdeg := x.2.1 hne
        rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
        simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_eq_zero_iff] at hdeg
        exact hm (Finsupp.ext fun i => if hmem : i ∈ m.support then hdeg i hmem else Finsupp.notMem_support_iff.mp hmem)
    · have hp1 := x.2.2.1
      simp only [Nat.not_le.mpr (by omega : 0 < 2), ↓reduceIte] at hp1
      exact hp1.symm
    · have hp2 := x.2.2.2
      simp only [Nat.not_le.mpr (by omega : 0 < 4), ↓reduceIte] at hp2
      exact hp2.symm
  map_mul' c d := Subtype.ext (by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, CyclicGradRing.mul_p0,
      CyclicGradRing.mul_p1, CyclicGradRing.mul_p2])
  map_add' c d := Subtype.ext (by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase])

/-- Structure morphism `sTK : T_K ⟶ Spec K`. -/
def sTK : T_K ⟶ SpecK :=
  Proj.toSpecZero TKGrad ≫ Spec.map (CommRingCat.ofHom tkZeroEquiv.toRingHom)

instance : T_K.IsSeparated := inferInstance

instance : Algebra.FiniteType (TKGrad 0) (CyclicGradRing K FptSymbols.genericH) := by
  classical
  let Sgen : Finset (CyclicGradRing K FptSymbols.genericH) :=
    insert uTK
      (Finset.univ.image fun i : Fin 4 => CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i))
  refine ⟨⟨Sgen, ?_⟩⟩
  rw [eq_top_iff]
  have hbase : ∀ p : MvPolynomial (Fin 4) K,
      CyclicGradRing.ofBase (H := FptSymbols.genericH) p ∈ Algebra.adjoin (TKGrad 0) (Sgen : Set _) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hC : CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C c) =
          algebraMap (TKGrad 0) (CyclicGradRing K FptSymbols.genericH) (tkZeroEquiv c) := rfl
      rw [hC]; exact Subalgebra.algebraMap_mem _ _
    | add u v hu hv =>
      have : CyclicGradRing.ofBase (H := FptSymbols.genericH) (u + v) =
          CyclicGradRing.ofBase u + CyclicGradRing.ofBase v := map_add _ u v
      rw [this]; exact add_mem hu hv
    | mul_X u i hu =>
      have : CyclicGradRing.ofBase (H := FptSymbols.genericH) (u * MvPolynomial.X i) =
          CyclicGradRing.ofBase u * CyclicGradRing.ofBase (MvPolynomial.X i) := map_mul _ u _
      rw [this]
      refine mul_mem hu (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_)))
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hu : uTK ∈ Algebra.adjoin (TKGrad 0) (Sgen : Set _) :=
    Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  intro x _
  have hdecomp : x = CyclicGradRing.ofBase x.p0 +
      CyclicGradRing.ofBase x.p1 * uTK +
      CyclicGradRing.ofBase x.p2 * uTK ^ 2 := by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, uTK, CyclicGradRing.uGen, pow_two,
      CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]
  rw [hdecomp]
  exact add_mem (add_mem (hbase x.p0) (mul_mem (hbase x.p1) hu))
    (mul_mem (hbase x.p2) (pow_mem hu 2))

instance : IsProper sTK := by
  have : IsIso (CommRingCat.ofHom (R := K) (S := TKGrad 0) tkZeroEquiv.toRingHom) :=
    ⟨CommRingCat.ofHom (R := TKGrad 0) (S := K) tkZeroEquiv.symm.toRingHom,
      by apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact tkZeroEquiv.left_inv x,
      by apply CommRingCat.hom_ext; apply RingHom.ext; intro x; exact tkZeroEquiv.right_inv x⟩
  have : IsIso (Spec.map (CommRingCat.ofHom (R := K) (S := TKGrad 0) tkZeroEquiv.toRingHom)) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

/-- Helper: every positive-degree homogeneous polynomial lies in any ideal containing `ofBase (X i)`. -/
private theorem ofBase_homog_mem_of_X_mem (I : Ideal (CyclicGradRing K FptSymbols.genericH))
    (hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ I)
    {d : ℕ} (hd : 0 < d) (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d) :
    CyclicGradRing.ofBase (H := FptSymbols.genericH) p ∈ I := by
  rw [p.as_sum]
  have hsum : CyclicGradRing.ofBase (H := FptSymbols.genericH)
      (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m)) =
      ∑ m ∈ p.support, CyclicGradRing.ofBase (MvPolynomial.monomial m (p.coeff m)) := map_sum _ _ _
  rw [hsum]
  refine Ideal.sum_mem I fun m hm => ?_
  have hm_deg := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hm_deg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hm_deg
  have hne : m ≠ 0 := fun h0 => by rw [h0] at hm_deg; simp at hm_deg; omega
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, m i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hji : i = j
    · subst hji; simp only [↓reduceIte]; omega
    · simp only [hji, ↓reduceIte, tsub_zero, add_zero]
  have hm_split : MvPolynomial.monomial m (p.coeff m) =
      MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m) * MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hadd]
  rw [hm_split, map_mul]
  exact Ideal.mul_mem_left I _ (hX i)

/-- Helper: any homogeneous ideal of `CyclicGradRing K H` containing `{ofBase (X i)}` and `uTK`
contains the irrelevant ideal `TKGrad₊`. -/
private theorem irrelevant_le_of_mem_X_and_u (I : Ideal (CyclicGradRing K FptSymbols.genericH))
    (hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ I)
    (hu : uTK ∈ I) :
    (HomogeneousIdeal.irrelevant TKGrad).toIdeal ≤ I := by
  classical
  intro x hx
  have h0 : (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 := by
    have := (HomogeneousIdeal.mem_irrelevant_iff TKGrad x).mp hx
    simpa [GradedRing.proj_apply] using this
  have hx_sum : x = ∑ d ∈ (DirectSum.decompose TKGrad x).support,
      (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH) :=
    (DirectSum.sum_support_decompose TKGrad x).symm
  rw [hx_sum]
  refine Ideal.sum_mem I fun d hd => ?_
  have hd_pos : 0 < d := by
    by_contra h0'; have hd0 : d = 0 := by omega
    subst hd0
    have hmem : (DirectSum.decompose TKGrad x 0 : TKGrad 0) ≠ 0 := DFinsupp.mem_support_iff.mp hd
    exact hmem (Subtype.ext h0)
  let y : CyclicGradRing K FptSymbols.genericH := (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)
  have hy_mem : y ∈ TKGrad d := (DirectSum.decompose TKGrad x d).2
  have hy_decomp : y = CyclicGradRing.ofBase y.p0 +
      CyclicGradRing.ofBase y.p1 * uTK +
      CyclicGradRing.ofBase y.p2 * uTK ^ 2 := by
    apply CyclicGradRing.ext <;> simp [CyclicGradRing.ofBase, uTK, CyclicGradRing.uGen, pow_two,
      CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2]
  change y ∈ I
  rw [hy_decomp]
  refine Ideal.add_mem I (Ideal.add_mem I ?_ ?_) ?_
  · exact ofBase_homog_mem_of_X_mem I hX hd_pos y.p0 hy_mem.1
  · exact Ideal.mul_mem_left I _ hu
  · rw [pow_two, ← mul_assoc]; exact Ideal.mul_mem_left I _ hu

/-- Standard 4-open affine cover `{D_+(ofBase x_i)}` of `T_K`. -/
def tkOpen4 (i : Fin 4) : T_K.Opens :=
  Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i))

theorem ofBase_X_mem_TKGrad (i : Fin 4) :
    CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ TKGrad 1 := by
  refine ⟨MvPolynomial.isHomogeneous_X K i, ?_, ?_⟩
  · simp [CyclicGradRing.ofBase]
  · simp [CyclicGradRing.ofBase]

theorem isAffineOpen_tkOpen4 (i : Fin 4) : IsAffineOpen (tkOpen4 i) :=
  Proj.isAffineOpen_basicOpen TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one

theorem iSup_tkOpen4_eq_top : ⨆ i : Fin 4, tkOpen4 i = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra hnot
  push Not at hnot
  have hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal.toIdeal := by
    intro i
    have hi := hnot i
    have hi' : CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal := by
      simpa only [tkOpen4, Proj.mem_basicOpen, not_not] using hi
    exact hi'
  have hH_mem : CyclicGradRing.ofBase (H := FptSymbols.genericH) FptSymbols.genericH ∈ x.asHomogeneousIdeal.toIdeal :=
    ofBase_homog_mem_of_X_mem x.asHomogeneousIdeal.toIdeal hX (by omega) FptSymbols.genericH genericH_isHomogeneous
  have hu3 : uTK ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
    rw [uTK, CyclicGradRing.uGen_cube]
    exact neg_mem hH_mem
  have hu : uTK ∈ x.asHomogeneousIdeal.toIdeal :=
    x.isPrime.mem_of_pow_mem 3 hu3
  exact x.not_irrelevant_le (irrelevant_le_of_mem_X_and_u x.asHomogeneousIdeal.toIdeal hX hu)

/-- The 5 Jacobian generators of `T_K`: `G_0..G_3 = ∂_j H_t` (deg 5) and `G_4 = 3 u²` (deg 4). -/
def tkJacGen : Fin 5 → CyclicGradRing K FptSymbols.genericH
  | ⟨0, _⟩ => CyclicGradRing.ofBase (MvPolynomial.pderiv 0 FptSymbols.genericH)
  | ⟨1, _⟩ => CyclicGradRing.ofBase (MvPolynomial.pderiv 1 FptSymbols.genericH)
  | ⟨2, _⟩ => CyclicGradRing.ofBase (MvPolynomial.pderiv 2 FptSymbols.genericH)
  | ⟨3, _⟩ => CyclicGradRing.ofBase (MvPolynomial.pderiv 3 FptSymbols.genericH)
  | ⟨4, _⟩ => (3 : K) • uTK ^ 2

def tkJacDeg : Fin 5 → ℕ := ![5, 5, 5, 5, 4]

theorem tkJacGen_mem_TKGrad (i : Fin 5) : tkJacGen i ∈ TKGrad (tkJacDeg i) := by
  fin_cases i
  · exact ⟨pderiv_isHomogeneous genericH_isHomogeneous 0,
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨pderiv_isHomogeneous genericH_isHomogeneous 1,
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨pderiv_isHomogeneous genericH_isHomogeneous 2,
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · exact ⟨pderiv_isHomogeneous genericH_isHomogeneous 3,
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
      by simp [tkJacGen, tkJacDeg, CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩
  · refine ⟨by simp [tkJacGen, uTK, CyclicGradRing.uGen, pow_two, MvPolynomial.isHomogeneous_zero], ?_, ?_⟩
    · simp [tkJacGen, tkJacDeg, uTK, CyclicGradRing.uGen, pow_two, MvPolynomial.isHomogeneous_zero]
    · have h1 : ((3 : K) • uTK ^ 2).p2 = MvPolynomial.C (3 : K) := by
        simp [uTK, CyclicGradRing.uGen, pow_two, MvPolynomial.C_eq_smul_one]
      change (if 4 ≤ 4 then ((3 : K) • uTK ^ 2).p2.IsHomogeneous (4 - 4) else _)
      simp only [le_refl, ↓reduceIte, tsub_self, h1]
      exact MvPolynomial.isHomogeneous_C (Fin 4) (3 : K)

/-- Smooth 5-open Jacobian affine cover `{D_+(G_i)}` of `T_K`. -/
def tkOpen5 (i : Fin 5) : T_K.Opens := Proj.basicOpen TKGrad (tkJacGen i)

theorem isAffineOpen_tkOpen5 (i : Fin 5) : IsAffineOpen (tkOpen5 i) :=
  Proj.isAffineOpen_basicOpen TKGrad (tkJacGen i) (tkJacGen_mem_TKGrad i) (by fin_cases i <;> decide)

theorem iSup_tkOpen5_eq_top : ⨆ i : Fin 5, tkOpen5 i = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra hnot
  push Not at hnot
  have hG : ∀ i : Fin 5, tkJacGen i ∈ x.asHomogeneousIdeal.toIdeal := fun i => by
    have hi := hnot i
    have hi' : tkJacGen i ∈ x.asHomogeneousIdeal := by
      simpa only [tkOpen5, Proj.mem_basicOpen, not_not] using hi
    exact hi'
  have hu2 : uTK ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := by
    have h4 : (3 : K) • uTK ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := hG 4
    have h3 : (3 : K) ≠ 0 := by norm_num
    have hsm := Ideal.mul_mem_left x.asHomogeneousIdeal.toIdeal
      (CyclicGradRing.ofBase (MvPolynomial.C (3 : K)⁻¹)) h4
    have heq : CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C (3 : K)⁻¹) *
        ((3 : K) • uTK ^ 2) = uTK ^ 2 := by
      rw [mul_smul_comm]
      have hsc : CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C (3 : K)⁻¹) =
          algebraMap K (CyclicGradRing K FptSymbols.genericH) (3 : K)⁻¹ := rfl
      rw [hsc, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ h3, one_smul]
    rwa [heq] at hsm
  have hu : uTK ∈ x.asHomogeneousIdeal.toIdeal :=
    x.isPrime.mem_of_pow_mem 2 hu2
  have hX : ∀ i : Fin 4, CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal.toIdeal := by
    intro i
    have hi : (Finsupp.single i 65) 0 + (Finsupp.single i 65) 1 +
        (Finsupp.single i 65) 2 + (Finsupp.single i 65) 3 = 65 := by fin_cases i <;> simp
    obtain ⟨q, _, hq⟩ := genericH_deg65_homog_mem (Finsupp.single i 65) hi
    have h65 : (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i)) ^ 65 ∈
        x.asHomogeneousIdeal.toIdeal := by
      rw [← map_pow, MvPolynomial.X_pow_eq_monomial, hq, map_sum]
      refine Ideal.sum_mem _ fun j _ => ?_
      rw [map_mul]
      refine Ideal.mul_mem_left _ _ ?_
      fin_cases j
      · exact hG 0
      · exact hG 1
      · exact hG 2
      · exact hG 3
    exact x.isPrime.mem_of_pow_mem 65 h65
  exact x.not_irrelevant_le (irrelevant_le_of_mem_X_and_u x.asHomogeneousIdeal.toIdeal hX hu)

/-- Graded ring hom `ofBase : P3Grad →+*ᵍ TKGrad`. -/
def ofBaseGraded : P3Grad →+*ᵍ TKGrad where
  __ := CyclicGradRing.ofBase (H := FptSymbols.genericH)
  map_mem {d x} hx := by
    refine ⟨hx, ?_, ?_⟩
    · by_cases h : 2 ≤ d <;> simp [CyclicGradRing.ofBase, h, MvPolynomial.isHomogeneous_zero]
    · by_cases h : 4 ≤ d <;> simp [CyclicGradRing.ofBase, h, MvPolynomial.isHomogeneous_zero]

private lemma x_mem_P3Grad (i : Fin 4) : MvPolynomial.X i ∈ P3Grad 1 :=
  MvPolynomial.isHomogeneous_X K i

private def ofBaseAwayMap (i : Fin 4) :
    HomogeneousLocalization.Away P3Grad (MvPolynomial.X i) →+*
      HomogeneousLocalization.Away TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i)) :=
  HomogeneousLocalization.map ofBaseGraded (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp only [map_pow]; rfl⟩)

private theorem awayMap_away_mk {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {f g x : A} {df dg : ℕ} (hf : f ∈ 𝒜 df) (hg : g ∈ 𝒜 dg) (hx : x = f * g)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • df)) :
    HomogeneousLocalization.awayMap 𝒜 hg hx (HomogeneousLocalization.Away.mk 𝒜 hf n a ha) =
      HomogeneousLocalization.mk (⟨n • df + n • dg,
        ⟨a * g ^ n, SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hg)⟩,
        ⟨x ^ n, by
          rw [hx, mul_pow]
          exact SetLike.mul_mem_graded (SetLike.pow_mem_graded n hf) (SetLike.pow_mem_graded n hg)⟩,
        ⟨n, rfl⟩⟩ : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers x)) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk]
  exact HomogeneousLocalization.val_awayMap_mk 𝒜 hg hx (n • df) ⟨a, ha⟩ n (SetLike.pow_mem_graded n hf)

/-- 4-open affine cover of `T_K` as a `Scheme.OpenCover`. -/
@[simps! I₀ X f]
def tkOpen4Cover : T_K.OpenCover where
  I₀ := Fin 4
  X i := Spec (CommRingCat.of (HomogeneousLocalization.Away TKGrad
    (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i))))
  f i := Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    have hx : x ∈ ⨆ i : Fin 4, tkOpen4 i := by rw [iSup_tkOpen4_eq_top]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    have hrange : (Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one).opensRange = tkOpen4 i :=
      Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one
    rw [← hrange] at hi
    exact ⟨i, hi⟩

private theorem piTK_glue_compat (i j : Fin 4) :
    pullback.fst (Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one)
        (Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad j) Nat.zero_lt_one) ≫
      Spec.map (CommRingCat.ofHom (ofBaseAwayMap i)) ≫
        Proj.awayι P3Grad (MvPolynomial.X i) (x_mem_P3Grad i) Nat.zero_lt_one =
    pullback.snd (Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one)
        (Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad j) Nat.zero_lt_one) ≫
      Spec.map (CommRingCat.ofHom (ofBaseAwayMap j)) ≫
        Proj.awayι P3Grad (MvPolynomial.X j) (x_mem_P3Grad j) Nat.zero_lt_one := by
  let iso := Proj.pullbackAwayιIso TKGrad (ofBase_X_mem_TKGrad i) Nat.zero_lt_one
    (ofBase_X_mem_TKGrad j) Nat.zero_lt_one rfl
  rw [← cancel_epi iso.inv]
  rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  let gL : HomogeneousLocalization.Away P3Grad (MvPolynomial.X i * MvPolynomial.X j) →+*
      HomogeneousLocalization.Away TKGrad
        (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X i) *
         CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X j)) :=
    HomogeneousLocalization.map ofBaseGraded (by
      rintro _ ⟨n, rfl⟩
      exact ⟨n, by simp only [map_pow, map_mul]; rfl⟩)
  have hL : CommRingCat.ofHom (ofBaseAwayMap i) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad j) rfl) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad j) rfl) ≫
      CommRingCat.ofHom gL := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective _ (x_mem_P3Grad i)
    have hmap : ofBaseAwayMap i (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad i) n a ha) =
        HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad i) n (ofBaseGraded a)
          (ofBaseGraded.map_mem ha) := by
      apply HomogeneousLocalization.val_injective
      rw [ofBaseAwayMap, HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
        HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
      simp only [map_pow]; rfl
    change HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad j) rfl
        (ofBaseAwayMap i (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad i) n a ha)) =
      gL (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad j) rfl
        (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad i) n a ha))
    rw [hmap, awayMap_away_mk (ofBase_X_mem_TKGrad i) (ofBase_X_mem_TKGrad j) rfl,
      awayMap_away_mk (x_mem_P3Grad i) (x_mem_P3Grad j) rfl]
    apply HomogeneousLocalization.val_injective
    simp only [gL, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, map_mul, map_pow]
    rfl
  have hR : CommRingCat.ofHom (ofBaseAwayMap j) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad i) (mul_comm _ _)) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad i) (mul_comm _ _)) ≫
      CommRingCat.ofHom gL := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective _ (x_mem_P3Grad j)
    have hmap : ofBaseAwayMap j (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad j) n a ha) =
        HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad j) n (ofBaseGraded a)
          (ofBaseGraded.map_mem ha) := by
      apply HomogeneousLocalization.val_injective
      rw [ofBaseAwayMap, HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
        HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
      simp only [map_pow]; rfl
    change HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad i) (mul_comm _ _)
        (ofBaseAwayMap j (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad j) n a ha)) =
      gL (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad i) (mul_comm _ _)
        (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad j) n a ha))
    rw [hmap, awayMap_away_mk (ofBase_X_mem_TKGrad j) (ofBase_X_mem_TKGrad i) (mul_comm _ _),
      awayMap_away_mk (x_mem_P3Grad j) (x_mem_P3Grad i) (mul_comm _ _)]
    apply HomogeneousLocalization.val_injective
    simp only [gL, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, map_mul, map_pow]
    rfl
  rw [hL, hR, Spec.map_comp_assoc, Spec.map_comp_assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

/-- Degree-3 branched covering morphism `π : T_K ⟶ ℙ³_K` constructed by gluing over `tkOpen4Cover`. -/
def piTK : T_K ⟶ P3_K :=
  tkOpen4Cover.glueMorphisms
    (fun (i : Fin 4) =>
      Spec.map (CommRingCat.ofHom (ofBaseAwayMap i)) ≫
        Proj.awayι P3Grad (MvPolynomial.X i) (x_mem_P3Grad i) Nat.zero_lt_one)
    piTK_glue_compat

theorem awayι_comp_piTK (i : Fin 4) :
    Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ piTK =
      Spec.map (CommRingCat.ofHom (ofBaseAwayMap i)) ≫
        Proj.awayι P3Grad (MvPolynomial.X i) (x_mem_P3Grad i) Nat.zero_lt_one :=
  tkOpen4Cover.ι_glueMorphisms _ _ i

theorem piTK_comp_sP3 : piTK ≫ sP3 = sTK := by
  apply tkOpen4Cover.hom_ext
  intro (i : Fin 4)
  change Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ (piTK ≫ sP3) =
    Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ sTK
  rw [← Category.assoc, awayι_comp_piTK i, sP3, sTK]
  have h1 := Proj.awayι_toSpecZero_assoc P3Grad (MvPolynomial.X i) (x_mem_P3Grad i) Nat.zero_lt_one
    (Spec.map (CommRingCat.ofHom p3ZeroEquiv.toRingHom))
  have h2 := Proj.awayι_toSpecZero_assoc TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one
    (Spec.map (CommRingCat.ofHom tkZeroEquiv.toRingHom))
  rw [Category.assoc, h1, h2, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg (fun φ => Spec.map φ) ?_
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  apply HomogeneousLocalization.val_injective
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    p3ZeroEquiv, tkZeroEquiv, HomogeneousLocalization.fromZeroRingHom, ofBaseAwayMap]
  rfl

theorem genericH_sigma_even : CyclicGradRing.sigmaPoly K FptSymbols.genericH = FptSymbols.genericH := by
  have hsum : FptSymbols.genericH =
      ∑ idx : Fin 44, MvPolynomial.monomial (toExp (E44 idx))
        (algebraMap FptSymbols.ParamPoly K (MvPolynomial.X idx)) := by
    change MvPolynomial.map (algebraMap FptSymbols.ParamPoly K) (FptMonomials.universalH ℂ) = _
    simp only [FptMonomials.universalH, map_sum, MvPolynomial.map_monomial]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [sigmaPoly_monomial]
  have hev : (toExp (E44 idx) 2 + toExp (E44 idx) 3) % 2 = 0 := FptMonomials.E44_even idx
  rw [Even.neg_one_pow (Nat.even_iff.mpr hev), one_mul]

/-- `ω_T` graded automorphism of `CyclicGradRing K genericH` (`u ↦ ζ₃ u`). -/
def omegaGraded : TKGrad →+*ᵍ TKGrad where
  __ := (CyclicGradRing.omegaAut (K := K) (H := FptSymbols.genericH) zeta3K zeta3K_cube).toRingHom
  map_mem {d x} hx := by
    refine ⟨hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1
      by_cases h : 2 ≤ d
      · simp only [h, ↓reduceIte] at hx1 ⊢
        change (zeta3K • x.p1).IsHomogeneous (d - 2)
        rw [MvPolynomial.smul_eq_C_mul]
        have hmul := (MvPolynomial.isHomogeneous_C (Fin 4) zeta3K).mul hx1
        rwa [zero_add] at hmul
      · simp only [h, ↓reduceIte] at hx1 ⊢
        change zeta3K • x.p1 = 0
        rw [hx1, smul_zero]
    · have hx2 := hx.2.2
      by_cases h : 4 ≤ d
      · simp only [h, ↓reduceIte] at hx2 ⊢
        change (zeta3K ^ 2 • x.p2).IsHomogeneous (d - 4)
        rw [MvPolynomial.smul_eq_C_mul]
        have hmul := (MvPolynomial.isHomogeneous_C (Fin 4) (zeta3K ^ 2)).mul hx2
        rwa [zero_add] at hmul
      · simp only [h, ↓reduceIte] at hx2 ⊢
        change zeta3K ^ 2 • x.p2 = 0
        rw [hx2, smul_zero]

/-- `σ_T` graded automorphism of `CyclicGradRing K genericH` (`(a,b,c,d,u) ↦ (a,b,-c,-d,u)`). -/
def sigmaGraded : TKGrad →+*ᵍ TKGrad where
  __ := (CyclicGradRing.sigmaAut (K := K) (H := FptSymbols.genericH) genericH_sigma_even).toRingHom
  map_mem {d x} hx := by
    have hsig_hom : ∀ (n : ℕ) (p : MvPolynomial (Fin 4) K), p.IsHomogeneous n →
        (CyclicGradRing.sigmaPoly K p).IsHomogeneous n := by
      intro n p hp
      rw [p.as_sum, map_sum]
      apply MvPolynomial.IsHomogeneous.sum
      intro m hm
      rw [sigmaPoly_monomial]
      apply MvPolynomial.isHomogeneous_monomial
      rw [exp_degree_eq]
      exact isHomogeneous_coeff_deg hp (MvPolynomial.mem_support_iff.mp hm)
    refine ⟨hsig_hom d x.p0 hx.1, ?_, ?_⟩
    · have hx1 := hx.2.1
      by_cases h : 2 ≤ d
      · simp only [h, ↓reduceIte] at hx1 ⊢; exact hsig_hom (d - 2) x.p1 hx1
      · simp only [h, ↓reduceIte] at hx1 ⊢; change CyclicGradRing.sigmaPoly K x.p1 = 0; rw [hx1, map_zero]
    · have hx2 := hx.2.2
      by_cases h : 4 ≤ d
      · simp only [h, ↓reduceIte] at hx2 ⊢; exact hsig_hom (d - 4) x.p2 hx2
      · simp only [h, ↓reduceIte] at hx2 ⊢; change CyclicGradRing.sigmaPoly K x.p2 = 0; rw [hx2, map_zero]

private theorem irrelevant_le_map_of_graded_bij (f : TKGrad →+*ᵍ TKGrad)
    (hf : Function.Bijective f) :
    HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map f := by
  classical
  intro y hy
  obtain ⟨x, rfl⟩ := hf.2 y
  refine Ideal.mem_map_of_mem f.toRingHom ?_
  have hy' : GradedRing.proj TKGrad 0 (f x) = 0 := (HomogeneousIdeal.mem_irrelevant_iff TKGrad (f x)).mp hy
  change x ∈ HomogeneousIdeal.irrelevant TKGrad
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  have hdec : DirectSum.decompose TKGrad (f x) 0 =
      ⟨f (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH),
        f.map_mem (DirectSum.decompose TKGrad x 0).2⟩ := by
    have hsum : f x = ∑ d ∈ (DirectSum.decompose TKGrad x).support,
        f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose TKGrad x]
      exact map_sum f _ _
    have hds_sum : ∀ (s : Finset ℕ) (g : ℕ → DirectSum ℕ fun i => TKGrad i),
        (∑ d ∈ s, g d) 0 = ∑ d ∈ s, g d 0 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    have hp0 : DirectSum.decompose TKGrad (f x) 0 =
        ∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad (f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 := by
      have h1 := congrArg (DirectSum.decomposeAddEquiv TKGrad) hsum
      rw [map_sum] at h1
      have h2 := congrFun (congrArg DFunLike.coe h1) 0
      rw [DirectSum.decomposeAddEquiv_apply] at h2
      rw [h2, hds_sum]
      rfl
    rw [hp0]
    by_cases h0 : 0 ∈ (DirectSum.decompose TKGrad x).support
    · rw [Finset.sum_eq_single 0]
      · exact Subtype.ext (DirectSum.decompose_of_mem_same TKGrad (f.map_mem (DirectSum.decompose TKGrad x 0).2))
      · intro d _ hd0
        have hmem : f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH) ∈ TKGrad d :=
          f.map_mem (DirectSum.decompose TKGrad x d).2
        exact Subtype.ext (DirectSum.decompose_of_mem_ne TKGrad hmem hd0)
      · intro hnot; exact (hnot h0).elim
    · have hx0 : (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 := by
        have := DFinsupp.notMem_support_iff.mp h0
        exact congrArg Subtype.val this
      apply Subtype.ext
      change (∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad (f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 : TKGrad 0).1 =
        f (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH)
      rw [hx0, map_zero]
      have hsum0 : (∑ d ∈ (DirectSum.decompose TKGrad x).support,
          DirectSum.decompose TKGrad (f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH)) 0 : TKGrad 0) = 0 := by
        apply Finset.sum_eq_zero; intro d hd
        have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
        have hmem : f (DirectSum.decompose TKGrad x d : CyclicGradRing K FptSymbols.genericH) ∈ TKGrad d :=
          f.map_mem (DirectSum.decompose TKGrad x d).2
        exact Subtype.ext (DirectSum.decompose_of_mem_ne TKGrad hmem hd0)
      rw [hsum0]; rfl
  have h0eq : f (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 := by
    have hval : (DirectSum.decompose TKGrad (f x) 0 : CyclicGradRing K FptSymbols.genericH) =
        f (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) := congrArg Subtype.val hdec
    rw [← hval]
    simpa [GradedRing.proj_apply] using hy'
  have hx0 : (DirectSum.decompose TKGrad x 0 : CyclicGradRing K FptSymbols.genericH) = 0 :=
    hf.1 (h0eq.trans (map_zero f).symm)
  simpa [GradedRing.proj_apply] using hx0

theorem omegaGraded_bijective : Function.Bijective omegaGraded :=
  (CyclicGradRing.omegaAut (K := K) (H := FptSymbols.genericH) zeta3K zeta3K_cube).bijective

theorem sigmaGraded_bijective : Function.Bijective sigmaGraded :=
  (CyclicGradRing.sigmaAut (K := K) (H := FptSymbols.genericH) genericH_sigma_even).bijective

/-- Automorphism `ω_T : T_K ⟶ T_K` (`u ↦ ζ₃ u`). -/
def omegaTK : T_K ⟶ T_K :=
  Proj.map omegaGraded (irrelevant_le_map_of_graded_bij omegaGraded omegaGraded_bijective)

/-- Automorphism `σ_T : T_K ⟶ T_K` (`(a,b,c,d,u) ↦ (a,b,-c,-d,u)`). -/
def sigmaTK : T_K ⟶ T_K :=
  Proj.map sigmaGraded (irrelevant_le_map_of_graded_bij sigmaGraded sigmaGraded_bijective)

private theorem proj_map_congr {f g : TKGrad →+*ᵍ TKGrad} (h : f = g)
    (hf : HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map f)
    (hg : HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map g) :
    Proj.map f hf = Proj.map g hg := by
  subst h; rfl

theorem omegaTK_pow_three : omegaTK ≫ omegaTK ≫ omegaTK = 𝟙 T_K := by
  have hcomp : omegaGraded.comp (omegaGraded.comp omegaGraded) = GradedRingHom.id TKGrad := by
    apply GradedRingHom.ext; intro x
    apply CyclicGradRing.ext
    · rfl
    · change zeta3K • (zeta3K • (zeta3K • x.p1)) = x.p1
      rw [smul_smul, smul_smul, show zeta3K * zeta3K * zeta3K = zeta3K ^ 3 by ring,
        zeta3K_cube, one_smul]
    · change zeta3K ^ 2 • (zeta3K ^ 2 • (zeta3K ^ 2 • x.p2)) = x.p2
      rw [smul_smul, smul_smul, show zeta3K ^ 2 * zeta3K ^ 2 * zeta3K ^ 2 = (zeta3K ^ 3) ^ 2 by ring,
        zeta3K_cube, one_pow, one_smul]
  rw [omegaTK, ← Proj.map_comp, ← Proj.map_comp]
  exact (proj_map_congr hcomp _ _).trans Proj.map_id

theorem sigmaTK_sq : sigmaTK ≫ sigmaTK = 𝟙 T_K := by
  have hcomp : sigmaGraded.comp sigmaGraded = GradedRingHom.id TKGrad := by
    apply GradedRingHom.ext; intro x
    apply CyclicGradRing.ext
    · change CyclicGradRing.sigmaPoly K (CyclicGradRing.sigmaPoly K x.p0) = x.p0
      exact (CyclicGradRing.sigmaPoly K).left_inv x.p0
    · change CyclicGradRing.sigmaPoly K (CyclicGradRing.sigmaPoly K x.p1) = x.p1
      exact (CyclicGradRing.sigmaPoly K).left_inv x.p1
    · change CyclicGradRing.sigmaPoly K (CyclicGradRing.sigmaPoly K x.p2) = x.p2
      exact (CyclicGradRing.sigmaPoly K).left_inv x.p2
  rw [sigmaTK, ← Proj.map_comp]
  exact (proj_map_congr hcomp _ _).trans Proj.map_id

theorem omegaTK_comm_sigmaTK : omegaTK ≫ sigmaTK = sigmaTK ≫ omegaTK := by
  have hcomp : omegaGraded.comp sigmaGraded = sigmaGraded.comp omegaGraded := by
    apply GradedRingHom.ext; intro x
    apply CyclicGradRing.ext
    · rfl
    · change zeta3K • CyclicGradRing.sigmaPoly K x.p1 = CyclicGradRing.sigmaPoly K (zeta3K • x.p1)
      exact (map_smul (CyclicGradRing.sigmaPoly K) zeta3K x.p1).symm
    · change zeta3K ^ 2 • CyclicGradRing.sigmaPoly K x.p2 = CyclicGradRing.sigmaPoly K (zeta3K ^ 2 • x.p2)
      exact (map_smul (CyclicGradRing.sigmaPoly K) (zeta3K ^ 2) x.p2).symm
  rw [omegaTK, sigmaTK, ← Proj.map_comp, ← Proj.map_comp]
  exact proj_map_congr hcomp _ _

private theorem exists_offGraph_poly_raw :
    ∃ (D : ℕ) (F0 : MvPolynomial (Fin 4) K),
      0 < D ∧ F0 ≠ 0 ∧ F0.IsHomogeneous D ∧
      MvPolynomial.map kToLGamma F0 ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_offGraph_poly

def F_Z_raw_deg : ℕ := Classical.choose exists_offGraph_poly_raw
def F_Z_raw : MvPolynomial (Fin 4) K := Classical.choose (Classical.choose_spec exists_offGraph_poly_raw)

private theorem F_Z_raw_spec :
    0 < F_Z_raw_deg ∧ F_Z_raw ≠ 0 ∧ F_Z_raw.IsHomogeneous F_Z_raw_deg ∧
    MvPolynomial.map kToLGamma F_Z_raw ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) :=
  Classical.choose_spec (Classical.choose_spec exists_offGraph_poly_raw)

/-- Symmetrized `σ`-even off-graph divisor `F_Z = F_raw * σ(F_raw)` of positive degree `2 * F_Z_raw_deg`. -/
def F_Z : MvPolynomial (Fin 4) K := F_Z_raw * CyclicGradRing.sigmaPoly K F_Z_raw
def F_Z_deg : ℕ := F_Z_raw_deg + F_Z_raw_deg

theorem F_Z_deg_pos : 0 < F_Z_deg := by
  have h := F_Z_raw_spec.1; unfold F_Z_deg; omega

theorem F_Z_ne_zero : F_Z ≠ 0 :=
  mul_ne_zero F_Z_raw_spec.2.1
    (fun h0 => F_Z_raw_spec.2.1 ((CyclicGradRing.sigmaPoly K).injective (h0.trans (map_zero _).symm)))

theorem F_Z_isHomogeneous : F_Z.IsHomogeneous F_Z_deg := by
  have hsig : (CyclicGradRing.sigmaPoly K F_Z_raw).IsHomogeneous F_Z_raw_deg := by
    rw [F_Z_raw.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro m hm
    rw [sigmaPoly_monomial]
    apply MvPolynomial.isHomogeneous_monomial
    rw [exp_degree_eq]
    exact isHomogeneous_coeff_deg F_Z_raw_spec.2.2.1 (MvPolynomial.mem_support_iff.mp hm)
  exact F_Z_raw_spec.2.2.1.mul hsig

theorem F_Z_sigma_even : CyclicGradRing.sigmaPoly K F_Z = F_Z := by
  rw [F_Z, map_mul, mul_comm]
  congr 1
  exact (CyclicGradRing.sigmaPoly K).left_inv F_Z_raw

theorem F_Z_mem_ideal_L :
    MvPolynomial.map kToLGamma F_Z ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) := by
  rw [F_Z, map_mul]
  exact Ideal.mul_mem_right _ _ F_Z_raw_spec.2.2.2

def A_0 : T_K.Opens :=
  Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (FptSymbols.genericH * F_Z))

theorem genericH_mul_F_Z_mem_TKGrad :
    CyclicGradRing.ofBase (H := FptSymbols.genericH) (FptSymbols.genericH * F_Z) ∈ TKGrad (6 + F_Z_deg) := by
  refine ⟨genericH_isHomogeneous.mul F_Z_isHomogeneous, ?_, ?_⟩
  · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]
  · simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]

theorem isAffineOpen_A_0 : IsAffineOpen A_0 :=
  Proj.isAffineOpen_basicOpen TKGrad _ genericH_mul_F_Z_mem_TKGrad (by omega)

theorem A_0_le_basicOpen_H :
    A_0 ≤ Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) FptSymbols.genericH) := by
  rw [A_0, map_mul, Proj.basicOpen_mul]
  exact inf_le_left

theorem omegaTK_preimage_A_0 : omegaTK ⁻¹ᵁ A_0 = A_0 := by
  rw [omegaTK, A_0, Proj.map_preimage_basicOpen]
  congr 1
  apply CyclicGradRing.ext
  · rfl
  · exact smul_zero zeta3K
  · exact smul_zero (zeta3K ^ 2)

theorem sigmaTK_preimage_A_0 : sigmaTK ⁻¹ᵁ A_0 = A_0 := by
  rw [sigmaTK, A_0, Proj.map_preimage_basicOpen]
  congr 1
  apply CyclicGradRing.ext
  · change CyclicGradRing.sigmaPoly K (FptSymbols.genericH * F_Z) = FptSymbols.genericH * F_Z
    rw [map_mul, genericH_sigma_even, F_Z_sigma_even]
  · exact map_zero (CyclicGradRing.sigmaPoly K)
  · exact map_zero (CyclicGradRing.sigmaPoly K)

theorem genericH_ne_zero : FptSymbols.genericH ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff (toExp (E44 0))) h0
  rw [MvPolynomial.coeff_zero] at hc
  have h1 : FptSymbols.genericH.coeff (toExp (E44 0)) =
      algebraMap FptSymbols.ParamPoly K (MvPolynomial.X (0 : Fin 44)) := by
    change (MvPolynomial.map (algebraMap FptSymbols.ParamPoly K) (FptMonomials.universalH ℂ)).coeff (toExp (E44 0)) = _
    rw [MvPolynomial.coeff_map, FptMonomials.universalH, mv_coeff_sum, Finset.sum_eq_single 0]
    · simp
    · intro idx _ hne
      have hne' : toExp (E44 idx) ≠ toExp (E44 0) := fun h => hne (FptMonomials.E44_injective (toExp_injective h))
      rw [MvPolynomial.coeff_monomial]; simp only [hne', ↓reduceIte]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [h1] at hc
  have hX0 : (MvPolynomial.X (0 : Fin 44) : FptSymbols.ParamPoly) = 0 :=
    IsFractionRing.injective FptSymbols.ParamPoly K (hc.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero (0 : Fin 44) hX0

theorem nonempty_A_0 : Nonempty A_0 := by
  let fBase := CyclicGradRing.ofBase (H := FptSymbols.genericH) (FptSymbols.genericH * F_Z)
  have hnt : Nontrivial (HomogeneousLocalization.Away TKGrad fBase) := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have hval := congrArg HomogeneousLocalization.val h10
    rw [HomogeneousLocalization.val_one, HomogeneousLocalization.val_zero] at hval
    have hmk : algebraMap (CyclicGradRing K FptSymbols.genericH) (Localization.Away fBase) 1 =
        algebraMap (CyclicGradRing K FptSymbols.genericH) (Localization.Away fBase) 0 := by
      simpa only [map_one, map_zero] using hval
    obtain ⟨⟨c, k, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers fBase) hmk
    simp only [mul_one, mul_zero] at hc
    have hp0 := congrArg CyclicGradRing.p0 hc
    rw [← map_pow] at hp0
    change (FptSymbols.genericH * F_Z) ^ k = 0 at hp0
    exact pow_ne_zero k (mul_ne_zero genericH_ne_zero F_Z_ne_zero) hp0
  let p : (Spec (CommRingCat.of (HomogeneousLocalization.Away TKGrad fBase))) :=
    (PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt).some
  let f := Proj.awayι TKGrad fBase genericH_mul_F_Z_mem_TKGrad (by omega)
  have hmem : f p ∈ A_0 := by
    rw [A_0, ← Proj.opensRange_awayι TKGrad fBase genericH_mul_F_Z_mem_TKGrad (by omega)]
    exact ⟨p, rfl⟩
  exact ⟨⟨f p, hmem⟩⟩

end SchemesOverK

end FptNormContactMap


