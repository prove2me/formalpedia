-- Prove2me | Definitions.hex_31.hex_de.Def_HodgeComputerFPT_DerivedBridge_Base
-- name    : HodgeComputerFPT_DerivedBridge_Base
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:01:47.458444+00:00
-- url     : https://prove2.me/theorems/31deeced-7ffc-5f51-a60f-2f3957b1e83f
-- title:
--   # Part 1: Smoothness, `σ`-Invariance, and Jacobian Frame Spanning for `genericH` -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_DerivedBridge_Base` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptDerivedBridge.lean

import Definitions.hex_40.hex_3d.Def_HodgeComputerFPT_JacobianFrame
import Definitions.hex_f9.hex_33.Def_HodgeComputerFPT_CyclicHomotopyAPI
import Definitions.hex_30.hex_47.Def_HodgeComputerFPT_NormContactMapAPI
import Definitions.hex_9c.hex_3f.Def_HodgeComputerFPT_CechOmegaLiftAPI
import Definitions.hex_ac.hex_aa.Def_HodgeComputerFPT_PurityBadLocusAPI

set_option autoImplicit false

noncomputable section

namespace FptDerivedBridge

open AlgebraicGeometry CategoryTheory Limits
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap HodgeComputer.CechDeRham FptPurityBadLocus

/-! ## Part 1: Smoothness, `σ`-Invariance, and Jacobian Frame Spanning for `genericH` -/

section SmoothAndJacobianSpan

/-- Smoothness of `FptSymbols.genericH` in the sense of `FptCyclicHomotopy.SmoothSextic`. -/
theorem genericH_smoothSextic :
    FptCyclicHomotopy.SmoothSextic K FptSymbols.genericH where
  isHomog := genericH_isHomogeneous
  jac_irrel := by
    let D : ℕ := Finset.univ.sup fun k : Fin 4 =>
      Classical.choose (FptCechOmegaLift.genericH_smooth k)
    refine ⟨D, fun k => ?_⟩
    have hk := Classical.choose_spec (FptCechOmegaLift.genericH_smooth k)
    have hle : Classical.choose (FptCechOmegaLift.genericH_smooth k) ≤ D :=
      Finset.le_sup (f := fun j : Fin 4 => Classical.choose (FptCechOmegaLift.genericH_smooth j))
        (Finset.mem_univ k)
    have hpow : (MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ D =
        (MvPolynomial.X k) ^ (D - Classical.choose (FptCechOmegaLift.genericH_smooth k)) *
          (MvPolynomial.X k) ^ Classical.choose (FptCechOmegaLift.genericH_smooth k) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    exact Ideal.mul_mem_left _ _ hk

/-- `FptCyclicHomotopy.sigmaP3Poly K` agrees pointwise with `CyclicGradRing.sigmaPoly K`. -/
theorem sigmaP3Poly_eq_cyclicSigmaPoly (p : MvPolynomial (Fin 4) K) :
    FptCyclicHomotopy.sigmaP3Poly K p = CyclicGradRing.sigmaPoly K p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change MvPolynomial.aeval _ (MvPolynomial.C c) = MvPolynomial.aeval _ (MvPolynomial.C c)
    simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha]
    congr 1

/-- `genericH` is invariant under `FptCyclicHomotopy.sigmaP3Poly K`. -/
theorem genericH_sigmaP3 :
    FptCyclicHomotopy.sigmaP3Poly K FptSymbols.genericH = FptSymbols.genericH :=
  (sigmaP3Poly_eq_cyclicSigmaPoly FptSymbols.genericH).trans genericH_sigma_even

private lemma sigmaP3Poly_monomial (e : Fin 4 →₀ ℕ) (c : K) :
    FptCyclicHomotopy.sigmaP3Poly K (MvPolynomial.monomial e c) =
      MvPolynomial.monomial e ((-1 : K) ^ (e 2 + e 3) * c) := by
  change MvPolynomial.aeval _ (MvPolynomial.monomial e c) = _
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
  simp only [show (0 : Fin 4).val < 2 by decide, show (1 : Fin 4).val < 2 by decide,
    show ¬ ((2 : Fin 4).val < 2) by decide, show ¬ ((3 : Fin 4).val < 2) by decide, ↓reduceIte]
  rw [neg_pow, neg_pow, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
  simp only [map_mul, map_pow, map_neg, map_one, pow_add]
  ring

private lemma sigmaP3Poly_coeff_eq (P : MvPolynomial (Fin 4) K) (m : Fin 4 →₀ ℕ) :
    (FptCyclicHomotopy.sigmaP3Poly K P).coeff m =
      (-1 : K) ^ (m 2 + m 3) * P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [sigmaP3Poly_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = m
    · subst h
      simp only [↓reduceIte]
    · simp [h]
  | add a b ha hb =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ha, hb, mul_add]

/-- Every homogeneous `σ`-odd polynomial in `K[x₀, x₁, x₂, x₃]` lies in `FptJacobianFrame.HG · n 1`. -/
theorem hg_of_isHomog_sigmaP3_odd {n : ℕ} {P : MvPolynomial (Fin 4) K}
    (hP : P.IsHomogeneous n) (hσ : FptCyclicHomotopy.sigmaP3Poly K P = -P) :
    FptJacobianFrame.HG P n 1 := by
  intro m hm
  have hdeg : ∑ i : Fin 4, m i = n := by
    have hd := hP hm
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hd
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hd
  have hcoeff := congrArg (fun Q : MvPolynomial (Fin 4) K => Q.coeff m) hσ
  rw [sigmaP3Poly_coeff_eq, MvPolynomial.coeff_neg] at hcoeff
  have hsign : (-1 : K) ^ (m 2 + m 3) = -1 := by
    have hmul : ((-1 : K) ^ (m 2 + m 3) + 1) * P.coeff m = 0 := by
      linear_combination hcoeff
    have h0 := (mul_eq_zero.mp hmul).resolve_right hm
    linear_combination h0
  have hodd : (m 2 + m 3) % 2 = 1 := by
    by_contra hne
    have heven : (m 2 + m 3) % 2 = 0 := by omega
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero heven
    rw [hk, pow_mul, neg_one_sq, one_pow] at hsign
    have h20 : (2 : K) = 0 := by linear_combination hsign
    exact (by norm_num : (2 : K) ≠ 0) h20
  have hpar : ((m 2 + m 3 : ℕ) : ZMod 2) = 1 := by
    rw [← Nat.div_add_mod (m 2 + m 3) 2, hodd, Nat.cast_add, Nat.cast_mul]
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [h2z, zero_mul, zero_add, Nat.cast_one]
  change Finsupp.weight FptJacobianFrame.bidegreeWeight m = (n, (1 : ZMod 2))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
  ext
  · change m 0 • 1 + m 1 • 1 + m 2 • 1 + m 3 • 1 = n
    rw [Fin.sum_univ_four] at hdeg
    simpa only [smul_eq_mul, mul_one] using hdeg
  · change m 0 • (0 : ZMod 2) + m 1 • (0 : ZMod 2) + m 2 • (1 : ZMod 2) + m 3 • (1 : ZMod 2) = 1
    simp only [smul_zero, zero_add, nsmul_eq_mul, mul_one, ← Nat.cast_add]
    exact hpar

private lemma map_column_mem_span_or_jac {n : ℕ} (j : FptJacobianFrame.Index n 1)
    {S : Submodule K (MvPolynomial (Fin 4) K)}
    (hstd : FptJacobianFrame.Standard j →
      MvPolynomial.monomial (FptJacobianFrame.exp j) (1 : K) ∈ S) :
    MvPolynomial.map (algebraMap ParamPoly GenericField) (FptJacobianFrame.column j) ∈
      S ⊔ (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i FptSymbols.genericH)).restrictScalars K := by
  classical
  unfold FptJacobianFrame.column
  split_ifs with hj
  · rw [MvPolynomial.map_monomial, map_one]
    exact Submodule.mem_sup_left (hstd hj)
  · apply Submodule.mem_sup_right
    rw [map_mul, ← MvPolynomial.pderiv_map]
    change _ * MvPolynomial.pderiv (FptJacobianFrame.pivot hj) FptSymbols.genericH ∈
      Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i FptSymbols.genericH)
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨FptJacobianFrame.pivot hj, rfl⟩)

/-- Every homogeneous degree-6 `σ`-odd polynomial lies in `span B6 ⊔ J(genericH)`. -/
theorem genericH_span_B6 :
    ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous 6 →
      FptCyclicHomotopy.sigmaP3Poly K P = -P →
      P ∈ Submodule.span K (Set.range fun i : Fin 32 => FptMonomials.mon K (B6 i)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i FptSymbols.genericH)).restrictScalars K := by
  intro P hP hσ
  obtain ⟨c, hc⟩ := FptJacobianFrame.exists_column_expansion
    (algebraMap ParamPoly GenericField) FptJacobianFrame.generic_frame_units.1 P
    (hg_of_isHomog_sigmaP3_odd hP hσ)
  rw [← hc]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) ?_
  refine map_column_mem_span_or_jac j fun hj => ?_
  obtain ⟨i, hi⟩ := FptJacobianFrame.upperIndex.surjective ⟨j, hj⟩
  have hexp : FptJacobianFrame.exp j = toExp (B6 i) := by
    have hval : j = (FptJacobianFrame.upperIndex i).val := congrArg Subtype.val hi.symm
    rw [hval, FptJacobianFrame.exp_upperIndex]
  rw [hexp]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Every homogeneous degree-12 `σ`-odd polynomial lies in `span B12 ⊔ J(genericH)`. -/
theorem genericH_span_B12 :
    ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous 12 →
      FptCyclicHomotopy.sigmaP3Poly K P = -P →
      P ∈ Submodule.span K (Set.range fun j : Fin 16 => FptMonomials.mon K (B12 j)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i FptSymbols.genericH)).restrictScalars K := by
  intro P hP hσ
  obtain ⟨c, hc⟩ := FptJacobianFrame.exists_column_expansion
    (algebraMap ParamPoly GenericField) FptJacobianFrame.generic_frame_units.2.1 P
    (hg_of_isHomog_sigmaP3_odd hP hσ)
  rw [← hc]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) ?_
  refine map_column_mem_span_or_jac j fun hj => ?_
  obtain ⟨i, hi⟩ := FptJacobianFrame.lowerIndex.surjective ⟨j, hj⟩
  have hexp : FptJacobianFrame.exp j = toExp (B12 i) := by
    have hval : j = (FptJacobianFrame.lowerIndex i).val := congrArg Subtype.val hi.symm
    rw [hval, FptJacobianFrame.exp_lowerIndex]
  rw [hexp]
  exact Submodule.subset_span ⟨i, rfl⟩

end SmoothAndJacobianSpan

/-! ## Part 2: Canonical Isomorphism `T_K ≅ CyclicThreefold K genericH` -/

abbrev T_cyc : Scheme.{0} :=
  FptCyclicHomotopy.CyclicThreefold K FptSymbols.genericH genericH_isHomogeneous

abbrev sT_cyc : T_cyc ⟶ Spec (CommRingCat.of K) :=
  FptCyclicHomotopy.sT K FptSymbols.genericH genericH_isHomogeneous

abbrev cycGrad : ℕ → AddSubgroup (FptCyclicHomotopy.CubicExt (A := MvPolynomial (Fin 4) K) FptSymbols.genericH) :=
  FptCyclicHomotopy.cyclicGrading K FptSymbols.genericH

local instance instGradedRingCycGrad : GradedRing cycGrad :=
  FptCyclicHomotopy.cyclicGradedRing K FptSymbols.genericH genericH_isHomogeneous

section SchemeBridge

/-- Tautological graded ring homomorphism `TKGrad →+*ᵍ cyclicGrading K genericH`. -/
def tkToCyclicGrad : TKGrad →+*ᵍ cycGrad where
  toFun x := ⟨x.p0, x.p1, x.p2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mem hx := hx

/-- Inverse graded ring homomorphism `cyclicGrading K genericH →+*ᵍ TKGrad`. -/
def cyclicToTKGrad : cycGrad →+*ᵍ TKGrad where
  toFun x := ⟨x.p0, x.p1, x.p2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mem hx := hx

private lemma tkToCyclicGrad_comp_cyclicToTKGrad :
    tkToCyclicGrad.comp cyclicToTKGrad = GradedRingHom.id cycGrad :=
  GradedRingHom.ext fun _ => rfl

private lemma cyclicToTKGrad_comp_tkToCyclicGrad :
    cyclicToTKGrad.comp tkToCyclicGrad = GradedRingHom.id TKGrad :=
  GradedRingHom.ext fun _ => rfl

private lemma irrelevant_le_map_of_bij {A B : Type} [CommRing A] [CommRing B]
    {σA σB : Type} [SetLike σA A] [SetLike σB B] [AddSubgroupClass σA A] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒜) (hφψ : ∀ y, φ (ψ y) = y) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ := by
  classical
  intro y hy
  have hψ : ψ y ∈ HomogeneousIdeal.irrelevant 𝒜 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hy ⊢
    have hcomp0 : GradedRing.proj 𝒜 0 (ψ y) = ψ (GradedRing.proj ℬ 0 y) := by
      have hsum : ψ y = ∑ d ∈ (DirectSum.decompose ℬ y).support, ψ (DirectSum.decompose ℬ y d).1 := by
        conv_lhs => rw [← DirectSum.sum_support_decompose ℬ y]
        rw [map_sum]
      rw [hsum, map_sum]
      by_cases h0s : 0 ∈ (DirectSum.decompose ℬ y).support
      · rw [Finset.sum_eq_single 0]
        · exact DirectSum.decompose_of_mem_same 𝒜 (ψ.map_mem (DirectSum.decompose ℬ y 0).2)
        · intro i _ hi0
          exact DirectSum.decompose_of_mem_ne 𝒜 (ψ.map_mem (DirectSum.decompose ℬ y i).2) hi0
        · intro hnot; exact (hnot h0s).elim
      · have h0z : GradedRing.proj ℬ 0 y = 0 := by
          change (DirectSum.decompose ℬ y 0).1 = 0
          rw [DFinsupp.notMem_support_iff.mp h0s]; rfl
        rw [h0z, map_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        exact DirectSum.decompose_of_mem_ne 𝒜 (ψ.map_mem (DirectSum.decompose ℬ y i).2)
          (fun h => h0s (h ▸ hi))
    rw [hcomp0, hy, map_zero]
  rw [← hφψ y]
  exact Ideal.mem_map_of_mem φ.toRingHom hψ

private lemma irrel_tkToCyclic :
    HomogeneousIdeal.irrelevant cycGrad ≤ (HomogeneousIdeal.irrelevant TKGrad).map tkToCyclicGrad :=
  irrelevant_le_map_of_bij tkToCyclicGrad cyclicToTKGrad (fun _ => rfl)

private lemma irrel_cyclicToTK :
    HomogeneousIdeal.irrelevant TKGrad ≤ (HomogeneousIdeal.irrelevant cycGrad).map cyclicToTKGrad :=
  irrelevant_le_map_of_bij cyclicToTKGrad tkToCyclicGrad (fun _ => rfl)

private lemma proj_map_congr_het {A B : Type} [CommRing A] [CommRing B]
    {σA σB : Type} [SetLike σA A] [SetLike σB B] [AddSubgroupClass σA A] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    {f g : 𝒜 →+*ᵍ ℬ} (h : f = g)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map g) :
    Proj.map f hf = Proj.map g hg := by
  subst h; rfl

/-- Canonical scheme isomorphism `T_K ⟶ CyclicThreefold K genericH genericH_isHomogeneous`. -/
def tkToCyclic : T_K ⟶ T_cyc :=
  Proj.map cyclicToTKGrad irrel_cyclicToTK

/-- Inverse scheme isomorphism `CyclicThreefold K genericH genericH_isHomogeneous ⟶ T_K`. -/
def cyclicToTK : T_cyc ⟶ T_K :=
  Proj.map tkToCyclicGrad irrel_tkToCyclic

theorem tkToCyclic_comp_cyclicToTK : tkToCyclic ≫ cyclicToTK = 𝟙 T_K := by
  rw [tkToCyclic, cyclicToTK, ← Proj.map_comp]
  exact (proj_map_congr_het cyclicToTKGrad_comp_tkToCyclicGrad _ _).trans Proj.map_id

theorem cyclicToTK_comp_tkToCyclic : cyclicToTK ≫ tkToCyclic = 𝟙 T_cyc := by
  rw [cyclicToTK, tkToCyclic, ← Proj.map_comp]
  exact (proj_map_congr_het tkToCyclicGrad_comp_cyclicToTKGrad _ _).trans Proj.map_id

/-- `tkToCyclic` commutes with the structure morphisms to `Spec K`. -/
theorem tkToCyclic_comp_sT : tkToCyclic ≫ sT_cyc = sTK := by
  apply tkOpen4Cover.hom_ext
  intro (i : Fin 4)
  change Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ (tkToCyclic ≫ sT_cyc) =
    Proj.awayι TKGrad _ (ofBase_X_mem_TKGrad i) Nat.zero_lt_one ≫ sTK
  have hmap := Proj.awayι_comp_map cyclicToTKGrad irrel_cyclicToTK Nat.zero_lt_one
    (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (MvPolynomial.X i))
    (FptCyclicHomotopy.ofBase_mem_cyclicGrading K FptSymbols.genericH
      (FptCyclicHomotopy.mem_P3Grad_X K i))
  rw [← Category.assoc, tkToCyclic]
  change (Proj.awayι TKGrad (cyclicToTKGrad (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (MvPolynomial.X i)))
      (cyclicToTKGrad.map_mem (FptCyclicHomotopy.ofBase_mem_cyclicGrading K FptSymbols.genericH
        (FptCyclicHomotopy.mem_P3Grad_X K i))) Nat.zero_lt_one ≫
      Proj.map cyclicToTKGrad irrel_cyclicToTK) ≫ sT_cyc = _
  rw [hmap, Category.assoc, sT_cyc, FptCyclicHomotopy.sT, FptCyclicHomotopy.sProj, sTK,
    Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

/-- `cyclicToTK` commutes with the structure morphisms to `Spec K`. -/
theorem cyclicToTK_comp_sTK : cyclicToTK ≫ sTK = sT_cyc := by
  rw [← tkToCyclic_comp_sT, ← Category.assoc, cyclicToTK_comp_tkToCyclic, Category.id_comp]

/-- The structure morphisms on `ℙ³_K` in `FptNormContactMap` and `FptCyclicHomotopy` coincide. -/
theorem sP3_eq_cyclic_sP3 : FptNormContactMap.sP3 = FptCyclicHomotopy.sP3 K := rfl

theorem omegaTK_comp_tkToCyclic :
    FptNormContactMap.omegaTK ≫ tkToCyclic =
      tkToCyclic ≫ FptCyclicHomotopy.omegaTK K FptSymbols.genericH genericH_isHomogeneous
        zeta3K zeta3K_sq_add_add_one := by
  have hcomp : cyclicToTKGrad.comp (FptCyclicHomotopy.omegaGraded K FptSymbols.genericH
      zeta3K zeta3K_sq_add_add_one) = omegaGraded.comp cyclicToTKGrad := by
    apply GradedRingHom.ext; intro x
    rfl
  rw [FptNormContactMap.omegaTK, tkToCyclic, FptCyclicHomotopy.omegaTK,
    ← Proj.map_comp, ← Proj.map_comp]
  exact proj_map_congr_het hcomp.symm _ _

/-- `cyclicToTK` intertwines the deck automorphism `ω_T`. -/
theorem cyclicToTK_comp_omegaTK :
    FptCyclicHomotopy.omegaTK K FptSymbols.genericH genericH_isHomogeneous
        zeta3K zeta3K_sq_add_add_one ≫ cyclicToTK =
      cyclicToTK ≫ FptNormContactMap.omegaTK := by
  calc FptCyclicHomotopy.omegaTK K FptSymbols.genericH genericH_isHomogeneous
          zeta3K zeta3K_sq_add_add_one ≫ cyclicToTK
      = (cyclicToTK ≫ tkToCyclic) ≫
          (FptCyclicHomotopy.omegaTK K FptSymbols.genericH genericH_isHomogeneous
            zeta3K zeta3K_sq_add_add_one ≫ cyclicToTK) := by
        rw [cyclicToTK_comp_tkToCyclic, Category.id_comp]
    _ = cyclicToTK ≫ ((tkToCyclic ≫ FptCyclicHomotopy.omegaTK K FptSymbols.genericH
          genericH_isHomogeneous zeta3K zeta3K_sq_add_add_one) ≫ cyclicToTK) := by
        simp only [Category.assoc]
    _ = cyclicToTK ≫ ((FptNormContactMap.omegaTK ≫ tkToCyclic) ≫ cyclicToTK) := by
        rw [← omegaTK_comp_tkToCyclic]
    _ = cyclicToTK ≫ FptNormContactMap.omegaTK := by
        rw [Category.assoc, tkToCyclic_comp_cyclicToTK, Category.comp_id]

/-- `tkToCyclic` intertwines the involution `σ_T`. -/
theorem sigmaTK_comp_tkToCyclic :
    FptNormContactMap.sigmaTK ≫ tkToCyclic =
      tkToCyclic ≫ FptCyclicHomotopy.sigmaTK K FptSymbols.genericH genericH_isHomogeneous
        genericH_sigmaP3 := by
  have hcomp : cyclicToTKGrad.comp (FptCyclicHomotopy.sigmaGraded K FptSymbols.genericH
      genericH_sigmaP3) = sigmaGraded.comp cyclicToTKGrad := by
    apply GradedRingHom.ext; intro x
    apply CyclicGradRing.ext
    · exact sigmaP3Poly_eq_cyclicSigmaPoly x.p0
    · exact sigmaP3Poly_eq_cyclicSigmaPoly x.p1
    · exact sigmaP3Poly_eq_cyclicSigmaPoly x.p2
  rw [FptNormContactMap.sigmaTK, tkToCyclic, FptCyclicHomotopy.sigmaTK,
    ← Proj.map_comp, ← Proj.map_comp]
  exact proj_map_congr_het hcomp.symm _ _

/-- `cyclicToTK` intertwines the involution `σ_T`. -/
theorem cyclicToTK_comp_sigmaTK :
    FptCyclicHomotopy.sigmaTK K FptSymbols.genericH genericH_isHomogeneous
        genericH_sigmaP3 ≫ cyclicToTK =
      cyclicToTK ≫ FptNormContactMap.sigmaTK := by
  calc FptCyclicHomotopy.sigmaTK K FptSymbols.genericH genericH_isHomogeneous
          genericH_sigmaP3 ≫ cyclicToTK
      = (cyclicToTK ≫ tkToCyclic) ≫
          (FptCyclicHomotopy.sigmaTK K FptSymbols.genericH genericH_isHomogeneous
            genericH_sigmaP3 ≫ cyclicToTK) := by
        rw [cyclicToTK_comp_tkToCyclic, Category.id_comp]
    _ = cyclicToTK ≫ ((tkToCyclic ≫ FptCyclicHomotopy.sigmaTK K FptSymbols.genericH
          genericH_isHomogeneous genericH_sigmaP3) ≫ cyclicToTK) := by
        simp only [Category.assoc]
    _ = cyclicToTK ≫ ((FptNormContactMap.sigmaTK ≫ tkToCyclic) ≫ cyclicToTK) := by
        rw [← sigmaTK_comp_tkToCyclic]
    _ = cyclicToTK ≫ FptNormContactMap.sigmaTK := by
        rw [Category.assoc, tkToCyclic_comp_cyclicToTK, Category.comp_id]

/-- The off-graph basic open `A₀ = D_+(H · F_Z)` inside `CyclicThreefold K genericH`. -/
def A0_cyclic : T_cyc.Opens :=
  Proj.basicOpen cycGrad
    (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (FptSymbols.genericH * F_Z))

lemma genericH_mul_F_Z_mem_cycGrad :
    FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH (FptSymbols.genericH * F_Z) ∈
      cycGrad (6 + F_Z_deg) :=
  (FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH).map_mem
    (genericH_isHomogeneous.mul F_Z_isHomogeneous)

lemma isAffineOpen_A0_cyclic : IsAffineOpen A0_cyclic :=
  Proj.isAffineOpen_basicOpen cycGrad _ genericH_mul_F_Z_mem_cycGrad (by omega)

instance : IsAffine A0_cyclic.toScheme := isAffineOpen_A0_cyclic

/-- Single-chart finite affine cover of `A0_cyclic`. -/
theorem hA0_cyclic_cov : Nonempty (FinAffineCover A0_cyclic.toScheme) :=
  ⟨FinAffineCover.ofAffine A0_cyclic.toScheme⟩

/-- Inclusion `A₀ ⊆ π_T⁻¹(U_H)` inside `CyclicThreefold K genericH`. -/
theorem A0_cyclic_le_openTH :
    A0_cyclic ≤ FptCyclicHomotopy.openTH genericH_isHomogeneous := by
  rw [A0_cyclic, FptCyclicHomotopy.openTH_eq_basicOpen genericH_isHomogeneous,
    map_mul, Proj.basicOpen_mul]
  exact inf_le_left

/-- Open immersion `A0_cyclic ↪ openTH genericH_isHomogeneous`. -/
def jA0_cyclic_to_openTH :
    A0_cyclic.toScheme ⟶ (FptCyclicHomotopy.openTH genericH_isHomogeneous).toScheme :=
  T_cyc.homOfLE A0_cyclic_le_openTH

theorem jA0_cyclic_to_openTH_comp_ι :
    jA0_cyclic_to_openTH ≫ (FptCyclicHomotopy.openTH genericH_isHomogeneous).ι =
      A0_cyclic.ι :=
  T_cyc.homOfLE_ι A0_cyclic_le_openTH

theorem jA0_cyclic_to_openTH_comp_sTH :
    jA0_cyclic_to_openTH ≫ FptCyclicHomotopy.sTH genericH_isHomogeneous =
      A0_cyclic.ι ≫ sT_cyc := by
  rw [FptCyclicHomotopy.sTH, ← Category.assoc, jA0_cyclic_to_openTH_comp_ι]

end SchemeBridge

end FptDerivedBridge


