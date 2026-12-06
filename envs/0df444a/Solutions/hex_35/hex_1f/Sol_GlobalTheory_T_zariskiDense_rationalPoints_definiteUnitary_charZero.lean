-- Prove2me | solution 1 for GlobalTheory.T.zariskiDense_rationalPoints_definiteUnitary_charZero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:22:20.995682+00:00
-- url     : https://prove2.me/submissions/acbf64bf-98e6-46b8-8b0d-1b14a8fc38ea

import Mathlib
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZariskiDenseRationalPointsDefiniteUnitaryCharZer
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_bf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZariskiDenseRationalPointsDefiniteUnitaryCharZerStatement
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_CayleyRat_exists_mem_GQ0_eq_cayley_of_skew_hermitian
import Theorems.hex_34.hex_c0.Thm_GlobalTheory_T_exists_finBasis_coeffs_embeddings_eval
import Theorems.hex_45.hex_bf.Thm_GlobalTheory_T_exists_normOne_cmField_det_one_add_ne_zero_charZero
import Theorems.hex_33.hex_f7.Thm_GlobalTheory_UnitaryDense_cayMat_map
import Theorems.hex_a6.hex_66.Thm_GlobalTheory_UnitaryDense_cayMat_transpose
import Theorems.hex_44.hex_01.Thm_GlobalTheory_UnitaryDense_cay_invol
import Theorems.hex_d7.hex_cd.Thm_GlobalTheory_UnitaryDense_clear_denom
import Theorems.hex_4d.hex_eb.Thm_GlobalTheory_UnitaryDense_eq_zero_of_rat_points
import Theorems.hex_5f.hex_92.Thm_GlobalTheory_UnitaryDense_eval_skewPoly
import Theorems.hex_0d.hex_89.Thm_GlobalTheory_UnitaryDense_skewRat_map
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
namespace GlobalTheory.UnitaryDense
open Matrix
section
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (K : Type) [Field K] [CharZero K] (n : ℕ)
theorem family_surj (Wf : (L →+* K) → Matrix (Fin n) (Fin n) K)
    (hW : ∀ σ, Wf (σ.comp (IsCMField.complexConj L : L →+* L)) = -(Wf σ)ᵀ) :
    ∃ x : Fin (Module.finrank ℚ L) × Fin n × Fin n → K,
      ∀ σ, (skewPoly L K n σ).map (MvPolynomial.eval x) = Wf σ := by
  choose y hy using fun ab : Fin n × Fin n => GlobalTheory.T.exists_finBasis_coeffs_embeddings_eval L K (fun σ => Wf σ ab.1 ab.2 / 2)
  refine ⟨fun v => y (v.2.1, v.2.2) v.1, fun σ => ?_⟩
  ext a b
  rw [Matrix.map_apply, eval_skewPoly]
  have h1 := hy (a, b) σ
  have h2 := hy (b, a) (σ.comp (IsCMField.complexConj L : L →+* L))
  simp only [RingHom.comp_apply] at h2
  simp only
  rw [h1, h2, hW σ]
  simp only [Matrix.neg_apply, Matrix.transpose_apply]
  ring
end
end GlobalTheory.UnitaryDense
end
section
namespace ReciprocityTheory.Aut
open NumberField IsDedekindDomain TensorProduct
variable (L : Type*) [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
end ReciprocityTheory.Aut
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
namespace GlobalTheory.UnitaryDense
open Matrix
section
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (K : Type) [Field K] [CharZero K] (n : ℕ)
theorem skewRat_skew (x : Fin (Module.finrank ℚ L) × Fin n × Fin n → ℚ) :
    skewRat L n x + ((skewRat L n x).map (IsCMField.complexConj L : L →+* L))ᵀ = 0 := by
  ext a b
  simp [skewRat, Matrix.add_apply, Matrix.transpose_apply, map_sub, complexConj_invol]
end
end GlobalTheory.UnitaryDense
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
namespace GlobalTheory.UnitaryDense
open Matrix
section
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (K : Type) [Field K] [CharZero K] (n : ℕ)
theorem generic_vanish [Nonempty (L →+* K)] (P : MvPolynomial ((L →+* K) × Fin n × Fin n) K)
    (hP : ∀ γ₀ : GL (Fin n) L, γ₀ ∈ GQ0 L n →
      MvPolynomial.eval (fun p : (L →+* K) × Fin n × Fin n => p.1 ((γ₀ : Matrix (Fin n) (Fin n) L) p.2.1 p.2.2)) P = 0)
    (x : Fin (Module.finrank ℚ L) × Fin n × Fin n → K)
    (hx : ∀ σ, (1 + (skewPoly L K n σ).map (MvPolynomial.eval x)).det ≠ 0) :
    MvPolynomial.eval (fun p : (L →+* K) × Fin n × Fin n =>
      cayMat ((skewPoly L K n p.1).map (MvPolynomial.eval x)) p.2.1 p.2.2) P = 0 := by
  classical
  let d : (L →+* K) → MvPolynomial (Fin (Module.finrank ℚ L) × Fin n × Fin n) K :=
    fun σ => (1 + skewPoly L K n σ).det
  let g := ∏ σ, d σ
  let f : (L →+* K) × Fin n × Fin n → MvPolynomial (Fin (Module.finrank ℚ L) × Fin n × Fin n) K :=
    fun p => ((1 - skewPoly L K n p.1) * (1 + skewPoly L K n p.1).adjugate) p.2.1 p.2.2 *
      ∏ τ ∈ Finset.univ.erase p.1, d τ
  have hd : ∀ y σ, MvPolynomial.eval y (d σ) = (1 + (skewPoly L K n σ).map (MvPolynomial.eval y)).det := by
    intro y σ
    simp only [d]
    rw [RingHom.map_det, map_add, map_one, RingHom.mapMatrix_apply]
  have hg : ∀ y, MvPolynomial.eval y g = ∏ σ, MvPolynomial.eval y (d σ) := fun y => map_prod _ _ _
  have hev : ∀ y, (∀ σ, MvPolynomial.eval y (d σ) ≠ 0) → ∀ p : (L →+* K) × Fin n × Fin n,
      MvPolynomial.eval y (f p) / MvPolynomial.eval y g =
        cayMat ((skewPoly L K n p.1).map (MvPolynomial.eval y)) p.2.1 p.2.2 := by
    intro y hy p
    have hE : MvPolynomial.eval y (∏ τ ∈ Finset.univ.erase p.1, d τ) ≠ 0 := by
      rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun τ _ => hy τ
    have hsplit : MvPolynomial.eval y g = MvPolynomial.eval y (d p.1) *
        MvPolynomial.eval y (∏ τ ∈ Finset.univ.erase p.1, d τ) := by
      simp only [g]; rw [← map_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    have hN : MvPolynomial.eval y (((1 - skewPoly L K n p.1) * (1 + skewPoly L K n p.1).adjugate) p.2.1 p.2.2) =
        ((1 - (skewPoly L K n p.1).map (MvPolynomial.eval y)) *
          (1 + (skewPoly L K n p.1).map (MvPolynomial.eval y)).adjugate) p.2.1 p.2.2 := by
      have e : (MvPolynomial.eval y).mapMatrix ((1 - skewPoly L K n p.1) * (1 + skewPoly L K n p.1).adjugate) =
          (1 - (skewPoly L K n p.1).map (MvPolynomial.eval y)) *
            (1 + (skewPoly L K n p.1).map (MvPolynomial.eval y)).adjugate := by
        rw [map_mul, map_sub, map_one, RingHom.map_adjugate, map_add, map_one]; rfl
      exact congrFun (congrFun e _) _
    simp only [f]
    rw [map_mul, hN, hsplit, mul_div_mul_right _ _ hE, hd]
    unfold cayMat
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    field_simp
  obtain ⟨q, k, hq⟩ := clear_denom g f P
  have h0 : ∀ σ, skewPoly L K n σ = skewPoly L K n σ := fun _ => rfl
  have hq0 : q * g = 0 := by
    apply eq_zero_of_rat_points
    intro xr
    set y : Fin (Module.finrank ℚ L) × Fin n × Fin n → K := fun v => (xr v : K)
    rw [map_mul]
    by_cases hgy : MvPolynomial.eval y g = 0
    · rw [hgy, mul_zero]
    · have hy : ∀ σ, MvPolynomial.eval y (d σ) ≠ 0 := by
        rw [hg] at hgy; exact fun σ => (Finset.prod_ne_zero_iff.mp hgy) σ (Finset.mem_univ σ)
      rw [← hq y hgy]
      apply mul_eq_zero_of_left
      apply mul_eq_zero_of_left
      have hfun : (fun w => MvPolynomial.eval y (f w) / MvPolynomial.eval y g) =
          fun p : (L →+* K) × Fin n × Fin n => p.1 ((cayMat (skewRat L n xr)) p.2.1 p.2.2) := by
        funext p
        rw [hev y hy p, ← Matrix.map_apply (f := p.1), cayMat_map, skewRat_map]
      rw [hfun]
      set A := skewRat L n xr
      obtain σ₀ := Classical.arbitrary (L →+* K)
      have hA : (1 - -A).det ≠ 0 := by
        rw [sub_neg_eq_add]
        intro h
        apply hy σ₀
        rw [hd, ← skewRat_map, ← Matrix.map_one σ₀ (map_zero σ₀) (map_one σ₀),
          ← Matrix.map_add σ₀ (map_add σ₀), ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
      have hskew : -A + ((-A).map (IsCMField.complexConj L : L →+* L))ᵀ = 0 := by
        have := skewRat_skew L n xr
        rw [Matrix.map_neg _ (map_neg _), transpose_neg, ← neg_add, this, neg_zero]
      obtain ⟨γ₀, hγ, hγe⟩ := GlobalTheory.CayleyRat.exists_mem_GQ0_eq_cayley_of_skew_hermitian L n (-A) hskew hA
      have : cayMat A = (γ₀ : Matrix (Fin n) (Fin n) L) := by
        rw [hγe, cayMat, sub_neg_eq_add, ← sub_eq_add_neg]
      rw [this]
      exact hP γ₀ hγ
  have hgne : g ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (0 : Fin (Module.finrank ℚ L) × Fin n × Fin n → K)) h
    rw [hg, map_zero] at this
    refine Finset.prod_ne_zero_iff.mpr (fun σ _ => ?_) this
    rw [hd]
    have : (skewPoly L K n σ).map (MvPolynomial.eval 0) = 0 := by
      ext a b; rw [Matrix.map_apply, eval_skewPoly]; simp
    rw [this, add_zero, det_one]; exact one_ne_zero
  have hq' : q = 0 := (mul_eq_zero.mp hq0).resolve_right hgne
  have hxd : ∀ σ, MvPolynomial.eval x (d σ) ≠ 0 := fun σ => by rw [hd]; exact hx σ
  have hgx : MvPolynomial.eval x g ≠ 0 := by
    rw [hg]; exact Finset.prod_ne_zero_iff.mpr fun σ _ => hxd σ
  have := hq x hgx
  rw [hq', map_zero] at this
  have h2 := (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hgx)
  have hfun : (fun w => MvPolynomial.eval x (f w) / MvPolynomial.eval x g) =
      fun p : (L →+* K) × Fin n × Fin n => cayMat ((skewPoly L K n p.1).map (MvPolynomial.eval x)) p.2.1 p.2.2 :=
    funext (hev x hxd)
  rw [hfun] at h2
  exact h2
end
end GlobalTheory.UnitaryDense
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
namespace GlobalTheory.UnitaryDense
open Matrix
section
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (K : Type) [Field K] [CharZero K] (n : ℕ)
theorem vanish_good [Nonempty (L →+* K)] (P : MvPolynomial ((L →+* K) × Fin n × Fin n) K)
    (hP : ∀ γ₀ : GL (Fin n) L, γ₀ ∈ GQ0 L n →
      MvPolynomial.eval (fun p : (L →+* K) × Fin n × Fin n => p.1 ((γ₀ : Matrix (Fin n) (Fin n) L) p.2.1 p.2.2)) P = 0)
    (B : (L →+* K) → Matrix (Fin n) (Fin n) K)
    (hB : ∀ σ, B (σ.comp (IsCMField.complexConj L : L →+* L)) * (B σ)ᵀ = 1)
    (hB1 : ∀ σ, (1 + B σ).det ≠ 0) :
    MvPolynomial.eval (fun p : (L →+* K) × Fin n × Fin n => B p.1 p.2.1 p.2.2) P = 0 := by
  have hW : ∀ σ, cayMat (B (σ.comp (IsCMField.complexConj L : L →+* L))) = -(cayMat (B σ))ᵀ :=
    fun σ => cayMat_transpose (B σ) _ (hB σ) (hB1 σ) (hB1 _)
  obtain ⟨x, hx⟩ := family_surj L K n (fun σ => cayMat (B σ)) hW
  have h := generic_vanish L K n P hP x (fun σ => by rw [hx σ]; exact (cay_invol (B σ) (hB1 σ)).1)
  have hfun : (fun p : (L →+* K) × Fin n × Fin n =>
      cayMat ((skewPoly L K n p.1).map (MvPolynomial.eval x)) p.2.1 p.2.2) =
      fun p : (L →+* K) × Fin n × Fin n => B p.1 p.2.1 p.2.2 := by
    funext p
    rw [hx p.1]
    exact congrFun (congrFun (cay_invol (B p.1) (hB1 p.1)).2 _) _
  rw [hfun] at h
  exact h
end
end GlobalTheory.UnitaryDense
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
namespace GlobalTheory.UnitaryDense
open Matrix
theorem unitary_points_dense : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (K : Type) [Field K] [CharZero K]
    (P : MvPolynomial ((L →+* K) × Fin n × Fin n) K),
    (∀ γ₀ : GL (Fin n) L, γ₀ ∈ GQ0 L n →
      MvPolynomial.eval (fun p : (L →+* K) × Fin n × Fin n => p.1 ((γ₀ : Matrix (Fin n) (Fin n) L) p.2.1 p.2.2)) P = 0) →
    ∀ B : (L →+* K) → GL (Fin n) K,
      (∀ σ : L →+* K, ((B (σ.comp (IsCMField.complexConj L : L →+* L)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        Matrix.transpose (((B σ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) →
      MvPolynomial.eval (fun p : (L →+* K) × Fin n × Fin n => ((B p.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2) P = 0 := by
  intro L _ _ _ n K _ _ P hP B hB
  classical
  rcases isEmpty_or_nonempty (L →+* K) with hS | hS
  · have h1 := hP 1 (one_mem _)
    have hfun : (fun p : (L →+* K) × Fin n × Fin n => ((B p.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2) =
        fun p : (L →+* K) × Fin n × Fin n => p.1 (((1 : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) p.2.1 p.2.2) := by
      funext p; exact (hS.false p.1).elim
    rw [hfun]; exact h1
  · set c : L →+* L := (IsCMField.complexConj L : L →+* L) with hc
    let Bm : (L →+* K) → Matrix (Fin n) (Fin n) K := fun σ => ((B σ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have hBm : ∀ σ, Bm (σ.comp c) * (Bm σ)ᵀ = 1 := by
      intro σ
      simp only [Bm]
      rw [hB σ, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]
    obtain ⟨u, hu, hdet⟩ := GlobalTheory.T.exists_normOne_cmField_det_one_add_ne_zero_charZero L K n Bm
    have hσu : ∀ σ : L →+* K, σ (c u) * σ u = 1 := fun σ => by
      rw [← map_mul, mul_comm, hu, map_one]
    let B' : (L →+* K) → Matrix (Fin n) (Fin n) K := fun σ => σ u • Bm σ
    have hB' : ∀ σ, B' (σ.comp c) * (B' σ)ᵀ = 1 := by
      intro σ
      simp only [B', RingHom.comp_apply, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hBm σ, smul_smul]
      rw [mul_comm, hσu, one_smul]
    let P' := MvPolynomial.bind₁ (fun p : (L →+* K) × Fin n × Fin n =>
      MvPolynomial.C (p.1 (c u)) * MvPolynomial.X p) P
    have hP' : ∀ y, MvPolynomial.eval y P' = MvPolynomial.eval (fun p : (L →+* K) × Fin n × Fin n => p.1 (c u) * y p) P := by
      intro y
      simp only [P']
      change MvPolynomial.eval₂Hom (RingHom.id K) y _ = MvPolynomial.eval₂Hom (RingHom.id K) _ P
      rw [MvPolynomial.eval₂Hom_bind₁]
      simp
    have hcu : c u * u = 1 := by rw [mul_comm]; exact hu
    let s : GL (Fin n) L := ⟨Matrix.scalar (Fin n) (c u), Matrix.scalar (Fin n) u,
      by rw [← map_mul, hcu, map_one], by rw [← map_mul, hu, map_one]⟩
    have hs : s ∈ GQ0 L n := by
      show Matrix.scalar (Fin n) (c u) * conjT c (Matrix.scalar (Fin n) (c u)) = 1
      have : conjT c (Matrix.scalar (Fin n) (c u)) = Matrix.scalar (Fin n) u := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [conjT, hc, complexConj_invol]
        · simp [conjT, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
      rw [this, ← map_mul, hcu, map_one]
    have hQ : ∀ γ₀ : GL (Fin n) L, γ₀ ∈ GQ0 L n →
        MvPolynomial.eval (fun p : (L →+* K) × Fin n × Fin n => p.1 ((γ₀ : Matrix (Fin n) (Fin n) L) p.2.1 p.2.2)) P' = 0 := by
      intro γ₀ hγ
      rw [hP']
      have := hP (s * γ₀) (mul_mem hs hγ)
      have e : (fun p : (L →+* K) × Fin n × Fin n => p.1 (c u) * p.1 ((γ₀ : Matrix (Fin n) (Fin n) L) p.2.1 p.2.2)) =
          fun p : (L →+* K) × Fin n × Fin n => p.1 (((s * γ₀ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) p.2.1 p.2.2) := by
        funext p
        simp [s, Matrix.scalar_apply, Matrix.diagonal_mul, map_mul]
      rw [e]; exact this
    have h := vanish_good L K n P' hQ B' hB' hdet
    rw [hP'] at h
    have e : (fun p : (L →+* K) × Fin n × Fin n => p.1 (c u) * B' p.1 p.2.1 p.2.2) =
        fun p : (L →+* K) × Fin n × Fin n => ((B p.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2 := by
      funext p
      simp only [B', Bm, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hσu, one_mul]
    rw [e] at h; exact h
end GlobalTheory.UnitaryDense
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (K : Type) [Field K] [CharZero K]
    (P : MvPolynomial ((L →+* K) × Fin n × Fin n) K),
    (∀ γ₀ : GL (Fin n) L, γ₀ ∈ GQ0 L n →
      MvPolynomial.eval (fun p : (L →+* K) × Fin n × Fin n => p.1 ((γ₀ : Matrix (Fin n) (Fin n) L) p.2.1 p.2.2)) P = 0) →
    ∀ B : (L →+* K) → GL (Fin n) K,
      (∀ σ : L →+* K, ((B (σ.comp (IsCMField.complexConj L : L →+* L)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        Matrix.transpose (((B σ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) →
      MvPolynomial.eval (fun p : (L →+* K) × Fin n × Fin n => ((B p.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2) P = 0 := by
  first | exact @GlobalTheory.UnitaryDense.unitary_points_dense | exact GlobalTheory.UnitaryDense.unitary_points_dense | (intros; apply GlobalTheory.UnitaryDense.unitary_points_dense <;> assumption)
