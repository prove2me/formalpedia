-- Prove2me | Definitions.hex_31.hex_1b.Def_HodgeComputerFPT_GlobalOneForm_GL4Certs
-- name    : HodgeComputerFPT_GlobalOneForm_GL4Certs
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:22:48.692744+00:00
-- url     : https://prove2.me/theorems/311b4176-c632-5ff5-86a9-a1cacb44e567
-- title:
--   HodgeComputer definitions: GlobalOneForm GL4Certs
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_GL4Certs` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_81.hex_15.Def_HodgeComputerFPT_GlobalOneForm_Part4A
import Definitions.hex_df.hex_3d.Def_HodgeComputerFPT_GlobalOneForm_AlgDefs
import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section GL4CertsDefs

open FptNormContactSeed FptNormContactMap

lemma pderiv_linChangeHom {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv j (linChangeHom M P) =
      ∑ l : Fin n, MvPolynomial.C (M l j) * linChangeHom M (MvPolynomial.pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add u v hu hv =>
    simp only [map_add, hu, hv, mul_add, Finset.sum_add_distrib]
  | mul_X u i hu =>
    have hX : MvPolynomial.pderiv j (∑ k : Fin n, MvPolynomial.C (M i k) * MvPolynomial.X k) =
        MvPolynomial.C (M i j) := by
      rw [map_sum, Finset.sum_eq_single j]
      · rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self]; simp
      · intro k _ hkj
        rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne hkj]; simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hu, linChangeHom_X, hX]
    have h2 : ∑ l : Fin n, MvPolynomial.C (M l j) * linChangeHom M (MvPolynomial.pderiv l (u * MvPolynomial.X i)) =
        linChangeHom M u * MvPolynomial.C (M i j) +
        (∑ l : Fin n, MvPolynomial.C (M l j) * linChangeHom M (MvPolynomial.pderiv l u)) *
          (∑ k : Fin n, MvPolynomial.C (M i k) * MvPolynomial.X k) := by
      simp_rw [Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single i]
        · rw [MvPolynomial.pderiv_X_self, map_one, mul_one, mul_comm]
        · intro l _ hli; rw [MvPolynomial.pderiv_X_of_ne hli.symm, map_zero, mul_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [linChangeHom_X]; ring
    rw [h2]
    ring

/-- Coefficientwise derivation on `MvPolynomial (Fin 4) R` induced by any `K`-derivation `D : Derivation K R R`. -/
noncomputable def derMvPoly {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) : Derivation K (MvPolynomial (Fin 4) R) (MvPolynomial (Fin 4) R) where
  toFun P := ∑ e ∈ P.support, MvPolynomial.monomial e (D (P.coeff e))
  map_add' P Q := by
    classical
    have hcoeff : ∀ (S : MvPolynomial (Fin 4) R) (e : Fin 4 →₀ ℕ),
        (∑ d ∈ S.support, MvPolynomial.monomial d (D (S.coeff d))).coeff e = D (S.coeff e) := fun S e => by
      rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ S.support
      · rw [Finset.sum_eq_single e (fun d _ hd => if_neg hd) (fun h => (h he).elim), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun d hd => if_neg (fun (h : d = e) => he (h ▸ hd))),
          MvPolynomial.notMem_support_iff.mp he, map_zero]
    ext e
    rw [MvPolynomial.coeff_add, hcoeff (P + Q), hcoeff P, hcoeff Q, MvPolynomial.coeff_add, map_add]
  map_smul' c P := by
    classical
    have hcoeff : ∀ (S : MvPolynomial (Fin 4) R) (e : Fin 4 →₀ ℕ),
        (∑ d ∈ S.support, MvPolynomial.monomial d (D (S.coeff d))).coeff e = D (S.coeff e) := fun S e => by
      rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ S.support
      · rw [Finset.sum_eq_single e (fun d _ hd => if_neg hd) (fun h => (h he).elim), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun d hd => if_neg (fun (h : d = e) => he (h ▸ hd))),
          MvPolynomial.notMem_support_iff.mp he, map_zero]
    ext e
    rw [MvPolynomial.coeff_smul, hcoeff (c • P), hcoeff P, MvPolynomial.coeff_smul, D.map_smul, RingHom.id_apply]
  map_one_eq_zero' := by
    ext e
    change (∑ d ∈ (1 : MvPolynomial (Fin 4) R).support,
      MvPolynomial.monomial d (D ((1 : MvPolynomial (Fin 4) R).coeff d))).coeff e =
      (0 : MvPolynomial (Fin 4) R).coeff e
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, MvPolynomial.coeff_one,
      MvPolynomial.coeff_zero]
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs <;> simp
  leibniz' P Q := by
    classical
    have hcoeff : ∀ (S : MvPolynomial (Fin 4) R) (e : Fin 4 →₀ ℕ),
        (∑ d ∈ S.support, MvPolynomial.monomial d (D (S.coeff d))).coeff e = D (S.coeff e) := fun S e => by
      rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ S.support
      · rw [Finset.sum_eq_single e (fun d _ hd => if_neg hd) (fun h => (h he).elim), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun d hd => if_neg (fun (h : d = e) => he (h ▸ hd))),
          MvPolynomial.notMem_support_iff.mp he, map_zero]
    ext e
    change (∑ d ∈ (P * Q).support, MvPolynomial.monomial d (D ((P * Q).coeff d))).coeff e =
      (P * (∑ d ∈ Q.support, MvPolynomial.monomial d (D (Q.coeff d))) +
        Q * (∑ d ∈ P.support, MvPolynomial.monomial d (D (P.coeff d)))).coeff e
    rw [mul_comm Q, hcoeff (P * Q) e, MvPolynomial.coeff_add, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_mul]
    simp only [hcoeff]
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]; ring

lemma derMvPoly_coeff {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (P : MvPolynomial (Fin 4) R) (e : Fin 4 →₀ ℕ) :
    (derMvPoly D P).coeff e = D (P.coeff e) := by
  classical
  change (∑ d ∈ P.support, MvPolynomial.monomial d (D (P.coeff d))).coeff e = D (P.coeff e)
  rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e (fun d _ hd => if_neg hd) (fun h => (h he).elim), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun d hd => if_neg (fun (h : d = e) => he (h ▸ hd))),
      MvPolynomial.notMem_support_iff.mp he, map_zero]

lemma derMvPoly_C {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (r : R) :
    derMvPoly D (MvPolynomial.C r) = MvPolynomial.C (D r) := by
  ext e
  rw [derMvPoly_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

lemma derMvPoly_X {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (i : Fin 4) :
    derMvPoly D (MvPolynomial.X i) = 0 := by
  ext e
  rw [derMvPoly_coeff, MvPolynomial.coeff_X]
  simp only [MvPolynomial.coeff_zero]
  split_ifs <;> simp

lemma derMvPoly_map_algebraMap {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (P : MvPolynomial (Fin 4) K) :
    derMvPoly D (MvPolynomial.map (algebraMap K R) P) = 0 := by
  ext e
  rw [derMvPoly_coeff, MvPolynomial.coeff_map, Derivation.map_algebraMap]
  simp

lemma derMvPoly_linChangeHom {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (M : Matrix (Fin 4) (Fin 4) K) (P : MvPolynomial (Fin 4) R) :
    derMvPoly D (linChangeHom (M.map (algebraMap K R)) P) =
      linChangeHom (M.map (algebraMap K R)) (derMvPoly D P) := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [linChangeHom_C, derMvPoly_C, linChangeHom_C]
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul_X u i hu =>
    have hX0 : derMvPoly D (linChangeHom (M.map (algebraMap K R)) (MvPolynomial.X i)) = 0 := by
      rw [linChangeHom_X, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Derivation.leibniz, derMvPoly_C, derMvPoly_X, Matrix.map_apply, Derivation.map_algebraMap]
      simp
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hu, hX0, derMvPoly_X,
      map_zero, mul_zero, zero_add]

lemma derMvPoly_isHomogeneous {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) {d : ℕ} {P : MvPolynomial (Fin 4) R} (hP : P.IsHomogeneous d) :
    (derMvPoly D P).IsHomogeneous d := by
  intro e he
  have hne : D (P.coeff e) ≠ 0 := by rwa [derMvPoly_coeff] at he
  have hpne : P.coeff e ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  exact hP hpne

lemma r1ToLGamma_tParamR1 : r1ToLGamma tParamR1 = tParamL :=
  r1ToLGamma_zVarsR1 ⟨43, by omega⟩

lemma kaehler_D_r1_eq_derR1 (r : R1) :
    KaehlerDifferential.D K R1 r = (derR1 r) • KaehlerDifferential.D K R1 tParamR1 := by
  have h := omega1R1Equiv.symm_apply_apply (KaehlerDifferential.D K R1 r)
  have hfwd : omega1R1Equiv (KaehlerDifferential.D K R1 r) = derR1 r := by
    change derR1.liftKaehlerDifferential (KaehlerDifferential.D K R1 r) = derR1 r
    rw [Derivation.liftKaehlerDifferential_comp_D]
  rw [hfwd] at h
  exact h.symm

lemma kaehler_D_aeval_r1ToLGamma {A : Type} [CommRing A] [Algebra K A] [Algebra LGamma A]
    [IsScalarTower K LGamma A] (z : Fin 4 → A) (P : MvPolynomial (Fin 4) R1) :
    let dt : KaehlerDifferential K A := KaehlerDifferential.D K A (algebraMap LGamma A tParamL)
    KaehlerDifferential.D K A (MvPolynomial.aeval z (MvPolynomial.map r1ToLGamma P)) =
      MvPolynomial.aeval z (MvPolynomial.map r1ToLGamma (derMvPoly derR1 P)) • dt +
      ∑ j : Fin 4, MvPolynomial.aeval z (MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv j P)) •
        KaehlerDifferential.D K A (z j) := by
  intro dt
  let φ : R1 →ₐ[K] A :=
    { __ := (algebraMap LGamma A).comp r1ToLGamma
      commutes' := fun c => by
        change algebraMap LGamma A (r1ToLGamma (algebraMap K R1 c)) = algebraMap K A c
        have hc : algebraMap K R1 c = algebraMap O0Ring R1 (algebraMap K O0Ring c) :=
          IsScalarTower.algebraMap_apply K O0Ring R1 c
        rw [hc, r1ToLGamma_algebraMap, ← IsScalarTower.algebraMap_apply K O0Ring LGamma,
          ← IsScalarTower.algebraMap_apply K LGamma A] }
  have hDφ : ∀ r : R1, KaehlerDifferential.D K A (φ r) = φ (derR1 r) • dt := fun r => by
    have h1 := congrArg (HodgeComputer.CechDeRham.kaehlerMap φ) (kaehler_D_r1_eq_derR1 r)
    rw [HodgeComputer.CechDeRham.kaehlerMap_D, HodgeComputer.CechDeRham.kaehlerMap_smul, HodgeComputer.CechDeRham.kaehlerMap_D] at h1
    have ht : φ tParamR1 = algebraMap LGamma A tParamL := by
      change algebraMap LGamma A (r1ToLGamma tParamR1) = algebraMap LGamma A tParamL
      rw [r1ToLGamma_tParamR1]
    rwa [ht] at h1
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, derMvPoly_C, MvPolynomial.pderiv_C,
      map_zero, zero_smul, Finset.sum_const_zero, add_zero]
    exact hDφ r
  | add u v hu hv =>
    simp only [map_add, hu, hv, add_smul, Finset.sum_add_distrib]
    abel
  | mul_X u i hu =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, Derivation.leibniz,
      derMvPoly_X, MvPolynomial.pderiv_X, smul_eq_mul, mul_zero, zero_add, map_add, map_mul]
    rw [hu]
    have hsum : ∑ j : Fin 4,
        (MvPolynomial.aeval z (MvPolynomial.map r1ToLGamma u) *
          MvPolynomial.aeval z (MvPolynomial.map r1ToLGamma ((Pi.single j (1 : MvPolynomial (Fin 4) R1) : Fin 4 → MvPolynomial (Fin 4) R1) i)) +
         z i * MvPolynomial.aeval z (MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv j u))) •
          KaehlerDifferential.D K A (z j) =
        MvPolynomial.aeval z (MvPolynomial.map r1ToLGamma u) • KaehlerDifferential.D K A (z i) +
        z i • ∑ j : Fin 4, MvPolynomial.aeval z (MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv j u)) •
          KaehlerDifferential.D K A (z j) := by
      simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, smul_add, mul_smul]
    abel

lemma exists_linChangeEquiv_preimage_X_pow {R : Type*} [Field R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (hM : IsUnit M.det) (k : Fin n) (d : ℕ) :
    ∃ p : MvPolynomial (Fin n) R,
      linChangeEquiv M hM p = (MvPolynomial.X k : MvPolynomial (Fin n) R) ^ d ∧
      p.IsHomogeneous d :=
  ⟨linChangeHom M⁻¹ (MvPolynomial.X k ^ d),
   by
     change linChangeHom M (linChangeHom M⁻¹ (MvPolynomial.X k ^ d)) = MvPolynomial.X k ^ d
     rw [← AlgHom.comp_apply, linChangeHom_comp, Matrix.nonsing_inv_mul M hM, linChangeHom_one, AlgHom.id_apply],
   isHomogeneous_linChangeHom M⁻¹ (by
     have h := (MvPolynomial.isHomogeneous_X R k).pow d
     rwa [one_mul] at h)⟩

/-- Bundled `GL₄`-transformed Artinian, curve-smoothness, and threefold-smoothness certificates. -/
structure GL4CertsBundle : Prop where
  exists_artMatL_linChange : ∀ (M : Matrix (Fin 4) (Fin 4) K), IsUnit M.det →
    let ML := M.map (algebraMap K LGamma)
    let f' : Fin 4 → MvPolynomial (Fin 4) LGamma :=
      fun j => linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j))
    ∃ A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma),
      (∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j)) ∧
      (∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 = ∑ j : Fin 4, A' i j * f' j)
  smooth_linChange_C_L : ∀ (M : Matrix (Fin 4) (Fin 4) K), IsUnit M.det → ∀ (k : Fin 4),
    let ML := M.map (algebraMap K LGamma)
    let Q2' := linChangeHom ML Q2_L
    let h' := linChangeHom ML h_L
    (MvPolynomial.X k : MvPolynomial (Fin 4) LGamma) ^ 21 ∈
      Ideal.span ({Q2', h'} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
        MvPolynomial.pderiv ab.1 Q2' * MvPolynomial.pderiv ab.2 h' -
        MvPolynomial.pderiv ab.2 Q2' * MvPolynomial.pderiv ab.1 h')
  smooth_linChange_H : ∀ (M : Matrix (Fin 4) (Fin 4) K), IsUnit M.det →
    ∀ k : Fin 4, ∃ N : ℕ, (MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j (linChangeHom M FptSymbols.genericH))

end GL4CertsDefs

end FptGlobalOneForm


