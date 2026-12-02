-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_poly_a
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:06:27.396669+00:00
-- url     : https://prove2.me/submissions/a7091915-63d2-4ae0-bf13-4415dee6046b

import Definitions.hex_41.hex_2d.Def_HodgeComputerFPT_GriffithsSurj_Poly

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials

namespace FptGriffithsSurj

universe u

section PolyAProofs

variable {K : Type u} [Field K] [CharZero K]

/-- Classical Euler identity: for homogeneous `P` of degree `n`, `∑ x_i ∂_i P = n • P`. -/
lemma euler_identity_poly {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous n) :
    ∑ i : Fin 4, MvPolynomial.X i * MvPolynomial.pderiv i P = (n : K) • P := by
  rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : Finsupp.weight (1 : Fin 4 → ℕ) m = n := hP (MvPolynomial.mem_support_iff.mp hm)
  have hsum_m : (∑ i : Fin 4, m i) = n := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
    simpa using hdeg
  have hterm : ∀ i : Fin 4,
      MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial m (P.coeff m)) =
        (m i : K) • MvPolynomial.monomial m (P.coeff m) := fun i => by
    rw [MvPolynomial.pderiv_monomial]
    by_cases hmi : m i = 0
    · simp [hmi]
    · have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
        ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hji : i = j
        · subst hji; simp only [↓reduceIte]; omega
        · simp only [hji, ↓reduceIte, tsub_zero, zero_add]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hadd,
          MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← Nat.cast_sum, hsum_m]

lemma eulerCoordS_D_homog {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous n) :
    eulerCoordS (K := K) (KaehlerDifferential.D K (Poly4 K) P) = (n : K) • P := by
  rw [eulerCoordS_D, euler_identity_poly hP]

omit [CharZero K] in
lemma pderiv_isHomogeneous_poly {n : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous (n + 1)) (i : Fin 4) :
    (MvPolynomial.pderiv i P).IsHomogeneous n := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : P.coeff (m + Finsupp.single i 1) ≠ 0 := fun h0 => by simp [h0] at hm
  have hdeg := hP hne
  rw [Finsupp.weight_apply, Finsupp.sum] at hdeg ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  have hfin : ∀ s : Fin 4 →₀ ℕ, ∑ k ∈ s.support, s k = ∑ k : Fin 4, s k := fun s =>
    Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => Finsupp.notMem_support_iff.mp hk)
  rw [hfin] at hdeg
  rw [hfin]
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hdeg
  omega

omit [CharZero K] in
lemma pderiv_isHomogeneous_zero {P : Poly4 K} (hP : P.IsHomogeneous 0) (i : Fin 4) :
    MvPolynomial.pderiv i P = 0 := by
  rw [P.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hdeg : Finsupp.weight (1 : Fin 4 → ℕ) m = 0 := hP (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
  have hmi : m i = 0 := by
    have hle : m i ≤ ∑ j : Fin 4, m j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    omega
  rw [MvPolynomial.pderiv_monomial, hmi, Nat.cast_zero, mul_zero, map_zero]

omit [CharZero K] in
lemma pderiv_mem_homogSubZ {m : ℤ} {P : Poly4 K} (hP : P ∈ homogSubZ K m) (i : Fin 4) :
    MvPolynomial.pderiv i P ∈ homogSubZ K (m - 1) := by
  unfold homogSubZ at hP ⊢
  by_cases hm1 : 0 ≤ m - 1
  · have hm : 0 ≤ m := by omega
    simp only [hm, hm1, ↓reduceIte] at hP ⊢
    have hto : m.toNat = (m - 1).toNat + 1 := by omega
    rw [hto] at hP
    exact pderiv_isHomogeneous_poly hP i
  · simp only [hm1, ↓reduceIte, Submodule.mem_bot]
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte] at hP
      have hto : m.toNat = 0 := by omega
      rw [hto] at hP
      exact pderiv_isHomogeneous_zero hP i
    · simp only [hm, ↓reduceIte, Submodule.mem_bot] at hP
      rw [hP, map_zero]

omit [CharZero K] in
lemma homogProjZ_pderiv (m : ℤ) (i : Fin 4) (P : Poly4 K) :
    homogProjZ K m (MvPolynomial.pderiv i P) =
      MvPolynomial.pderiv i (homogProjZ K (m + 1) P) := by
  unfold homogProjZ
  by_cases hm : 0 ≤ m
  · have hm1 : 0 ≤ m + 1 := by omega
    simp only [hm, hm1, ↓reduceIte]
    have hto : (m + 1).toNat = m.toNat + 1 := by omega
    rw [hto]
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_pderiv,
        MvPolynomial.coeff_pderiv, MvPolynomial.coeff_homogeneousComponent]
    have hw : (e + Finsupp.single i 1).degree = e.degree + 1 := by
      rw [map_add, Finsupp.degree_single]
    rw [hw]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · simp
  · simp only [hm, ↓reduceIte]
    by_cases hm1 : 0 ≤ m + 1
    · simp only [hm1, ↓reduceIte]
      have hto : (m + 1).toNat = 0 := by omega
      rw [hto]
      exact (pderiv_isHomogeneous_zero (MvPolynomial.homogeneousComponent_isHomogeneous 0 P) i).symm
    · simp only [hm1, ↓reduceIte, LinearMap.zero_apply, map_zero]

omit [CharZero K] in
lemma smooth_H_ne_zero {H : Poly4 K} (hH : H.IsHomogeneous 6) (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H)) :
    H ≠ 0 := by
  intro h0
  subst h0
  have hp0 := hpow 0
  have hspan0 : Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i (0 : Poly4 K)) = ⊥ := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨i, rfl⟩; exact map_zero _
  rw [hspan0, Submodule.mem_bot] at hp0
  exact pow_ne_zero D (MvPolynomial.X_ne_zero 0) hp0

/-! ### Recursive Equivalence Between `DeRhamAlg K (Poly4 K)` and `KoszulObj` -/

lemma ιMulti_polyBasis_mem_constDeRhamAlg {q : ℕ} (idx : Fin q → Fin 4) :
    ExteriorAlgebra.ιMulti (Poly4 K) q (polyBasis (K := K) ∘ idx) ∈ constDeRhamAlg K := by
  rw [ExteriorAlgebra.ιMulti_apply]
  refine list_prod_mem fun x hx => ?_
  rw [List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  exact ι_polyBasis_mem_constDeRhamAlg (idx k)

lemma deRhamParity_mem_constDeRhamAlg {z : DeRhamAlg K (Poly4 K)} (hz : z ∈ constDeRhamAlg K) :
    deRhamParity K (Poly4 K) z ∈ constDeRhamAlg K := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩
    rw [deRhamParity_ι]
    exact neg_mem (ι_polyBasis_mem_constDeRhamAlg i)
  · intro c
    have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := rfl
    rw [hc, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy

lemma deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) :
    deRhamTotalDiff K (Poly4 K) z = 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩
    dsimp only
    rw [polyBasis_apply, deRhamTotalDiff_ι_D]
  · intro c
    have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (algebraMap K (Poly4 K) c) := rfl
    rw [hc, deRhamTotalDiff_algebraMap, Derivation.map_algebraMap, map_zero]
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro x y _ _ hx hy; rw [deRhamTotalDiff_mul, hx, hy, zero_mul, mul_zero, add_zero]

lemma projKer_mem_constDeRhamAlg (i : Fin 4) {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) :
    projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z ∈ constDeRhamAlg K := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, rfl⟩
    rw [projKer_ι]
    by_cases hji : j = i
    · subst hji
      have hb : (polyBasis (K := K)).coord j (polyBasis (K := K) j) = 1 := by
        simp [Module.Basis.coord_apply]
      rw [hb, one_smul, sub_self, map_zero]; exact zero_mem _
    · have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) j) = 0 := by
        simp [Module.Basis.coord_apply, Ne.symm hji]
      rw [hb, zero_smul, sub_zero]; exact ι_polyBasis_mem_constDeRhamAlg j
  · intro c
    have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := rfl
    rw [hc, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy

lemma interiorContraction_mem_constDeRhamAlg (i : Fin 4) {z : DeRhamAlg K (Poly4 K)}
    (hz : z ∈ constDeRhamAlg K) :
    interiorContraction ((polyBasis (K := K)).coord i) z ∈ constDeRhamAlg K := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, rfl⟩
    rw [interiorContraction_ι]
    by_cases hji : j = i
    · subst hji
      have hb : (polyBasis (K := K)).coord j (polyBasis (K := K) j) = 1 := by
        simp [Module.Basis.coord_apply]
      rw [hb, map_one]; exact one_mem _
    · have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) j) = 0 := by
        simp [Module.Basis.coord_apply, Ne.symm hji]
      rw [hb, map_zero]; exact zero_mem _
  · intro c
    have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := rfl
    rw [hc, interiorContraction_algebraMap]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro x y hx_m _ hx hy
    rw [interiorContraction_mul]
    exact add_mem (mul_mem hx (by assumption)) (mul_mem (deRhamParity_mem_constDeRhamAlg hx_m) hy)

lemma deRhamAugS_mem_homogSubZ_zero {z : DeRhamAlg K (Poly4 K)} (hz : z ∈ constDeRhamAlg K) :
    deRhamAugS (K := K) z ∈ homogSubZ K 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩; rw [deRhamAugS_ι]; exact Submodule.zero_mem _
  · intro c
    have hc : algebraMap K (DeRhamAlg K (Poly4 K)) c =
        algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (MvPolynomial.C c) := rfl
    rw [hc, deRhamAugS_algebraMap]
    change (MvPolynomial.C c : Poly4 K).IsHomogeneous 0
    exact MvPolynomial.isHomogeneous_C (Fin 4) c
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    have hmul := mul_mem_homogSubZ hx hy
    simpa using hmul

omit [CharZero K] in
lemma koszulToExt_mem_exteriorPower (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    koszulToExt (K := K) f l q x ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) := by
  induction l generalizing q with
  | nil =>
    cases q with
    | zero =>
      let x0 : Poly4 K := x
      exact ⟨x0, by change x0 • (1 : DeRhamAlg K (Poly4 K)) = algebraMap (Poly4 K) _ x0; rw [Algebra.smul_def, mul_one]⟩
    | succ _ => exact Submodule.zero_mem _
  | cons i tl ih =>
    cases q with
    | zero => exact ih 0 x
    | succ q' =>
      refine Submodule.add_mem _ (ih (q' + 1) x.1) ?_
      have h1 : ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) ∈
          ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by simp
      have hmul := (deRhamWedge K (Poly4 K) 1 q' ⟨_, h1⟩ ⟨_, ih q' x.2⟩).2
      rw [deRhamWedge_coe, Nat.add_comm 1 q'] at hmul
      exact hmul

omit [CharZero K] in
lemma projSubset_comp_of_subset {T₁ T₂ : Finset (Fin 4)} (hle : T₁ ⊆ T₂)
    (z : DeRhamAlg K (Poly4 K)) :
    projSubset (polyBasis (K := K)) T₂ (projSubset (polyBasis (K := K)) T₁ z) =
      projSubset (polyBasis (K := K)) T₁ z := by
  induction z using ExteriorAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, AlgHom.commutes]
  | ι ω =>
    rw [projSubset_ι, map_sum (ExteriorAlgebra.ι (Poly4 K)), map_sum (projSubset (polyBasis (K := K)) T₂)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, map_smul, projSubset_ι, Finset.sum_eq_single j]
    · have hb : (polyBasis (K := K)).coord j (polyBasis (K := K) j) = 1 := by
        simp [Module.Basis.coord_apply]
      rw [hb, one_smul]
    · intro k _ hkj
      have hb : (polyBasis (K := K)).coord k (polyBasis (K := K) j) = 0 := by
        simp [Module.Basis.coord_apply, hkj]
      rw [hb, zero_smul]
    · intro hnot; exact absurd (hle hj) hnot
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | mul u v hu hv => rw [map_mul, map_mul, hu, hv]

omit [CharZero K] in
lemma projSubset_koszulToExt (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    projSubset (polyBasis (K := K)) l.toFinset (koszulToExt (K := K) f l q x) =
      koszulToExt (K := K) f l q x := by
  induction l generalizing q with
  | nil =>
    cases q with
    | zero =>
      let x0 : Poly4 K := x
      change projSubset (polyBasis (K := K)) ∅ (algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) x0) = _
      exact AlgHom.commutes _ x0
    | succ _ => exact map_zero _
  | cons i tl ih =>
    have hle : tl.toFinset ⊆ (i :: tl).toFinset := by
      intro j hj; simp [List.mem_toFinset] at hj ⊢; exact Or.inr hj
    have hsub : ∀ z, projSubset (polyBasis (K := K)) tl.toFinset z = z →
        projSubset (polyBasis (K := K)) (i :: tl).toFinset z = z := fun z hz => by
      rw [← hz, projSubset_comp_of_subset hle z]
    cases q with
    | zero => exact hsub _ (ih 0 x)
    | succ q' =>
      change projSubset (polyBasis (K := K)) (i :: tl).toFinset
          (koszulToExt f tl (q' + 1) x.1 +
            ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q' x.2) = _
      rw [map_add, map_mul, hsub _ (ih (q' + 1) x.1), hsub _ (ih q' x.2)]
      congr 2
      rw [projSubset_ι, Finset.sum_eq_single i]
      · have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) i) = 1 := by
          simp [Module.Basis.coord_apply]
        rw [hb, one_smul]
      · intro k _ hki
        have hb : (polyBasis (K := K)).coord k (polyBasis (K := K) i) = 0 := by
          simp [Module.Basis.coord_apply, hki]
        rw [hb, zero_smul]
      · intro hnot; exfalso; exact hnot (by simp)

omit [CharZero K] in
lemma interiorContraction_of_not_mem_projSubset {i : Fin 4} {T : Finset (Fin 4)} (hi : i ∉ T)
    (z : DeRhamAlg K (Poly4 K)) (hz : projSubset (polyBasis (K := K)) T z = z) :
    interiorContraction ((polyBasis (K := K)).coord i) z = 0 := by
  have hall : ∀ y : DeRhamAlg K (Poly4 K),
      interiorContraction ((polyBasis (K := K)).coord i) (projSubset (polyBasis (K := K)) T y) = 0 := by
    intro y
    induction y using ExteriorAlgebra.induction with
    | algebraMap a => rw [AlgHom.commutes, interiorContraction_algebraMap]
    | ι ω =>
      rw [projSubset_ι, map_sum (ExteriorAlgebra.ι (Poly4 K)),
          map_sum (interiorContraction ((polyBasis (K := K)).coord i))]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [map_smul, map_smul, interiorContraction_ι]
      have hji : i ≠ j := fun heq => hi (heq ▸ hj)
      have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) j) = 0 := by
        simp [Module.Basis.coord_apply, hji]
      rw [hb, map_zero, smul_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | mul u v hu hv =>
      rw [map_mul, interiorContraction_mul, hu, hv, zero_mul, mul_zero, add_zero]
  rw [← hz]
  exact hall z

omit [CharZero K] in
lemma projKer_of_not_mem_projSubset {i : Fin 4} {T : Finset (Fin 4)} (hi : i ∉ T)
    (z : DeRhamAlg K (Poly4 K)) (hz : projSubset (polyBasis (K := K)) T z = z) :
    projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z = z := by
  have h1 := projKer_add_wedge_contraction ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) z
  rw [interiorContraction_of_not_mem_projSubset hi z hz, mul_zero, add_zero] at h1
  exact h1

omit [CharZero K] in
lemma extToKoszul_koszulToExt (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (hl : l.Nodup) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    extToKoszul (K := K) f l q (koszulToExt (K := K) f l q x) = x := by
  induction l generalizing q with
  | nil =>
    cases q with
    | zero => exact deRhamAugS_algebraMap x
    | succ _ => exact Subsingleton.elim (α := PUnit) _ _
  | cons i tl ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∉ tl.toFinset := by simpa using hl.1
    cases q with
    | zero =>
      change extToKoszul f tl 0
          (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) (koszulToExt f tl 0 x)) = x
      rw [projKer_of_not_mem_projSubset hi _ (projSubset_koszulToExt f tl 0 x)]
      exact ih hl.2 0 x
    | succ q' =>
      refine Prod.ext ?_ ?_
      · change extToKoszul f tl (q' + 1)
            (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i)
              (koszulToExt f tl (q' + 1) x.1 +
                ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q' x.2)) = x.1
        have hker_i : projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i)
            (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)) = 0 := by
          rw [projKer_ι]
          have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) i) = 1 := by
            simp [Module.Basis.coord_apply]
          rw [hb, one_smul, sub_self, map_zero]
        rw [map_add, map_mul, hker_i, zero_mul, add_zero,
            projKer_of_not_mem_projSubset hi _ (projSubset_koszulToExt f tl (q' + 1) x.1)]
        exact ih hl.2 (q' + 1) x.1
      · change extToKoszul f tl q'
            (interiorContraction ((polyBasis (K := K)).coord i)
              (koszulToExt f tl (q' + 1) x.1 +
                ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q' x.2)) = x.2
        rw [map_add, interiorContraction_of_not_mem_projSubset hi _
              (projSubset_koszulToExt f tl (q' + 1) x.1), zero_add,
            interiorContraction_mul, interiorContraction_ι,
            interiorContraction_of_not_mem_projSubset hi _
              (projSubset_koszulToExt f tl q' x.2), mul_zero, add_zero]
        have hb : (polyBasis (K := K)).coord i (polyBasis (K := K) i) = 1 := by
          simp [Module.Basis.coord_apply]
        rw [hb, map_one, one_mul]
        exact ih hl.2 q' x.2

omit [CharZero K] in
lemma koszulToExt_extToKoszul (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (hl : l.Nodup) (q : ℕ)
    {ω : DeRhamAlg K (Poly4 K)}
    (hω : ω ∈ ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)))
    (hsub : projSubset (polyBasis (K := K)) l.toFinset ω = ω) :
    koszulToExt (K := K) f l q (extToKoszul (K := K) f l q ω) = ω := by
  induction l generalizing q ω with
  | nil =>
    have h0 : projSubset (polyBasis (K := K)) ∅ ω = ω := by simpa using hsub
    obtain ⟨a, ha⟩ := projSubset_empty (polyBasis (K := K)) ω
    rw [h0] at ha
    cases q with
    | zero =>
      change algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) (deRhamAugS ω) = ω
      rw [ha, deRhamAugS_algebraMap]
    | succ q' =>
      have ha0 : a = 0 := by
        have hmem : algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) a ∈
            ⋀[Poly4 K]^(q' + 1) (KaehlerDifferential K (Poly4 K)) := ha ▸ hω
        have hε : deRhamAugS (K := K) (algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) a) = 0 := by
          refine exteriorPower_basis_add_induction (polyBasis (K := K)) (q' + 1)
            (fun t => deRhamAugS (K := K) t = 0) (map_zero _)
            (fun u v hu hv => by rw [map_add, hu, hv, add_zero])
            (fun c idx => ?_) hmem
          rw [map_smul, ExteriorAlgebra.ιMulti_apply]
          simp only [List.ofFn_succ, List.prod_cons, map_mul, Function.comp_apply, deRhamAugS_ι,
            zero_mul, smul_zero]
        rwa [deRhamAugS_algebraMap] at hε
      rw [ha, ha0, map_zero]; rfl
  | cons i tl ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∉ tl.toFinset := by simpa using hl.1
    have hsub' : projSubset (polyBasis (K := K)) (insert i tl.toFinset) ω = ω := by
      simpa using hsub
    have hsplit := projKer_add_wedge_contraction ((polyBasis (K := K)).coord i)
      (polyBasis (K := K) i) ω
    have hker_sub : projSubset (polyBasis (K := K)) tl.toFinset
        (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω) =
        projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω := by
      have h1 : projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω =
          projSubset (polyBasis (K := K)) tl.toFinset ω := by
        conv_lhs => rw [← hsub']
        exact projKer_comp_projSubset_insert (polyBasis (K := K)) hi ω
      rw [h1]
      exact projSubset_comp_of_subset Finset.Subset.rfl ω
    have hker_mem : projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω ∈
        ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)) := by
      refine exteriorPower_basis_add_induction (polyBasis (K := K)) q
        (fun t => projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) t ∈
          ⋀[Poly4 K]^q (KaehlerDifferential K (Poly4 K)))
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun u v hu hv => by rw [map_add]; exact Submodule.add_mem _ hu hv)
        (fun c idx => ?_) hω
      rw [map_smul]
      refine Submodule.smul_mem _ c ?_
      have hιm : ∀ (k : ℕ) (g : Fin k → KaehlerDifferential K (Poly4 K)),
          projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i)
              (ExteriorAlgebra.ιMulti (Poly4 K) k g) ∈
            ⋀[Poly4 K]^k (KaehlerDifferential K (Poly4 K)) := by
        intro k; induction k with
        | zero =>
          intro g
          have h1 : ExteriorAlgebra.ιMulti (Poly4 K) 0 g = 1 := by simp [ExteriorAlgebra.ιMulti_apply]
          rw [h1, map_one]
          exact ⟨1, by rw [LinearMap.toSpanSingleton_apply, one_smul]⟩
        | succ k' ihk =>
          intro g
          have h1 : ExteriorAlgebra.ιMulti (Poly4 K) (k' + 1) g =
              ExteriorAlgebra.ι (Poly4 K) (g 0) * ExteriorAlgebra.ιMulti (Poly4 K) k' (Fin.tail g) := by
            simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
          rw [h1, map_mul, projKer_ι]
          have hdeg1 : ExteriorAlgebra.ι (Poly4 K)
              (g 0 - ((polyBasis (K := K)).coord i (g 0)) • polyBasis (K := K) i) ∈
              ⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K)) := by
            rw [show (⋀[Poly4 K]^1 (KaehlerDifferential K (Poly4 K))) =
                LinearMap.range (ExteriorAlgebra.ι (Poly4 K)) from pow_one _]
            exact ⟨g 0 - ((polyBasis (K := K)).coord i (g 0)) • polyBasis (K := K) i, rfl⟩
          have hmul := (deRhamWedge K (Poly4 K) 1 k' ⟨_, hdeg1⟩ ⟨_, ihk (Fin.tail g)⟩).2
          rw [deRhamWedge_coe, Nat.add_comm 1 k'] at hmul
          exact hmul
      exact hιm q (polyBasis (K := K) ∘ idx)
    cases q with
    | zero =>
      have hi0 : interiorContraction ((polyBasis (K := K)).coord i) ω = 0 :=
        interiorContraction_mem_exteriorPower_zero _ hω
      rw [hi0, mul_zero, add_zero] at hsplit
      change koszulToExt f tl 0
          (extToKoszul f tl 0 (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω)) = ω
      rw [ih hl.2 0 hker_mem hker_sub, hsplit]
    | succ q' =>
      have hint_sub : projSubset (polyBasis (K := K)) tl.toFinset
          (interiorContraction ((polyBasis (K := K)).coord i) ω) =
          interiorContraction ((polyBasis (K := K)).coord i) ω := by
        rw [← hsub']
        exact projSubset_interiorContraction_insert (polyBasis (K := K)) hi ω
      have hint_mem : interiorContraction ((polyBasis (K := K)).coord i) ω ∈
          ⋀[Poly4 K]^q' (KaehlerDifferential K (Poly4 K)) :=
        interiorContraction_mem_exteriorPower _ hω
      change koszulToExt f tl (q' + 1)
            (extToKoszul f tl (q' + 1)
              (projKer ((polyBasis (K := K)).coord i) (polyBasis (K := K) i) ω)) +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) *
            koszulToExt f tl q'
              (extToKoszul f tl q' (interiorContraction ((polyBasis (K := K)).coord i) ω)) = ω
      rw [ih hl.2 (q' + 1) hker_mem hker_sub, ih hl.2 q' hint_mem hint_sub, hsplit]

omit [CharZero K] in
/-- **Exact Intertwining of Wedge Product with `koszulD`:**
`(∑ j ∈ l, f j • dx_j) ∧ koszulToExt f l q x = koszulToExt f l (q + 1) (koszulD (l.map f) S q x)`! -/
lemma wedge_mul_koszulToExt (f : Fin 4 → Poly4 K) (l : List (Fin 4)) (hl : l.Nodup) (q : ℕ)
    (x : KoszulObj (l.map f) (Poly4 K) q) :
    (∑ j ∈ l.toFinset, f j • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) j)) *
        koszulToExt (K := K) f l q x =
      koszulToExt (K := K) f l (q + 1) (koszulD (l.map f) (Poly4 K) q x) := by
  induction l generalizing q with
  | nil =>
    cases q <;> simp [koszulToExt]
  | cons i tl ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∉ tl.toFinset := by simpa using hl.1
    set α := ∑ j ∈ tl.toFinset, f j • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) j)
    have hsum : (∑ j ∈ (i :: tl).toFinset,
        f j • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) j)) =
        f i • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) + α := by
      simpa [α] using Finset.sum_insert hi
    have hα_anti : α * ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) =
        -(ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * α) := by
      have hp : deRhamParity K (Poly4 K) α = -α := by
        dsimp only [α]
        rw [map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, deRhamParity_ι, smul_neg]
      have hcomm := deRhamParity_mul_ι_comm K (Poly4 K) α (polyBasis (K := K) i)
      rw [hp, neg_mul] at hcomm
      exact neg_eq_iff_eq_neg.mp hcomm
    rw [hsum]
    cases q with
    | zero =>
      let x0 : KoszulObj (tl.map f) (Poly4 K) 0 := x
      change (f i • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) + α) *
          koszulToExt f tl 0 x0 =
        koszulToExt f tl 1 (koszulD (tl.map f) (Poly4 K) 0 x0) +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) *
            koszulToExt f tl 0 (f i • x0)
      rw [add_mul, ih hl.2 0 x0, map_smul (koszulToExt f tl 0), smul_mul_assoc, mul_smul_comm, add_comm]
    | succ q' =>
      let x1 : KoszulObj (tl.map f) (Poly4 K) (q' + 1) := x.1
      let x2 : KoszulObj (tl.map f) (Poly4 K) q' := x.2
      change (f i • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) + α) *
          (koszulToExt f tl (q' + 1) x1 +
            ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt f tl q' x2) =
        koszulToExt f tl (q' + 2) (koszulD (tl.map f) (Poly4 K) (q' + 1) x1) +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) *
            koszulToExt f tl (q' + 1) (f i • x1 - koszulD (tl.map f) (Poly4 K) q' x2)
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc,
          ← mul_assoc (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)),
          ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero, add_zero, ← mul_assoc, hα_anti,
          neg_mul, mul_assoc, ih hl.2 (q' + 1) x1, ih hl.2 q' x2, map_sub,
          map_smul (koszulToExt f tl (q' + 1)), mul_sub, mul_smul_comm]
      abel

/-- Full `S`-linear equivalence `deRhamModule K (Poly4 K) q ≃ₗ[Poly4 K] KoszulObj (allIdx4.map f) S q`. -/
def polyDeRhamEquivKoszul (f : Fin 4 → Poly4 K) (q : ℕ) :
    deRhamModule K (Poly4 K) q ≃ₗ[Poly4 K] KoszulObj (allIdx4.map f) (Poly4 K) q where
  toFun ω := extToKoszul f allIdx4 q ω.1
  invFun x := ⟨koszulToExt f allIdx4 q x, koszulToExt_mem_exteriorPower f allIdx4 q x⟩
  left_inv ω := Subtype.ext (koszulToExt_extToKoszul f allIdx4 allIdx4_nodup q ω.2
    (by rw [allIdx4_toFinset]; exact projSubset_univ (polyBasis (K := K)) ω.1))
  right_inv x := extToKoszul_koszulToExt f allIdx4 allIdx4_nodup q x
  map_add' x y := map_add (extToKoszul f allIdx4 q) x.1 y.1
  map_smul' s x := map_smul (extToKoszul f allIdx4 q) s x.1

omit [CharZero K] in
lemma exteriorPower_poly_eq_zero_of_gt_four {q : ℕ} (hq : 4 < q)
    (ω : deRhamModule K (Poly4 K) q) : ω = 0 := by
  apply (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).injective
  have hsub := koszulObj_subsingleton_of_gt (L := K) (allIdx4.map (fun _ => (0 : Poly4 K))) q
    (by simp [allIdx4]; omega)
  exact hsub.elim _ _

omit [CharZero K] in
/-- For `H ∈ Poly4 K`, `ι(D H)` matches the Koszul 1-form `∑_i ∂_i H • dx_i`. -/
lemma ι_D_eq_sum_pderiv (H : Poly4 K) :
    ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) =
      ∑ j ∈ allIdx4.toFinset,
        MvPolynomial.pderiv j H • ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) j) := by
  rw [allIdx4_toFinset, poly_D_eq_sum_pderiv, map_sum]
  refine Finset.sum_congr rfl fun j _ => map_smul _ _ _

omit [CharZero K] in
lemma dH_wedge_eq_koszulD (H : Poly4 K) (q : ℕ) (ω : deRhamModule K (Poly4 K) q) :
    ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * ω.1 =
      koszulToExt (fun i => MvPolynomial.pderiv i H) allIdx4 (q + 1)
        (koszulD (allIdx4.map (fun i => MvPolynomial.pderiv i H)) (Poly4 K) q
          (polyDeRhamEquivKoszul (fun i => MvPolynomial.pderiv i H) q ω)) := by
  rw [ι_D_eq_sum_pderiv,
      ← wedge_mul_koszulToExt (fun i => MvPolynomial.pderiv i H) allIdx4 allIdx4_nodup q,
      show koszulToExt (fun i => MvPolynomial.pderiv i H) allIdx4 q
          (polyDeRhamEquivKoszul (fun i => MvPolynomial.pderiv i H) q ω) = ω.1 from
        congrArg Subtype.val ((polyDeRhamEquivKoszul (fun i => MvPolynomial.pderiv i H) q).left_inv ω)]

end PolyAProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsPolyAProp.{u} where
  euler_identity_poly := @FptGriffithsSurj.euler_identity_poly.{u}
  eulerCoordS_D_homog := @FptGriffithsSurj.eulerCoordS_D_homog.{u}
  pderiv_isHomogeneous_poly := fun {_K} _ _ => @FptGriffithsSurj.pderiv_isHomogeneous_poly.{u} _ _
  pderiv_isHomogeneous_zero := fun {_K} _ _ => @FptGriffithsSurj.pderiv_isHomogeneous_zero.{u} _ _
  pderiv_mem_homogSubZ := fun {_K} _ _ => @FptGriffithsSurj.pderiv_mem_homogSubZ.{u} _ _
  homogProjZ_pderiv := fun {_K} _ _ => @FptGriffithsSurj.homogProjZ_pderiv.{u} _ _
  smooth_H_ne_zero := fun {_K} _ _ => @FptGriffithsSurj.smooth_H_ne_zero.{u} _ _
  deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg := @FptGriffithsSurj.deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg.{u}
  projKer_mem_constDeRhamAlg := @FptGriffithsSurj.projKer_mem_constDeRhamAlg.{u}
  interiorContraction_mem_constDeRhamAlg := @FptGriffithsSurj.interiorContraction_mem_constDeRhamAlg.{u}
  deRhamAugS_mem_homogSubZ_zero := @FptGriffithsSurj.deRhamAugS_mem_homogSubZ_zero.{u}
  koszulToExt_mem_exteriorPower := fun {_K} _ _ => @FptGriffithsSurj.koszulToExt_mem_exteriorPower.{u} _ _
  extToKoszul_koszulToExt := fun {_K} _ _ => @FptGriffithsSurj.extToKoszul_koszulToExt.{u} _ _
  koszulToExt_extToKoszul := fun {_K} _ _ => @FptGriffithsSurj.koszulToExt_extToKoszul.{u} _ _
  wedge_mul_koszulToExt := fun {_K} _ _ => @FptGriffithsSurj.wedge_mul_koszulToExt.{u} _ _
  exteriorPower_poly_eq_zero_of_gt_four := fun {_K} _ _ => @FptGriffithsSurj.exteriorPower_poly_eq_zero_of_gt_four.{u} _ _
  ι_D_eq_sum_pderiv := fun {_K} _ _ => @FptGriffithsSurj.ι_D_eq_sum_pderiv.{u} _ _
