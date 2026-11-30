-- Prove2me | solution 1 for ChvatalOneHard398.SAT.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:06:36.4631+00:00
-- url     : https://prove2.me/submissions/4b6a5ad2-4a66-41e0-a39c-a01463b53d0d

import Mathlib
import Definitions.hex_e8.hex_23.Def_ChvatalOneHard398_SAT_Geometry
open scoped BigOperators
open ChvatalOneHard398.SAT
namespace P24L22
lemma inner_E {m : ℕ} (x y : E m) : inner ℝ x y = ∑ j, x j * y j := by
  simp [PiLp.inner_apply, mul_comm]
noncomputable def gen {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) : Fin r ⊕ Fin m → E m
  | Sum.inl i => zVec (fun j => H i j)
  | Sum.inr k => zVec (fun j => if j = k then (D:ℤ) else 0)
noncomputable def L0 {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) : Submodule ℤ (E m) :=
  Submodule.span ℤ (Set.range (gen D H))
noncomputable def Zb (m : ℕ) : Module.Basis (Fin m) ℝ (E m) := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
lemma zVec_mem_Z {m : ℕ} (t : Fin m → ℤ) : zVec t ∈ Submodule.span ℤ (Set.range (Zb m)) := by
  rw [Module.Basis.mem_span_iff_repr_mem]
  intro i
  refine ⟨t i, ?_⟩
  simp [Zb, zVec]
lemma L0_le {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) :
    L0 D H ≤ Submodule.span ℤ (Set.range (Zb m)) := by
  rw [L0, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  cases k with
  | inl i => exact zVec_mem_Z _
  | inr k => exact zVec_mem_Z _
instance L0_discrete {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) :
    DiscreteTopology (L0 D H) := by
  have h : DiscreteTopology ((Submodule.span ℤ (Set.range (Zb m)) : Submodule ℤ (E m)) : Set (E m)) :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (Zb m))))
  exact DiscreteTopology.of_subset h (L0_le D H)
lemma L0_isZLattice {m r : ℕ} (D : ℕ) (hD : 1 ≤ D) (H : Matrix (Fin r) (Fin m) ℤ) :
    IsZLattice ℝ (L0 D H) := by
  refine ⟨?_⟩
  rw [eq_top_iff, ← (Zb m).span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have hmem : gen D H (Sum.inr k) ∈ Submodule.span ℝ (L0 D H : Set (E m)) :=
    Submodule.subset_span (Submodule.subset_span ⟨Sum.inr k, rfl⟩)
  have heq : Zb m k = ((D:ℝ)⁻¹) • gen D H (Sum.inr k) := by
    have hD' : (D:ℝ) ≠ 0 := by positivity
    ext j
    simp only [Zb, gen, zVec, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_toBasis]
    by_cases hj : j = k
    · subst hj; simp [hD']
    · simp [hj]
  rw [SetLike.mem_coe, heq]
  exact Submodule.smul_mem _ _ hmem
lemma mem_one_iff (a : ℝ) : a ∈ (1 : Submodule ℤ ℝ) ↔ ∃ k : ℤ, (k:ℝ) = a := by
  rw [Submodule.mem_one]; simp
lemma inner_gen_inl {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) (i : Fin r) (v : E m) :
    inner ℝ (gen D H (Sum.inl i)) v = ∑ j, (H i j : ℝ) * v j := by
  rw [inner_E]; simp [gen, zVec]
lemma inner_gen_inr {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) (k : Fin m) (v : E m) :
    inner ℝ (gen D H (Sum.inr k)) v = (D:ℝ) * v k := by
  rw [inner_E]; simp [gen, zVec]
lemma kernel_ek {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) (k : Fin m) :
    (fun j => if j = k then (D:ℤ) else 0) ∈ congruenceKernel D H := by
  intro i
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Dvd.intro_left _ rfl
lemma mem_L0_iff {m r : ℕ} (D : ℕ) (H : Matrix (Fin r) (Fin m) ℤ) (y : E m) :
    y ∈ L0 D H ↔ ∃ (z : Fin r → ℤ) (u : Fin m → ℤ),
        y = WithLp.toLp 2 (fun j => (((∑ i, H i j * z i) + (D : ℤ)*u j : ℤ) : ℝ)) := by
  rw [L0, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => c (Sum.inl i), fun j => c (Sum.inr j), ?_⟩
    ext j
    simp only [Fintype.sum_sum_type, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, gen, zVec, zsmul_eq_mul]
    simp [mul_ite, Finset.sum_ite_eq', mul_comm]
  · rintro ⟨z, u, rfl⟩
    refine ⟨Sum.elim z u, ?_⟩
    ext j
    simp only [Fintype.sum_sum_type, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, gen, zVec, zsmul_eq_mul, Sum.elim_inl, Sum.elim_inr]
    simp [mul_ite, Finset.sum_ite_eq', mul_comm]
theorem main {m r : ℕ} (D : ℕ) (hD : 1 ≤ D) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (H : Matrix (Fin r) (Fin m) ℤ) :
    (fun w : E m => (D : ℝ) • w) ''
        (RegevLWE.GaussConv.dual (congruenceLattice D H) : Set (E m)) =
      {y : E m | ∃ (z : Fin r → ℤ) (u : Fin m → ℤ),
        y = WithLp.toLp 2 (fun j => (((∑ i, H i j * z i) + (D : ℤ)*u j : ℤ) : ℝ))} := by
  have hD0 : (D:ℝ) ≠ 0 := by have : (0:ℝ) < D := by exact_mod_cast hD
                             exact this.ne'
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← mem_L0_iff]
    haveI := L0_isZLattice D hD H
    let b := Module.Free.chooseBasis ℤ (L0 D H)
    let b' := b.ofZLatticeBasis ℝ (L0 D H)
    have hspan : Submodule.span ℤ (Set.range b') = L0 D H := b.ofZLatticeBasis_span ℝ (L0 D H)
    have hnd : (innerₗ (E m)).Nondegenerate := by
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have := hx x
        simpa [innerₗ_apply_apply] using this
      · have := hx x
        simpa [innerₗ_apply_apply] using this
    rw [← hspan, ← LinearMap.BilinForm.dualSubmodule_dualSubmodule_flip_of_basis (innerₗ (E m)) hnd b', hspan]
    intro v hv
    have hv' : ∀ w ∈ L0 D H, ∃ k : ℤ, (k:ℝ) = inner ℝ w v := by
      intro w hw
      have := hv w hw
      rw [mem_one_iff] at this
      simpa [innerₗ_apply_apply] using this
    have ht : ∀ k, ∃ t : ℤ, (t:ℝ) = (D:ℝ) * v k := by
      intro k
      obtain ⟨t, ht⟩ := hv' _ (Submodule.subset_span ⟨Sum.inr k, rfl⟩)
      exact ⟨t, by rw [ht, inner_gen_inr]⟩
    choose t ht using ht
    have htK : t ∈ congruenceKernel D H := by
      intro i
      obtain ⟨n, hn⟩ := hv' _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      rw [inner_gen_inl] at hn
      refine ⟨n, ?_⟩
      have : ((∑ j, H i j * t j : ℤ) : ℝ) = ((D * n : ℤ) : ℝ) := by
        push_cast
        simp_rw [ht, hn, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      exact_mod_cast this
    have hDv : (D:ℝ) • v = zVec t := by
      ext k; simp [zVec, ht]
    have hmem : zVec t ∈ congruenceLattice D H := Submodule.subset_span ⟨t, htK, rfl⟩
    have := hx _ hmem
    rw [mem_one_iff] at this ⊢
    obtain ⟨k, hk⟩ := this
    refine ⟨k, ?_⟩
    simp only [innerₗ_apply_apply] at hk ⊢
    rw [hk, ← hDv, inner_smul_left, inner_smul_right]
    simp
  · rintro ⟨z, u, rfl⟩
    refine ⟨((D:ℝ)⁻¹) • WithLp.toLp 2 (fun j => (((∑ i, H i j * z i) + (D : ℤ)*u j : ℤ) : ℝ)), ?_, ?_⟩
    · intro w hw
      have hle : congruenceLattice D H ≤ Submodule.comap
          ((innerₗ (E m) (((D:ℝ)⁻¹) • WithLp.toLp 2
            (fun j => (((∑ i, H i j * z i) + (D : ℤ)*u j : ℤ) : ℝ)))).restrictScalars ℤ) 1 := by
        rw [congruenceLattice, Submodule.span_le]
        rintro _ ⟨s, hs, rfl⟩
        choose c hc using hs
        simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply,
          innerₗ_apply_apply, mem_one_iff]
        refine ⟨∑ i, z i * c i + ∑ j, u j * s j, ?_⟩
        have hint : (D:ℤ) * (∑ i, z i * c i + ∑ j, u j * s j)
            = ∑ j, ((∑ i, H i j * z i) + (D:ℤ) * u j) * s j := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          have h1 : ∑ i, (D:ℤ) * (z i * c i) = ∑ i, z i * ∑ j, H i j * s j := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hc i]; ring
          rw [h1]
          simp_rw [Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1
          · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
          · refine Finset.sum_congr rfl (fun j _ => by ring)
        have hR : ((D:ℝ)) * ((∑ i, z i * c i + ∑ j, u j * s j : ℤ) : ℝ)
            = ((∑ j, ((∑ i, H i j * z i) + (D:ℤ) * u j) * s j : ℤ) : ℝ) := by
          exact_mod_cast hint
        rw [inner_smul_left, inner_E]
        simp only [zVec, RCLike.conj_to_real]
        field_simp
        rw [mul_comm] at hR
        rw [hR]
        push_cast
        rfl
      exact hle hw
    · rw [smul_smul, mul_inv_cancel₀ hD0, one_smul]
end P24L22
open P24L22 in
theorem solution {m r : ℕ} (D : ℕ) (hD : 1 ≤ D) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (H : Matrix (Fin r) (Fin m) ℤ) :
    (fun w : E m => (D : ℝ) • w) ''
        (RegevLWE.GaussConv.dual (congruenceLattice D H) : Set (E m)) =
      {y : E m | ∃ (z : Fin r → ℤ) (u : Fin m → ℤ),
        y = WithLp.toLp 2 (fun j => (((∑ i, H i j * z i) + (D : ℤ)*u j : ℤ) : ℝ))} :=
  P24L22.main D hD hm hr H
