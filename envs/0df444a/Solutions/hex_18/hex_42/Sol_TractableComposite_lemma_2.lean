-- Prove2me | solution 1 for TractableComposite.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T21:44:54.376092+00:00
-- url     : https://prove2.me/submissions/e21aabd9-cc0d-458c-8802-3c294df6cd07

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Supermodularity_Monotonicity_SupermodularOn
import Definitions.hex_67.hex_c8.Def_TractableComposite_prodSimplex
import Definitions.hex_44.hex_8f.Def_TractableComposite_prodVert
import Definitions.hex_ca.hex_c2.Def_TractableComposite_concOn
import Definitions.hex_fb.hex_10.Def_TractableComposite_ConcaveExtendable
import Definitions.hex_1c.hex_c3.Def_TractableComposite_IsMovement
import Definitions.hex_5f.hex_fe.Def_TractableComposite_stairVtx
import Definitions.hex_4c.hex_31.Def_TractableComposite_stairSimplex
import Definitions.hex_29.hex_94.Def_TractableComposite_zeta
import Definitions.hex_d6.hex_d7.Def_TractableComposite_Delta
import Theorems.hex_20.hex_25.Thm_TractableComposite_proposition_3

open TractableComposite

namespace Lemma2Aux

def coeff {n : ℕ} (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  if h : j.val < n then v j - v ⟨j.val + 1, by omega⟩ else v j

lemma coeff_add {n : ℕ} (v₁ v₂ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    coeff (v₁ + v₂) j = coeff v₁ j + coeff v₂ j := by
  simp only [coeff, Pi.add_apply]
  split_ifs <;> ring

lemma coeff_smul {n : ℕ} (c : ℝ) (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    coeff (c • v) j = c * coeff v j := by
  simp only [coeff, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma sum_coeff_tail {n : ℕ} (v : Fin (n + 1) → ℝ) (l : Fin (n + 1)) :
    ∑ j : Fin (n + 1) with l ≤ j, coeff v j = v l := by
  suffices ∀ r : ℕ, ∀ (hr : r ≤ n),
      ∑ j : Fin (n + 1) with n - r ≤ j.val, coeff v j = v ⟨n - r, by omega⟩ by
    have h := this (n - l.val) (by omega)
    have hsub : n - (n - l.val) = l.val := by omega
    have hfilt : Finset.univ.filter (fun j : Fin (n + 1) => l ≤ j) =
        Finset.univ.filter (fun j : Fin (n + 1) => n - (n - l.val) ≤ j.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub]
      rfl
    rw [hfilt, h]
    congr 1
    ext
    exact hsub
  intro r
  induction r with
  | zero =>
    intro _
    have hfilt : Finset.univ.filter (fun j : Fin (n + 1) => n - 0 ≤ j.val) = {Fin.last n} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_last]
      omega
    rw [hfilt, Finset.sum_singleton]
    have hnot : ¬ (Fin.last n).val < n := by simp
    simp only [coeff, hnot, ↓reduceDIte]
    rfl
  | succ r ih =>
    intro hr
    let j₀ : Fin (n + 1) := ⟨n - (r + 1), by omega⟩
    have hfilt : Finset.univ.filter (fun j : Fin (n + 1) => n - (r + 1) ≤ j.val) =
        insert j₀ (Finset.univ.filter (fun j : Fin (n + 1) => n - r ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j₀, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert]
    · rw [ih (by omega)]
      have hlt : j₀.val < n := by dsimp [j₀]; omega
      simp only [coeff, hlt, ↓reduceDIte]
      have hnext : (⟨j₀.val + 1, by omega⟩ : Fin (n + 1)) = ⟨n - r, by omega⟩ := by
        ext; dsimp [j₀]; omega
      rw [hnext]
      ring
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀]
      omega

lemma sum_coeff_univ {n : ℕ} (v : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), coeff v j = v 0 := by
  have h := sum_coeff_tail v 0
  have hfilt : Finset.univ.filter (fun j : Fin (n + 1) => (0 : Fin (n + 1)) ≤ j) = Finset.univ := by
    ext j; simp
  rwa [hfilt] at h

lemma coeff_zeta {n : ℕ} (j₀ j : Fin (n + 1)) :
    coeff (zeta n j₀) j = if j = j₀ then 1 else 0 := by
  simp only [coeff, zeta, Fin.le_iff_val_le_val, Fin.ext_iff]
  split_ifs <;> first | rfl | omega | ring

def mapT {d n : ℕ} (υ : Fin d → Fin (n + 1) → (Fin (n + 1) → ℝ)) :
    (Fin d → Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin d → Fin (n + 1) → ℝ) where
  toFun z i := ∑ j : Fin (n + 1), coeff (z i) j • υ i j
  map_add' z₁ z₂ := by
    ext i l
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff_add, add_mul,
      Finset.sum_add_distrib]
  map_smul' c z := by
    ext i l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply, coeff_smul,
      mul_assoc, ← Finset.mul_sum]

lemma mapT_zeta {d n : ℕ} (υ : Fin d → Fin (n + 1) → (Fin (n + 1) → ℝ))
    (g : Fin d → Fin (n + 1)) :
    mapT υ (fun i => zeta n (g i)) = fun i => υ i (g i) := by
  ext i l
  simp only [mapT, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coeff_zeta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma mapT_mem_prodSimplex {d n : ℕ} (υ : Fin d → Fin (n + 1) → (Fin (n + 1) → ℝ))
    {z : Fin d → Fin (n + 1) → ℝ} (hz : z ∈ Delta d n) :
    mapT υ z ∈ prodSimplex υ := by
  intro i
  have hw0 : ∀ j : Fin (n + 1), 0 ≤ coeff (z i) j := by
    intro j
    simp only [coeff]
    split_ifs with hlt
    · have hle := (hz i).2.2 ⟨j.val, hlt⟩
      exact sub_nonneg.mpr hle
    · have hj : j = Fin.last n := by ext; simp; omega
      rw [hj]
      exact (hz i).2.1
  have hw1 : ∑ j : Fin (n + 1), coeff (z i) j = 1 := by
    rw [sum_coeff_univ, (hz i).1]
  change ∑ j : Fin (n + 1), coeff (z i) j • υ i j ∈ convexHull ℝ (Set.range (υ i))
  exact (convex_convexHull ℝ _).sum_mem (fun j _ => hw0 j) hw1
    (fun j _ => subset_convexHull ℝ _ (Set.mem_range_self j))

lemma exists_preimage_Delta {d n : ℕ} (υ : Fin d → Fin (n + 1) → (Fin (n + 1) → ℝ))
    {r : Fin d → Fin (n + 1) → ℝ} (hr : r ∈ prodSimplex υ) :
    ∃ z ∈ Delta d n, mapT υ z = r := by
  have hex : ∀ i : Fin d, ∃ w : Fin (n + 1) → ℝ,
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • υ i j = r i := by
    intro i
    have hmem : r i ∈ convexHull ℝ (Set.range (υ i)) := hr i
    rw [convexHull_range_eq_exists_affineCombination] at hmem
    rcases hmem with ⟨s, w, hw0, hw1, heq⟩
    refine ⟨fun j => if j ∈ s then w j else 0, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs with hj
      · exact hw0 j hj
      · exact le_rfl
    · rw [← Finset.sum_filter]
      have : Finset.univ.filter (fun j => j ∈ s) = s := by ext j; simp
      rwa [this]
    · simp_rw [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j => j ∈ s) = s := by ext j; simp
      rw [hfilt]
      rw [Finset.affineCombination_eq_linear_combination s (υ i) w hw1] at heq
      exact heq
  choose w hw0 hw1 hweq using hex
  let z : Fin d → Fin (n + 1) → ℝ := fun i l => ∑ j : Fin (n + 1) with l ≤ j, w i j
  have hcoeff : ∀ i j, coeff (z i) j = w i j := by
    intro i j
    simp only [coeff, z]
    split_ifs with hlt
    · have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) =
          insert j (Finset.univ.filter (fun k : Fin (n + 1) => (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ≤ k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_iff_val_le_val,
          Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert]
      · ring
      · simp [Fin.le_iff_val_le_val]
    · have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) = {j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
  refine ⟨z, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · simp only [z]
      have hfilt : Finset.univ.filter (fun j : Fin (n + 1) => (0 : Fin (n + 1)) ≤ j) = Finset.univ := by
        ext j; simp
      rw [hfilt, hw1 i]
    · simp only [z]
      exact Finset.sum_nonneg fun j _ => hw0 i j
    · intro j
      have h1 := hcoeff i j.castSucc
      have hlt : j.castSucc.val < n := j.isLt
      simp only [coeff, hlt, ↓reduceDIte] at h1
      have hnext : (⟨j.castSucc.val + 1, by omega⟩ : Fin (n + 1)) = j.succ := by ext; simp
      rw [hnext] at h1
      have hnn := hw0 i j.castSucc
      linarith
  · ext i l
    simp only [mapT, LinearMap.coe_mk, AddHom.coe_mk, hcoeff]
    exact congr_fun (hweq i) l

lemma mapT_injOn_Delta {d n : ℕ} {υ : Fin d → Fin (n + 1) → (Fin (n + 1) → ℝ)}
    (hυ_simplex : ∀ i, AffineIndependent ℝ (υ i)) :
    Set.InjOn (mapT υ) (Delta d n) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  ext i l
  have hiEq : ∑ j : Fin (n + 1), coeff (z₁ i) j • υ i j =
      ∑ j : Fin (n + 1), coeff (z₂ i) j • υ i j := congr_fun hEq i
  let w : Fin (n + 1) → ℝ := fun j => coeff (z₁ i) j - coeff (z₂ i) j
  have hw0 : ∑ j : Fin (n + 1), w j = 0 := by
    simp only [w, Finset.sum_sub_distrib, sum_coeff_univ, (hz₁ i).1, (hz₂ i).1, sub_self]
  have hcomb : ∑ j : Fin (n + 1), w j • υ i j = 0 := by
    simp only [w, sub_smul, Finset.sum_sub_distrib, hiEq, sub_self]
  have hzero : ∀ j : Fin (n + 1), w j = 0 := fun j =>
    (affineIndependent_iff.mp (hυ_simplex i)) Finset.univ w hw0 hcomb j (Finset.mem_univ j)
  have hceq : ∀ j : Fin (n + 1), coeff (z₁ i) j = coeff (z₂ i) j := fun j =>
    sub_eq_zero.mp (hzero j)
  rw [← sum_coeff_tail (z₁ i) l, ← sum_coeff_tail (z₂ i) l]
  exact Finset.sum_congr rfl fun j _ => hceq j

lemma Delta_convex {d n : ℕ} : Convex ℝ (Delta d n) := by
  intro x hx y hy a b ha hb hab i
  rcases hx i with ⟨hx0, hxn, hxm⟩
  rcases hy i with ⟨hy0, hyn, hym⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [hx0, hy0, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a * x i j.succ ≤ a * x i j.castSucc := mul_le_mul_of_nonneg_left (hxm j) ha
    have h2 : b * y i j.succ ≤ b * y i j.castSucc := mul_le_mul_of_nonneg_left (hym j) hb
    linarith

lemma prodVert_zeta_subset_Delta {d n : ℕ} :
    prodVert (fun _ : Fin d => zeta n) ⊆ Delta d n := by
  rintro x ⟨g, rfl⟩ i
  refine ⟨by simp [zeta], by simp only [zeta]; split_ifs <;> norm_num, fun j => ?_⟩
  simp only [zeta]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ((Fin.castSucc_le_succ j).trans h1) h2
  · exact zero_le_one
  · exact le_rfl

lemma concOn_comp_mapT {d n : ℕ} {υ : Fin d → Fin (n + 1) → (Fin (n + 1) → ℝ)}
    (hυ_simplex : ∀ i, AffineIndependent ℝ (υ i))
    (ψ : (Fin d → Fin (n + 1) → ℝ) → ℝ)
    {X : Set (Fin d → Fin (n + 1) → ℝ)} (hX : X ⊆ Delta d n)
    {z : Fin d → Fin (n + 1) → ℝ} (hz : z ∈ Delta d n) :
    concOn X (ψ ∘ mapT υ) z = concOn (mapT υ '' X) ψ (mapT υ z) := by
  simp only [concOn]
  congr 1
  ext y
  constructor
  · rintro ⟨m, w, p, hw, hw1, hp, hsum, rfl⟩
    refine ⟨m, w, fun k => mapT υ (p k), hw, hw1, fun k => ⟨p k, hp k, rfl⟩, ?_, rfl⟩
    dsimp only
    simp_rw [← map_smul, ← map_sum, hsum]
  · rintro ⟨m, w, q, hw, hw1, hq, hsum, rfl⟩
    have hex : ∀ k : Fin m, ∃ p ∈ X, mapT υ p = q k := fun k => hq k
    choose p hp hpeq using hex
    have hpsum_Delta : ∑ k, w k • p k ∈ Delta d n :=
      Delta_convex.sum_mem (fun k _ => hw k) hw1 (fun k _ => hX (hp k))
    have hmap_sum : mapT υ (∑ k, w k • p k) = mapT υ z := by
      rw [map_sum]
      simp_rw [map_smul, hpeq]
      exact hsum
    have hpsum_eq : ∑ k, w k • p k = z := mapT_injOn_Delta hυ_simplex hpsum_Delta hz hmap_sum
    refine ⟨m, w, p, hw, hw1, hp, hpsum_eq, ?_⟩
    congr 1
    ext k
    simp [hpeq k]

lemma zeta_sup {n : ℕ} (j₁ j₂ : Fin (n + 1)) :
    zeta n j₁ ⊔ zeta n j₂ = zeta n (j₁ ⊔ j₂) := by
  ext l
  simp only [Pi.sup_apply, zeta]
  rcases le_total j₁ j₂ with h | h
  · rw [sup_eq_right.mpr h]
    by_cases h1 : l ≤ j₁
    · simp [h1, h1.trans h]
    · by_cases h2 : l ≤ j₂ <;> simp [h1, h2]
  · rw [sup_eq_left.mpr h]
    by_cases h2 : l ≤ j₂
    · simp [h2, h2.trans h]
    · by_cases h1 : l ≤ j₁ <;> simp [h1, h2]

lemma zeta_inf {n : ℕ} (j₁ j₂ : Fin (n + 1)) :
    zeta n j₁ ⊓ zeta n j₂ = zeta n (j₁ ⊓ j₂) := by
  ext l
  simp only [Pi.inf_apply, zeta]
  rcases le_total j₁ j₂ with h | h
  · rw [inf_eq_left.mpr h]
    by_cases h1 : l ≤ j₁
    · simp [h1, h1.trans h]
    · by_cases h2 : l ≤ j₂ <;> simp [h1, h2]
  · rw [inf_eq_right.mpr h]
    by_cases h2 : l ≤ j₂
    · simp [h2, h2.trans h]
    · by_cases h1 : l ≤ j₁ <;> simp [h1, h2]

end Lemma2Aux

theorem solution {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (υ : Fin d → Fin (n + 1) → (Fin (n + 1) → ℝ))
    (hυ_simplex : ∀ i, AffineIndependent ℝ (υ i)) (hυ_chain : ∀ i, Monotone (υ i))
    (hυ_first : ∀ i j, υ i j 0 = υ i 0 0) (ψ : (Fin d → Fin (n + 1) → ℝ) → ℝ)
    (hψ_ext : ConcaveExtendable (prodSimplex υ) (prodVert υ) ψ)
    (hψ_sup : Supermodularity.Monotonicity.SupermodularOn ψ (prodVert υ)) :
    (∀ r ∈ prodSimplex υ, ∃ π : Fin (d * n) → Fin d, IsMovement π ∧ r ∈ stairSimplex υ π) ∧
    ∀ π : Fin (d * n) → Fin d, IsMovement π →
    ∀ w : Fin (d * n + 1) → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      concOn (prodSimplex υ) ψ (∑ k, w k • stairVtx υ π k) = ∑ k, w k * ψ (stairVtx υ π k) := by
  have hp3 := TractableComposite.proposition_3 (d := d) (n := n) hd hn
  have hImg_Delta : Lemma2Aux.mapT υ '' Delta d n = prodSimplex υ := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact Lemma2Aux.mapT_mem_prodSimplex υ hz
    · intro hr
      exact Lemma2Aux.exists_preimage_Delta υ hr
  have hImg_vert : Lemma2Aux.mapT υ '' prodVert (fun _ : Fin d => zeta n) = prodVert υ := by
    ext r
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, Lemma2Aux.mapT_zeta υ g⟩
    · rintro ⟨g, rfl⟩
      exact ⟨fun i => zeta n (g i), ⟨g, rfl⟩, Lemma2Aux.mapT_zeta υ g⟩
  have hmap_stairVtx : ∀ (π : Fin (d * n) → Fin d) (k : ℕ),
      Lemma2Aux.mapT υ (stairVtx (fun _ => zeta n) π k) = stairVtx υ π k :=
    fun π k => Lemma2Aux.mapT_zeta υ (gridPt π k)
  constructor
  · intro r hr
    rcases Lemma2Aux.exists_preimage_Delta υ hr with ⟨z, hz, rfl⟩
    rcases hp3.2.1 z hz with ⟨π, hπ, hz_mem⟩
    refine ⟨π, hπ, ?_⟩
    have hmap_hull : Lemma2Aux.mapT υ '' stairSimplex (fun _ => zeta n) π = stairSimplex υ π := by
      simp only [stairSimplex]
      rw [LinearMap.image_convexHull, ← Set.range_comp]
      congr 1
      ext x
      simp only [Set.mem_range, Function.comp_apply, hmap_stairVtx]
    rw [← hmap_hull]
    exact ⟨z, hz_mem, rfl⟩
  · intro π hπ w hw hw1
    let η : (Fin d → Fin (n + 1) → ℝ) → ℝ := ψ ∘ Lemma2Aux.mapT υ
    have hη_sup : Supermodularity.Monotonicity.SupermodularOn η (prodVert (fun _ : Fin d => zeta n)) := by
      rintro x ⟨g₁, rfl⟩ y ⟨g₂, rfl⟩
      have hsup_z : (fun i => zeta n (g₁ i)) ⊔ (fun i => zeta n (g₂ i)) =
          fun i => zeta n (g₁ i ⊔ g₂ i) := by
        ext i l
        simpa [Pi.sup_apply] using congr_fun (Lemma2Aux.zeta_sup (g₁ i) (g₂ i)) l
      have hinf_z : (fun i => zeta n (g₁ i)) ⊓ (fun i => zeta n (g₂ i)) =
          fun i => zeta n (g₁ i ⊓ g₂ i) := by
        ext i l
        simpa [Pi.inf_apply] using congr_fun (Lemma2Aux.zeta_inf (g₁ i) (g₂ i)) l
      have hmap_sup : Lemma2Aux.mapT υ ((fun i => zeta n (g₁ i)) ⊔ (fun i => zeta n (g₂ i))) =
          (fun i => υ i (g₁ i)) ⊔ (fun i => υ i (g₂ i)) := by
        rw [hsup_z, Lemma2Aux.mapT_zeta]
        ext i l
        simpa [Pi.sup_apply] using congr_fun (Monotone.map_sup (hυ_chain i) (g₁ i) (g₂ i)) l
      have hmap_inf : Lemma2Aux.mapT υ ((fun i => zeta n (g₁ i)) ⊓ (fun i => zeta n (g₂ i))) =
          (fun i => υ i (g₁ i)) ⊓ (fun i => υ i (g₂ i)) := by
        rw [hinf_z, Lemma2Aux.mapT_zeta]
        ext i l
        simpa [Pi.inf_apply] using congr_fun (Monotone.map_inf (hυ_chain i) (g₁ i) (g₂ i)) l
      simp only [η, Function.comp_apply, Lemma2Aux.mapT_zeta, hmap_sup, hmap_inf]
      exact hψ_sup ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
    have hη_ext : ConcaveExtendable (Delta d n) (prodVert (fun _ : Fin d => zeta n)) η := by
      intro z hz
      rw [Lemma2Aux.concOn_comp_mapT hυ_simplex ψ subset_rfl hz, hImg_Delta]
      rw [Lemma2Aux.concOn_comp_mapT hυ_simplex ψ Lemma2Aux.prodVert_zeta_subset_Delta hz, hImg_vert]
      exact hψ_ext (Lemma2Aux.mapT υ z) (Lemma2Aux.mapT_mem_prodSimplex υ hz)
    let z : Fin d → Fin (n + 1) → ℝ := ∑ k : Fin (d * n + 1), w k • stairVtx (fun _ => zeta n) π k
    have hz_Delta : z ∈ Delta d n :=
      Lemma2Aux.Delta_convex.sum_mem (fun k _ => hw k) hw1
        (fun k _ => Lemma2Aux.prodVert_zeta_subset_Delta ⟨gridPt π k, rfl⟩)
    have hmap_z : Lemma2Aux.mapT υ z = ∑ k : Fin (d * n + 1), w k • stairVtx υ π k := by
      simp only [z, map_sum, map_smul, hmap_stairVtx]
    have hconc := hp3.2.2 η hη_sup hη_ext π hπ w hw hw1
    rw [← hmap_z, ← hImg_Delta, ← Lemma2Aux.concOn_comp_mapT hυ_simplex ψ subset_rfl hz_Delta]
    simpa only [η, Function.comp_apply, hmap_stairVtx] using hconc
