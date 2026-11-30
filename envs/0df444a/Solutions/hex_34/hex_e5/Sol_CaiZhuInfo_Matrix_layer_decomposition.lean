-- Prove2me | solution 1 for CaiZhuInfo.Matrix.layer_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:51:05.993683+00:00
-- url     : https://prove2.me/submissions/5d214d51-35e4-4e1f-890f-963e9eeec67c

import Mathlib
import Definitions.hex_75.hex_ed.Def_CaiZhuInfo_Matrix_LayerData

open MeasureTheory
open scoped Classical ENNReal

namespace CZ_LAY
open CaiZhuInfo.Matrix

variable {G : Type} (L : LayerData G)

noncomputable def qn (n : ℕ) : ℝ :=
  if h : n < L.length then mass L.Q (L.point ⟨n, h⟩) else 0

theorem qn_nonneg (n : ℕ) : 0 ≤ qn L n := by
  unfold qn; split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem qn_anti {n k : ℕ} (h : n ≤ k) : qn L k ≤ qn L n := by
  unfold qn
  by_cases hk : k < L.length
  · have hn : n < L.length := lt_of_le_of_lt h hk
    rw [dif_pos hk, dif_pos hn]
    unfold mass
    apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    exact L.decreasing ⟨n, hn⟩ ⟨k, hk⟩ h
  · rw [dif_neg hk]; exact qn_nonneg L n

theorem weight_eq (i : Fin L.length) :
    L.weight i = ((i.val + 1 : ℕ) : ℝ) * (qn L i.val - qn L (i.val + 1)) := by
  unfold LayerData.weight qn
  rw [dif_pos i.isLt]

theorem weight_nonneg (i : Fin L.length) : 0 ≤ L.weight i := by
  rw [weight_eq]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith [qn_anti L (Nat.le_succ i.val)])

theorem sum_mass_point : ∑ i : Fin L.length, mass L.Q (L.point i) = 1 := by
  have h1 : ∑' g, L.Q g = ∑ g ∈ Finset.univ.image L.point, L.Q g := by
    apply tsum_eq_sum
    intro g hg
    by_contra hne
    obtain ⟨i, hi⟩ := (L.covers g).1 hne
    exact hg (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  rw [PMF.tsum_coe, Finset.sum_image (fun a _ b _ h => L.injective h)] at h1
  unfold mass
  rw [← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ _), ← h1]
  rfl

theorem sum_qn : ∑ i ∈ Finset.range L.length, qn L i = 1 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => qn L i), ← sum_mass_point L]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold qn; rw [dif_pos i.isLt]

theorem qn_length : qn L L.length = 0 := by
  unfold qn; rw [dif_neg (lt_irrefl _)]

theorem abel_sum (q : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) * (q i - q (i + 1)) =
      ∑ i ∈ Finset.range n, q i - n * q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast; ring

theorem tele_sum (q : ℕ → ℝ) (k n : ℕ) :
    ∑ i ∈ Finset.range n, (if k ≤ i then q i - q (i + 1) else 0) =
      if k ≤ n then q k - q n else 0 := by
  induction n with
  | zero =>
    by_cases hk : k = 0
    · subst hk; simp
    · simp; intro h; omega
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : k ≤ n
    · rw [if_pos h1, if_pos h1, if_pos (by omega)]; ring
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : k = n + 1
      · rw [if_pos (by omega)]; subst h2; ring
      · rw [if_neg (by omega)]; ring

theorem sum_weight : ∑ i, L.weight i = 1 := by
  have := abel_sum (qn L) L.length
  rw [qn_length, mul_zero, sub_zero, sum_qn] at this
  rw [← this, ← Fin.sum_univ_eq_sum_range (fun i => ((i + 1 : ℕ) : ℝ) * (qn L i - qn L (i + 1)))]
  exact Finset.sum_congr rfl fun i _ => weight_eq L i

theorem mem_layer_point (i k : Fin L.length) : L.point k ∈ L.layer i ↔ k ≤ i := by
  unfold LayerData.layer
  constructor
  · intro h
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 h
    rw [L.injective hjk] at hj
    simpa using hj
  · intro h
    exact Finset.mem_image.2 ⟨k, by simpa using h, rfl⟩

theorem weight_layerMass_point (i k : Fin L.length) :
    L.weight i * L.layerMass i (L.point k) =
      if k.val ≤ i.val then qn L i.val - qn L (i.val + 1) else 0 := by
  unfold LayerData.layerMass
  rw [weight_eq]
  by_cases h : k ≤ i
  · rw [if_pos ((mem_layer_point L i k).2 h), if_pos (Fin.le_def.1 h)]
    have : ((i.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [if_neg (fun h' => h ((mem_layer_point L i k).1 h')), if_neg (fun h' => h (Fin.le_def.2 h'))]
    ring

theorem mass_point_eq (k : Fin L.length) :
    mass L.Q (L.point k) = ∑ i, L.weight i * L.layerMass i (L.point k) := by
  simp_rw [weight_layerMass_point]
  rw [Fin.sum_univ_eq_sum_range (fun i => if k.val ≤ i then qn L i - qn L (i + 1) else 0),
    tele_sum, if_pos k.isLt.le, qn_length, sub_zero]
  unfold qn; rw [dif_pos k.isLt]

theorem decomposition :
    (∀ i, 0 ≤ L.weight i) ∧ (∑ i, L.weight i) = 1 ∧
    ∀ g, mass L.Q g = ∑ i, L.weight i * L.layerMass i g := by
  refine ⟨weight_nonneg L, sum_weight L, fun g => ?_⟩
  by_cases hg : ∃ k, L.point k = g
  · obtain ⟨k, rfl⟩ := hg
    exact mass_point_eq L k
  · have h0 : L.Q g = 0 := by
      by_contra h; exact hg ((L.covers g).1 h)
    have hm : mass L.Q g = 0 := by unfold mass; rw [h0]; rfl
    rw [hm]
    symm
    apply Finset.sum_eq_zero
    intro i _
    unfold LayerData.layerMass
    rw [if_neg, mul_zero]
    intro hmem
    unfold LayerData.layer at hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hmem
    exact hg ⟨j, hj⟩

end CZ_LAY

open CaiZhuInfo.Matrix in
theorem solution {G : Type} [Group G] (L : LayerData G) :
    (∀ i, 0 ≤ L.weight i) ∧ (∑ i, L.weight i) = 1 ∧
    ∀ g, mass L.Q g = ∑ i, L.weight i * L.layerMass i g :=
  CZ_LAY.decomposition L
