-- Prove2me | solution 1 for IntrinsicCutCost.theorem_D_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:53:36.391972+00:00
-- url     : https://prove2.me/submissions/08f75020-1279-4220-a3fd-972b21426be0

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_ed.hex_d5.Def_IntrinsicCutCost_Separator
import Theorems.hex_3c.hex_d6.Thm_IntrinsicCutCost_theorem_3_5

open IntrinsicCutCost
open Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section Sep

variable {V : Type} [Fintype V] [DecidableEq V]

lemma d3_mem_edgeBoundary (G : SimpleGraph V) (L : Finset V) (e : Sym2 V) :
    e ∈ edgeBoundary G L ↔ e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ L ∧ v ∉ L := by
  classical
  unfold edgeBoundary
  rw [Finset.mem_filter]
  simp

lemma d3_boundary_step (G : SimpleGraph V) (W W' X B : Finset V) (hW' : W' ⊆ W)
    (hcov : ∀ v ∈ W, v ∉ W' → v ∈ X ∨ v ∈ B) (hnoadj : ∀ a ∈ W', ∀ b ∈ B, ¬ G.Adj a b) :
    (edgeBoundary G W').card ≤ (edgeBoundary G W).card + X.card * maxDeg G := by
  classical
  have hsub : edgeBoundary G W' ⊆ edgeBoundary G W ∪ X.biUnion (fun x => G.incidenceFinset x) := by
    intro e he
    rw [d3_mem_edgeBoundary] at he
    obtain ⟨heG, u, v, rfl, hu, hv⟩ := he
    by_cases hvW : v ∈ W
    · rcases hcov v hvW hv with hX | hB
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨v, hX, ?_⟩
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨heG, Sym2.mem_mk_right u v⟩
      · exact absurd ((SimpleGraph.mem_edgeSet G).mp heG) (hnoadj u hu v hB)
    · apply Finset.mem_union_left
      rw [d3_mem_edgeBoundary]
      exact ⟨heG, u, v, rfl, hW' hu, hvW⟩
  calc (edgeBoundary G W').card
      ≤ (edgeBoundary G W ∪ X.biUnion (fun x => G.incidenceFinset x)).card := Finset.card_le_card hsub
    _ ≤ (edgeBoundary G W).card + (X.biUnion (fun x => G.incidenceFinset x)).card :=
        Finset.card_union_le _ _
    _ ≤ (edgeBoundary G W).card + X.card * maxDeg G := by
        apply Nat.add_le_add_left
        calc (X.biUnion (fun x => G.incidenceFinset x)).card
            ≤ ∑ x ∈ X, (G.incidenceFinset x).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ X, maxDeg G := by
              apply Finset.sum_le_sum
              intro x _
              rw [SimpleGraph.card_incidenceFinset_eq_degree]
              unfold maxDeg
              convert G.degree_le_maxDegree x
          _ = X.card * maxDeg G := by rw [Finset.sum_const, smul_eq_mul]

lemma d3_boundary_univ (G : SimpleGraph V) : edgeBoundary G Finset.univ = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  rw [d3_mem_edgeBoundary] at he
  obtain ⟨_, u, v, _, _, hv⟩ := he
  exact hv (Finset.mem_univ v)

/-- The iteration of weighted separators. -/
lemma d3_iter (G : SimpleGraph V) (s : ℝ) (hs : HasWeightedSeparators G s) (wt : V → ℝ)
    (hwt0 : ∀ v, 0 ≤ wt v) (hwt1 : ∀ v, wt v ≤ 1) (lo hi : ℝ) (hlohi : hi - s ≥ 2 * lo)
    (N : ℝ) (hN : ∑ v, wt v = N) (hNhi : hi < N) :
    ∀ k : ℕ, ∃ W : Finset V, ((edgeBoundary G W).card : ℝ) ≤ (maxDeg G : ℝ) * k * s ∧
      ((lo < ∑ v ∈ W, wt v ∧ ∑ v ∈ W, wt v ≤ hi) ∨
        (hi < ∑ v ∈ W, wt v ∧ ∑ v ∈ W, wt v ≤ (2 / 3 : ℝ) ^ k * N)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨Finset.univ, ?_, Or.inr ⟨by rw [hN]; exact hNhi, by rw [hN]; simp⟩⟩
    rw [d3_boundary_univ]
    simp
  | succ k ih =>
    obtain ⟨W, hb, hcase⟩ := ih
    have hmd : (0 : ℝ) ≤ maxDeg G := Nat.cast_nonneg _
    rcases hcase with hdone | ⟨hgt, hle⟩
    · refine ⟨W, ?_, Or.inl hdone⟩
      have hs0 : 0 ≤ s := by
        obtain ⟨X, -, hX, -⟩ := hs Finset.univ wt hwt0
        exact le_trans (Nat.cast_nonneg _) hX
      calc ((edgeBoundary G W).card : ℝ) ≤ (maxDeg G : ℝ) * k * s := hb
        _ ≤ (maxDeg G : ℝ) * (k + 1 : ℕ) * s := by
            apply mul_le_mul_of_nonneg_right _ hs0
            apply mul_le_mul_of_nonneg_left _ hmd
            push_cast; linarith
    · obtain ⟨X, hXW, hXs, A, B, hAB, hdisj, hnoadj, hA, hB⟩ := hs W wt hwt0
      have hsplit : ∑ v ∈ A, wt v + ∑ v ∈ B, wt v + ∑ v ∈ X, wt v = ∑ v ∈ W, wt v := by
        rw [← Finset.sum_union hdisj, hAB, Finset.sum_sdiff hXW]
      have hXle : ∑ v ∈ X, wt v ≤ s := by
        calc ∑ v ∈ X, wt v ≤ ∑ _v ∈ X, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hwt1 v)
          _ = X.card := by simp
          _ ≤ s := hXs
      -- the heavier side
      have hpick : ∃ W' : Finset V, (W' = A ∨ W' = B) ∧
          (∑ v ∈ W, wt v - s) / 2 ≤ ∑ v ∈ W', wt v ∧
          ∑ v ∈ W', wt v ≤ (2 / 3 : ℝ) * ∑ v ∈ W, wt v := by
        by_cases hAB' : ∑ v ∈ B, wt v ≤ ∑ v ∈ A, wt v
        · exact ⟨A, Or.inl rfl, by linarith, hA⟩
        · exact ⟨B, Or.inr rfl, by linarith, hB⟩
      obtain ⟨W', hW'AB, hlow, hup⟩ := hpick
      have hW'sub : W' ⊆ W := by
        intro v hv
        have : v ∈ A ∪ B := by rcases hW'AB with rfl | rfl <;> simp [hv]
        rw [hAB] at this
        exact (Finset.mem_sdiff.mp this).1
      have hbd : (edgeBoundary G W').card ≤ (edgeBoundary G W).card + X.card * maxDeg G := by
        rcases hW'AB with rfl | rfl
        · apply d3_boundary_step G W W' X B hW'sub _ hnoadj
          intro v hv hvA
          by_cases hvX : v ∈ X
          · exact Or.inl hvX
          · have : v ∈ W \ X := Finset.mem_sdiff.mpr ⟨hv, hvX⟩
            rw [← hAB, Finset.mem_union] at this
            rcases this with h | h
            · exact absurd h hvA
            · exact Or.inr h
        · apply d3_boundary_step G W W' X A hW'sub _ (fun b hb a ha h => hnoadj a ha b hb h.symm)
          intro v hv hvB
          by_cases hvX : v ∈ X
          · exact Or.inl hvX
          · have : v ∈ W \ X := Finset.mem_sdiff.mpr ⟨hv, hvX⟩
            rw [← hAB, Finset.mem_union] at this
            rcases this with h | h
            · exact Or.inr h
            · exact absurd h hvB
      have hbd' : ((edgeBoundary G W').card : ℝ) ≤ (maxDeg G : ℝ) * (k + 1 : ℕ) * s := by
        have h1 : ((edgeBoundary G W').card : ℝ) ≤ (edgeBoundary G W).card + X.card * maxDeg G := by
          exact_mod_cast hbd
        have h2 : (X.card : ℝ) * maxDeg G ≤ s * maxDeg G := mul_le_mul_of_nonneg_right hXs hmd
        push_cast
        nlinarith
      refine ⟨W', hbd', ?_⟩
      by_cases hfin : ∑ v ∈ W', wt v ≤ hi
      · left
        refine ⟨?_, hfin⟩
        linarith
      · right
        push Not at hfin
        refine ⟨hfin, ?_⟩
        calc ∑ v ∈ W', wt v ≤ (2 / 3 : ℝ) * ∑ v ∈ W, wt v := hup
          _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ k * N) := by linarith
          _ = (2 / 3 : ℝ) ^ (k + 1) * N := by ring

end Sep

lemma d3_weight {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (pos : D ↪ V) (W : Finset V) :
    ∑ v ∈ W, (if ∃ q, pos q = v then (1 : ℝ) else 0) = ((dataIn pos W).card : ℝ) := by
  classical
  rw [Finset.sum_boole]
  congr 1
  have : (dataIn pos W).map pos = W.filter (fun v => ∃ q, pos q = v) := by
    ext v
    simp only [Finset.mem_map, dataIn, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨hq, q, rfl⟩
    · rintro ⟨hv, q, rfl⟩; exact ⟨q, hv, rfl⟩
  rw [← this, Finset.card_map]

lemma d3_pow_le (η : ℝ) (hη : 0 < η) : (2 / 3 : ℝ) ^ Keta η ≤ η / 2 := by
  have hK : Real.logb (3 / 2) (2 / η) ≤ (Keta η : ℝ) := Nat.le_ceil _
  have h1 : (2 / η : ℝ) ≤ (3 / 2 : ℝ) ^ Keta η := by
    rw [← Real.rpow_natCast]
    calc (2 / η : ℝ) = (3 / 2 : ℝ) ^ (Real.logb (3 / 2) (2 / η)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (3 / 2 : ℝ) ^ ((Keta η : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK
  have h2 : (2 / 3 : ℝ) ^ Keta η = ((3 / 2 : ℝ) ^ Keta η)⁻¹ := by
    rw [← inv_pow]; norm_num
  rw [h2]
  calc ((3 / 2 : ℝ) ^ Keta η)⁻¹ ≤ (2 / η)⁻¹ := inv_anti₀ (by positivity) h1
    _ = η / 2 := by rw [inv_div]

lemma d3_keta_pos (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) : 1 ≤ Keta η := by
  unfold Keta
  rw [Nat.one_le_ceil_iff]
  apply Real.logb_pos (by norm_num)
  rw [lt_div_iff₀ hη]
  linarith

theorem solution {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (α η : ℝ) (hp : HasParams C.space α η)
    (G : SimpleGraph V) (pos : D ↪ V) (hΔ : 0 < maxDeg G) (s : ℝ)
    (hs : HasWeightedSeparators G s) (hs0 : 0 < s) (hsη : s ≤ η * Fintype.card D / 4)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    α * η / (16 * Keta η) * (Fintype.card D / (maxDeg G * s)) ≤ (c.depth : ℝ) := by
  classical
  obtain ⟨hα, hη, hη1, hpar⟩ := hp
  set n : ℝ := (Fintype.card D : ℝ) with hn
  have hnpos : 0 < n := by
    have : 0 < η * n / 4 := lt_of_lt_of_le hs0 hsη
    have : 0 < η * n := by linarith
    exact pos_of_mul_pos_right this hη.le
  set wt : V → ℝ := fun v => if ∃ q, pos q = v then 1 else 0 with hwt
  have hwt0 : ∀ v, 0 ≤ wt v := fun v => by simp only [hwt]; split_ifs <;> norm_num
  have hwt1 : ∀ v, wt v ≤ 1 := fun v => by simp only [hwt]; split_ifs <;> norm_num
  have hwW : ∀ W : Finset V, ∑ v ∈ W, wt v = ((dataIn pos W).card : ℝ) := fun W => d3_weight pos W
  have hN : ∑ v, wt v = n := by
    rw [hwW]
    congr 1
    have : dataIn pos Finset.univ = Finset.univ := by
      ext q; simp [dataIn]
    rw [this, Finset.card_univ]
  have hK1 := d3_keta_pos η hη hη1
  obtain ⟨W, hbW, hcase⟩ := d3_iter G s hs wt hwt0 hwt1 (η * n / 8) (η * n / 2) (by linarith) n hN
    (by nlinarith) (Keta η)
  have hcase1 : η * n / 8 < ((dataIn pos W).card : ℝ) ∧ ((dataIn pos W).card : ℝ) ≤ η * n / 2 := by
    rcases hcase with h | ⟨h1, h2⟩
    · rw [hwW] at h; exact h
    · exfalso
      have := d3_pow_le η hη
      have : (2 / 3 : ℝ) ^ Keta η * n ≤ η / 2 * n := mul_le_mul_of_nonneg_right this hnpos.le
      linarith
  obtain ⟨hlo, hhi⟩ := hcase1
  have hchi := hpar (dataIn pos W) hlo hhi
  have hchipos : 0 < (chi C.space (dataIn pos W : Set D) : ℝ) := by
    have : 0 < α * ((dataIn pos W).card : ℝ) := by
      apply mul_pos hα; linarith [mul_pos hη hnpos]
    linarith
  obtain ⟨h35a, h35b, h35c⟩ := theorem_3_5 G pos C hC hI c hex
  have hbpos : 0 < (edgeBoundary G W).card := by
    by_contra h0
    push Not at h0
    have hempty : edgeBoundary G W = ∅ := Finset.card_eq_zero.mp (by omega)
    have := h35c W hempty
    rw [this] at hchipos
    simp at hchipos
  have hbposR : (0 : ℝ) < (edgeBoundary G W).card := by exact_mod_cast hbpos
  have hkap : (chi C.space (dataIn pos W : Set D) : ℝ) / (edgeBoundary G W).card ≤
      kappa G pos C.space := by
    unfold kappa
    exact le_ciSup (f := fun L : {L : Finset V // 0 < (edgeBoundary G L).card} =>
      (chi C.space (dataIn pos L.1 : Set D) : ℝ) / ((edgeBoundary G L.1).card : ℝ))
      (Finite.bddAbove_range _) ⟨W, hbpos⟩
  have hchile : (chi C.space (dataIn pos W : Set D) : ℝ) ≤
      2 * (c.depth : ℝ) * (edgeBoundary G W).card := by
    have := (div_le_iff₀ hbposR).mp (hkap.trans (by linarith : kappa G pos C.space ≤ 2 * c.depth))
    linarith
  have hmd : (0 : ℝ) < maxDeg G := by exact_mod_cast hΔ
  have hKR : (1 : ℝ) ≤ Keta η := by exact_mod_cast hK1
  have hdepth0 : (0 : ℝ) ≤ c.depth := Nat.cast_nonneg _
  -- α η n / 8 < 2 depth maxDeg K s
  have hmain : α * η * n / 8 < 2 * (c.depth : ℝ) * ((maxDeg G : ℝ) * (Keta η : ℝ) * s) := by
    have h1 : α * η * n / 8 < (chi C.space (dataIn pos W : Set D) : ℝ) := by
      have : α * (η * n / 8) < α * ((dataIn pos W).card : ℝ) := mul_lt_mul_of_pos_left hlo hα
      linarith
    have h2 : 2 * (c.depth : ℝ) * (edgeBoundary G W).card ≤
        2 * (c.depth : ℝ) * ((maxDeg G : ℝ) * (Keta η : ℝ) * s) := by
      apply mul_le_mul_of_nonneg_left hbW
      positivity
    linarith
  have hden : 0 < 16 * (Keta η : ℝ) * ((maxDeg G : ℝ) * s) := by positivity
  rw [show α * η / (16 * Keta η) * (n / (maxDeg G * s)) =
      (α * η * n) / (16 * (Keta η : ℝ) * ((maxDeg G : ℝ) * s)) by field_simp]
  rw [div_le_iff₀ hden]
  nlinarith
