-- Prove2me | solution 1 for IntrinsicCutCost.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:32:00.461946+00:00
-- url     : https://prove2.me/submissions/109e9bef-bc15-4495-8772-218e35f01d97

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer

set_option linter.unusedSimpArgs false

open IntrinsicCutCost
open Matrix

/-- Lemma C.2 (clique blow-up). -/
theorem solution {W Vh : Type} [Fintype W] [DecidableEq W] [Fintype Vh] [DecidableEq Vh]
    (E : SimpleGraph W) (h : ℝ) (hh : 0 < h)
    (hE : ∀ X : Finset W, h * min (X.card : ℝ) ((Finset.univ \ X).card : ℝ) ≤ edgeBdryCard E X)
    (B : W → Finset Vh) (hBne : ∀ v, (B v).Nonempty) (hB4 : ∀ v, (B v).card ≤ 4)
    (hBdisj : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (hBcov : ∀ x, ∃ v, x ∈ B v)
    (H : SimpleGraph Vh) (hclique : ∀ v, ∀ x ∈ B v, ∀ y ∈ B v, x ≠ y → H.Adj x y)
    (hedge : ∀ v w, E.Adj v w → ∀ x ∈ B v, ∀ y ∈ B w, H.Adj x y) :
    ∀ A : Finset Vh, 0 < A.card → (A.card : ℝ) ≤ (Fintype.card Vh : ℝ) / 2 →
      h / (4 + 2 * h) * A.card ≤ edgeBdryCard H A := by
  intro A hA0 hAhalf
  classical
  obtain ⟨a0, _⟩ := Finset.card_pos.mp hA0
  have : Nonempty Vh := ⟨a0⟩
  choose blk hblk using hBcov
  have blk_unique : ∀ x v, x ∈ B v → blk x = v := by
    intro x v hx
    by_contra hne
    exact Finset.disjoint_left.mp (hBdisj _ _ hne) (hblk x) hx
  set Y : Finset W := Finset.univ.filter (fun v => B v ⊆ A) with hY
  have hout : ∀ w, w ∉ Y → ∃ y ∈ B w, y ∉ A := by
    intro w hw
    have hw' : ¬ B w ⊆ A := by simpa [hY] using hw
    rw [Finset.not_subset] at hw'
    exact hw'
  choose! yo hyoB hyoA using hout
  choose xo hxo using hBne
  -- the two boundary sets
  set EB : Finset (W × W) :=
    Finset.univ.filter (fun e : W × W => e.1 ∈ Y ∧ e.2 ∉ Y ∧ E.Adj e.1 e.2) with hEBdef
  set HB : Finset (Vh × Vh) :=
    Finset.univ.filter (fun e : Vh × Vh => e.1 ∈ A ∧ e.2 ∉ A ∧ H.Adj e.1 e.2) with hHBdef
  have hEB : edgeBdryCard E Y = EB.card := by
    unfold edgeBdryCard; rw [hEBdef]
  have hHB : edgeBdryCard H A = HB.card := by
    unfold edgeBdryCard; rw [hHBdef]
  set AP : Finset Vh := A.filter (fun x => ¬ (B (blk x) ⊆ A)) with hAP
  set AY : Finset Vh := A.filter (fun x => B (blk x) ⊆ A) with hAY
  -- injections into the H-boundary
  have key : EB.card + AP.card ≤ HB.card := by
    have hinj1 : Set.InjOn (fun e : W × W => (xo e.1, yo e.2)) (EB : Set (W × W)) := by
      intro e he e' he' heq
      simp only [Prod.mk.injEq] at heq
      have he2 : e.2 ∉ Y := by
        simp only [hEBdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
        exact he.2.1
      have he2' : e'.2 ∉ Y := by
        simp only [hEBdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he'
        exact he'.2.1
      have h1 : e.1 = e'.1 := by
        have a1 := blk_unique _ _ (hxo e.1)
        have a2 := blk_unique _ _ (hxo e'.1)
        rw [heq.1] at a1
        exact a1.symm.trans a2
      have h2 : e.2 = e'.2 := by
        have a1 := blk_unique _ _ (hyoB e.2 he2)
        have a2 := blk_unique _ _ (hyoB e'.2 he2')
        rw [heq.2] at a1
        exact a1.symm.trans a2
      exact Prod.ext h1 h2
    have hinj2 : Set.InjOn (fun x : Vh => (x, yo (blk x))) (AP : Set Vh) := by
      intro x _ x' _ heq
      simp only [Prod.mk.injEq] at heq
      exact heq.1
    have hdisj : Disjoint (EB.image (fun e : W × W => (xo e.1, yo e.2)))
        (AP.image (fun x : Vh => (x, yo (blk x)))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      obtain ⟨e, he, rfl⟩ := hp1
      obtain ⟨x, hx, hxe⟩ := hp2
      simp only [Prod.mk.injEq] at hxe
      simp only [hEBdef, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [hAP, Finset.mem_filter] at hx
      have hbx : blk x ∉ Y := by simpa [hY] using hx.2
      have hbx1 : blk x = e.1 := by rw [hxe.1]; exact blk_unique _ _ (hxo e.1)
      have hbx2 : blk x = e.2 := by
        have b3 : blk (yo (blk x)) = blk x := blk_unique _ _ (hyoB (blk x) hbx)
        rw [hxe.2, blk_unique _ _ (hyoB e.2 he.2.1)] at b3
        exact b3.symm
      have h12 : e.2 = e.1 := hbx2.symm.trans hbx1
      exact he.2.1 (by rw [h12]; exact he.1)
    rw [← Finset.card_image_of_injOn hinj1, ← Finset.card_image_of_injOn hinj2,
      ← Finset.card_union_of_disjoint hdisj]
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_union] at hp
    rw [hHBdef, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hp with hp | hp
    · rw [Finset.mem_image] at hp
      obtain ⟨e, he, rfl⟩ := hp
      simp only [hEBdef, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hv : B e.1 ⊆ A := by simpa [hY] using he.1
      exact ⟨hv (hxo e.1), hyoA e.2 he.2.1, hedge e.1 e.2 he.2.2 _ (hxo e.1) _ (hyoB e.2 he.2.1)⟩
    · rw [Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      simp only [hAP, Finset.mem_filter] at hx
      have hbx : blk x ∉ Y := by simpa [hY] using hx.2
      refine ⟨hx.1, hyoA _ hbx, ?_⟩
      apply hclique (blk x) x (hblk x) _ (hyoB _ hbx)
      intro hxy
      exact hyoA _ hbx (hxy ▸ hx.1)
  -- cardinality bounds
  have hAsplit : AY.card + AP.card = A.card := by
    rw [hAY, hAP]; exact Finset.card_filter_add_card_filter_not _
  have hAY4 : AY.card ≤ 4 * Y.card := by
    have hsub : AY ⊆ Y.biUnion B := by
      intro x hx
      simp only [hAY, Finset.mem_filter] at hx
      rw [Finset.mem_biUnion]
      exact ⟨blk x, by simp [hY, hx.2], hblk x⟩
    calc AY.card ≤ (Y.biUnion B).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ Y, (B v).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Y, 4 := Finset.sum_le_sum fun v _ => hB4 v
      _ = 4 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hAc4 : (Finset.univ \ A).card ≤ 4 * (Finset.univ \ Y).card := by
    have hsub : Finset.univ \ A ⊆ (Finset.univ \ Y).biUnion B := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_biUnion]
      refine ⟨blk x, ?_, hblk x⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hxY
      have : B (blk x) ⊆ A := by simpa [hY] using hxY
      exact hx.2 (this (hblk x))
    calc (Finset.univ \ A).card ≤ ((Finset.univ \ Y).biUnion B).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ Finset.univ \ Y, (B v).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Finset.univ \ Y, 4 := Finset.sum_le_sum fun v _ => hB4 v
      _ = 4 * (Finset.univ \ Y).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hAcomp : A.card + (Finset.univ \ A).card = Fintype.card Vh := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
    have := Finset.card_le_univ A
    omega
  have hAle : (A.card : ℝ) ≤ (Finset.univ \ A).card := by
    have h1 : (A.card : ℝ) + (Finset.univ \ A).card = Fintype.card Vh := by exact_mod_cast hAcomp
    linarith
  -- constants
  set c := h / (4 + 2 * h) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc4 : 4 * c ≤ h := by
    rw [hcdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hc1 : c ≤ 1 := by
    rw [hcdef, div_le_one (by positivity)]
    linarith
  have hEY := hE Y
  rw [hEB] at hEY
  rw [hHB]
  have hkey : (EB.card : ℝ) + AP.card ≤ HB.card := by exact_mod_cast key
  have hAsplitR : (AY.card : ℝ) + AP.card = A.card := by exact_mod_cast hAsplit
  have hAY4R : (AY.card : ℝ) ≤ 4 * Y.card := by exact_mod_cast hAY4
  have hAc4R : ((Finset.univ \ A).card : ℝ) ≤ 4 * (Finset.univ \ Y).card := by exact_mod_cast hAc4
  rcases le_total (Y.card : ℝ) ((Finset.univ \ Y).card : ℝ) with hmin | hmin
  · rw [min_eq_left hmin] at hEY
    have t1 : c * AY.card ≤ c * (4 * Y.card) := mul_le_mul_of_nonneg_left hAY4R hc0
    have t2 : c * (4 * Y.card) ≤ h * Y.card := by
      have : (0 : ℝ) ≤ Y.card := by positivity
      nlinarith
    have t3 : c * AP.card ≤ AP.card := by
      have : (0 : ℝ) ≤ AP.card := by positivity
      nlinarith
    calc c * A.card = c * AY.card + c * AP.card := by rw [← hAsplitR]; ring
      _ ≤ h * Y.card + AP.card := by linarith
      _ ≤ EB.card + AP.card := by linarith
      _ ≤ HB.card := hkey
  · rw [min_eq_right hmin] at hEY
    have t1 : c * A.card ≤ c * (Finset.univ \ A).card := mul_le_mul_of_nonneg_left hAle hc0
    have t2 : c * (Finset.univ \ A).card ≤ c * (4 * (Finset.univ \ Y).card) :=
      mul_le_mul_of_nonneg_left hAc4R hc0
    have t3 : c * (4 * (Finset.univ \ Y).card) ≤ h * (Finset.univ \ Y).card := by
      have : (0 : ℝ) ≤ (Finset.univ \ Y).card := by positivity
      nlinarith
    have t4 : (EB.card : ℝ) ≤ HB.card := by
      have : (0 : ℝ) ≤ AP.card := by positivity
      linarith
    linarith
