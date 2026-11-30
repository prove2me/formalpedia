-- Prove2me | solution 1 for TriFreeEst247.Main.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:16.864205+00:00
-- url     : https://prove2.me/submissions/e6f39fad-9f54-4731-a3fb-f5faa850dfaa

import Mathlib
import Theorems.hex_ad.hex_99.Thm_TriFreeEst247_Main_lemma_3_3
import Theorems.hex_a5.hex_9f.Thm_TriFreeEst247_Main_lemma_3_9
import Theorems.hex_ad.hex_31.Thm_TriFreeEst247_Aux_compression

open TriFreeEst247.Main

namespace FC24

lemma card_label (lam η : ℝ) :
    Fintype.card (Label lam η) = colorCount η * (2 ^ sampleCount lam η) ^ colorCount η := by
  simp [Label, Fintype.card_prod]

lemma log_card (lam η : ℝ) (hlam : 0 ≤ lam) (hη : 0 < η) (hη1 : η < 1 / 10) :
    Real.log (Fintype.card (Label lam η) : ℝ) ≤ 9 * (1 + lam) ^ 2 * η⁻¹ ^ 3 := by
  set L := colorCount η with hLdef
  set t := sampleCount lam η with htdef
  have hi : 1 ≤ η⁻¹ := by rw [le_inv_comm₀ one_pos hη]; linarith
  have hL1 : (L : ℝ) ≤ 3 * η⁻¹ := by
    have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 / η by positivity)
    rw [hLdef, colorCount, div_eq_mul_inv]; rw [div_eq_mul_inv] at this; linarith
  have hLpos : 0 < L := by
    rw [hLdef, colorCount]; exact Nat.ceil_pos.2 (by positivity)
  have hq : 1 ≤ (1 + lam) ^ 2 / η ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith
  have ht1 : (t : ℝ) ≤ 2 * (1 + lam) ^ 2 * η⁻¹ ^ 2 := by
    have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (1 + lam) ^ 2 / η ^ 2 by positivity)
    rw [htdef, sampleCount]
    have e : (1 + lam) ^ 2 / η ^ 2 = (1 + lam) ^ 2 * η⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    rw [e] at this hq; rw [e]; linarith
  rw [card_label]
  push_cast
  rw [Real.log_mul (by exact_mod_cast hLpos.ne') (by positivity), Real.log_pow, Real.log_pow]
  have hlogL : Real.log (L : ℝ) ≤ L := (Real.log_le_sub_one_of_pos (by exact_mod_cast hLpos)).trans (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : 1 ≤ (1 + lam) ^ 2 := by nlinarith
  have hb : (L : ℝ) * ((t : ℝ) * Real.log 2) ≤ (3 * η⁻¹) * (2 * (1 + lam) ^ 2 * η⁻¹ ^ 2) := by
    have h0 : (t : ℝ) * Real.log 2 ≤ 2 * (1 + lam) ^ 2 * η⁻¹ ^ 2 := by
      calc (t : ℝ) * Real.log 2 ≤ t * 1 := by gcongr
        _ ≤ _ := by linarith
    have : 0 ≤ (t : ℝ) * Real.log 2 := by positivity
    calc (L : ℝ) * ((t : ℝ) * Real.log 2) ≤ (3 * η⁻¹) * ((t : ℝ) * Real.log 2) := by gcongr
      _ ≤ _ := by gcongr
  have hc : (L : ℝ) ≤ 3 * (1 + lam) ^ 2 * η⁻¹ ^ 3 := by
    have : η⁻¹ ≤ η⁻¹ ^ 3 := by
      calc η⁻¹ = η⁻¹ ^ 1 := (pow_one _).symm
        _ ≤ η⁻¹ ^ 3 := pow_le_pow_right₀ hi (by norm_num)
    have h3 : 0 ≤ η⁻¹ ^ 3 := by positivity
    nlinarith
  have : (3 * η⁻¹) * (2 * (1 + lam) ^ 2 * η⁻¹ ^ 2) = 6 * (1 + lam) ^ 2 * η⁻¹ ^ 3 := by ring
  linarith

lemma balanced_mod {n L : ℕ} (hL : 0 < L) :
    balanced (fun x : Fin n => (⟨x.val % L, Nat.mod_lt _ hL⟩ : Fin L)) := by
  classical
  have key : ∀ a : Fin L, (Finset.univ.filter
      (fun x : Fin n => (⟨x.val % L, Nat.mod_lt _ hL⟩ : Fin L) = a)).card =
      n / L + if a.val % L < n % L then 1 else 0 := by
    intro a
    rw [← Nat.count_modEq_card (r := L) (b := n) hL a.val, Nat.count_eq_card_filter_range]
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    congr 1
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Function.Embedding.coeFn_mk, Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt a.isLt]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.isLt, hx⟩
    · rintro ⟨hk, hx⟩; exact ⟨⟨k, hk⟩, hx, rfl⟩
  intro a b
  rw [key a, key b]
  split_ifs <;> omega

lemma scoreOpt_isLeast {n : ℕ} (G : Graph n) (lam : ℝ) :
    ∃ D, D ⊆ edges G ∧ score G lam D = scoreOpt G lam ∧
      ∀ D', D' ⊆ edges G → scoreOpt G lam ≤ score G lam D' := by
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image (edges G).powerset (score G lam)
    ⟨∅, Finset.empty_mem_powerset _⟩
  have hl : IsLeast {r : ℝ | ∃ D : EdgeSet n, D ⊆ edges G ∧ r = score G lam D} (score G lam D) := by
    refine ⟨⟨D, Finset.mem_powerset.1 hD, rfl⟩, ?_⟩
    rintro r ⟨D', hD', rfl⟩
    exact hmin D' (Finset.mem_powerset.2 hD')
  have he : scoreOpt G lam = score G lam D := hl.csInf_eq
  refine ⟨D, Finset.mem_powerset.1 hD, he.symm, fun D' hD' => ?_⟩
  rw [he]; exact hmin D' (Finset.mem_powerset.2 hD')

lemma cspOpt_spec {n : ℕ} {A : Type} [Fintype A] [Nonempty A] (Q : CSP n A) :
    (∃ σ, cspValue Q σ = cspOpt Q) ∧ ∀ σ, cspValue Q σ ≤ cspOpt Q := by
  classical
  obtain ⟨σ0, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → A)) (cspValue Q)
    ⟨Classical.arbitrary _, Finset.mem_univ _⟩
  have hg : IsGreatest (Set.range (cspValue Q)) (cspValue Q σ0) :=
    ⟨⟨σ0, rfl⟩, by rintro r ⟨σ, rfl⟩; exact hmax σ (Finset.mem_univ _)⟩
  have he : cspOpt Q = cspValue Q σ0 := hg.csSup_eq
  exact ⟨⟨σ0, he.symm⟩, fun σ => by rw [he]; exact hmax σ (Finset.mem_univ _)⟩

end FC24

open FC24 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ lam η : ℝ, 0 ≤ lam → 0 < η → η < 1 / 10 →
      Real.log (Fintype.card (Label lam η) : ℝ) ≤ C * (1 + lam)^2 * η⁻¹^3 ∧
      ∃ rule : ℕ → Bool → Bool → Bool → Label lam η → Label lam η → Label lam η → ℝ,
        ∀ n, 3 ≤ n → ∀ G : Graph n,
          isDense (graphCSP G lam η) ∧
          (scoreOpt G lam ≤ (1 + lam) * (1 - cspOpt (graphCSP G lam η)) ∧
            (1 + lam) * (1 - cspOpt (graphCSP G lam η)) ≤ scoreOpt G lam + η) ∧
          ∀ x y z, distinct3 x y z →
            graphCSP G lam η x y z =
              rule n (graphOracle G (x,y)) (graphOracle G (y,z)) (graphOracle G (z,x)) := by
  refine ⟨9, by norm_num, fun lam η hlam hη hη1 => ⟨log_card lam η hlam hη hη1,
    fun n => localRule lam η n, fun n hn G => ?_⟩⟩
  have hLpos : 0 < colorCount η := by
    rw [colorCount]; exact Nat.ceil_pos.2 (by positivity)
  have : NeZero (colorCount η) := ⟨hLpos.ne'⟩
  have : Nonempty (Label lam η) := ⟨(0, fun _ _ => false)⟩
  obtain ⟨hdense, hid⟩ := TriFreeEst247.Main.lemma_3_3 hn G lam η hlam ⟨hη, hη1⟩
  obtain ⟨⟨σ0, hσ0⟩, hle⟩ := cspOpt_spec (graphCSP G lam η)
  obtain ⟨Dstar, hDs, hDopt, hOpt⟩ := scoreOpt_isLeast G lam
  refine ⟨hdense, ⟨?_, ?_⟩, fun x y z _ => rfl⟩
  · rw [← hσ0, ← hid σ0]
    exact hOpt _ (Finset.filter_subset _ _)
  · obtain ⟨u, hu⟩ := TriFreeEst247.Main.lemma_3_9 hn G lam η hlam ⟨hη, hη1⟩ _
      (balanced_mod hLpos) Dstar hDs hDopt
    rw [TriFreeEst247.Aux.compression] at hu
    set σ := (fun x => ((⟨x.val % colorCount η, Nat.mod_lt _ hLpos⟩ : Fin (colorCount η)),
      fun j q => decide (s(x, u j q) ∈ retainedAfter G lam η
        (fun x : Fin n => (⟨x.val % colorCount η, Nat.mod_lt _ hLpos⟩ : Fin (colorCount η)))
        Dstar u j.val))) with hσ
    rw [hid] at hu
    have h1 : (1 + lam) * (1 - cspOpt (graphCSP G lam η)) ≤ (1 + lam) * (1 - cspValue (graphCSP G lam η) σ) := by
      have := hle σ
      have : 0 ≤ 1 + lam := by linarith
      gcongr
    linarith
