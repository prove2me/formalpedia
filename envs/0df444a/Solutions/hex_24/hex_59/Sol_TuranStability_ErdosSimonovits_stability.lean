-- Prove2me | solution 1 for TuranStability.ErdosSimonovits.stability
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:07:52.080245+00:00
-- url     : https://prove2.me/submissions/d5a79851-1f67-4432-bc91-632757e460c1

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
public import Definitions.hex_bc.hex_ba.Def_TuranStability_Embedding
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Theorems.hex_a7.hex_2a.Thm_TuranStability_ErdosSimonovits_regularityReduced_cliqueFree
public import Theorems.hex_e0.hex_5a.Thm_TuranStability_ErdosSimonovits_ncard_symmDiff_le
public import Theorems.hex_f6.hex_6b.Thm_TuranStability_CliqueRemoval_regularityReduced_edges_card_aux_prime
public import Theorems.hex_2c.hex_5a.Thm_TuranStability_Furedi_exists_partition_symmDiff_le


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open ErdosSimonovits
namespace ErdosSimonovits
theorem _root_.solution {β : Type} [Finite β] (L : SimpleGraph β) {p : ℕ} (hp : 0 < p)
    (hL : L.Colorable (p + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] (G : SimpleGraph W), n₀ ≤ card W →
      ¬ L.IsContained G →
      (1 - 1 / (p : ℝ)) * (card W : ℝ) ^ 2 / 2 - δ * (card W : ℝ) ^ 2 ≤ G.edgeSet.ncard →
      ∃ f : W → Fin p,
        ((symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard : ℝ) ≤
          ε * (card W : ℝ) ^ 2 := by
  classical
  have := Fintype.ofFinite β
  set k := card β with hk_def
  have C : L.Coloring (Fin (p + 1)) := hL.some
  set ε' : ℝ := min ε 1 with hε'_def
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  set ε₁ : ℝ := ε' / 8 with hε₁_def
  have hε₁ : 0 < ε₁ := by positivity
  set d : ℝ := ε₁ / 8 with hd_def
  have hd : 0 < d := by positivity
  have hd₁ : d ≤ 1 := by linarith
  set η : ℝ := min (ε₁ / 8) (d ^ k / (2 * k + 1)) with hη_def
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η ≤ ε₁ / 8 := min_le_left _ _
  have hηd : 2 * k * η ≤ d ^ k := by
    have h1 : η ≤ d ^ k / (2 * k + 1) := min_le_right _ _
    have hp : 0 < d ^ k := by positivity
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hdη : d + η ≤ ε₁ / 4 := by linarith
  set l : ℕ := ⌈4 / ε₁⌉₊ with hl_def
  have hl : 4 / ε₁ ≤ l := Nat.le_ceil _
  set B : ℕ := SzemerediRegularity.bound η l with hB_def
  have hB : (0 : ℝ) < B := by positivity
  refine ⟨ε / 12, by positivity, max (l + 1) (⌈2 * B * (2 * k / d ^ k)⌉₊ + 1), ?_⟩
  intro W _ G hn hLG hedge
  set n := card W with hn_def
  have hn1 : l + 1 ≤ n := (le_max_left _ _).trans hn
  have hn2 : ⌈2 * B * (2 * k / d ^ k)⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨P, hP₁, hP₂, hP₃, hP₄⟩ := szemeredi_regularity G hη (show l ≤ card W by omega)
  have hP' : 4 / ε₁ ≤ #P.parts := hl.trans (Nat.cast_le.2 hP₂)
  have hrem := CliqueRemoval.regularityReduced_edges_card_aux' hε₁ hη hηε hP₁ hP₄ hP'
  set G' := G.regularityReduced P η (ε₁ / 4) with hG'_def
  have hG'G : G' ≤ G := regularityReduced_le
  have hsize : 2 * (k : ℝ) ≤ d ^ k * (n / (2 * B : ℝ)) := by
    have h1 : 2 * B * (2 * k / d ^ k) < (n : ℝ) := by
      have := Nat.lt_of_ceil_lt (show ⌈2 * B * (2 * k / d ^ k)⌉₊ < n by omega)
      exact this
    have hdk : 0 < d ^ k := by positivity
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    rw [mul_div_assoc', div_lt_iff₀ hdk] at h1
    nlinarith
  have hfree : G'.CliqueFree (p + 1) :=
    regularityReduced_cliqueFree G L C (fun x y h ↦ C.valid h) hη hd hd₁ hηd hdη hP₁ hP₃
      hsize hLG
  set T := (SimpleGraph.turanGraph n p).edgeFinset.card
  set e' := G'.edgeSet.ncard
  set e := G.edgeSet.ncard
  obtain ⟨f, -, h2⟩ := Furedi.exists_partition_symmDiff_le G' hp hfree (t := T - e') le_add_tsub
  refine ⟨f, ?_⟩
  have h3 := ncard_symmDiff_le hG'G ((⊤ : SimpleGraph (Fin p)).comap f)
  have hee : e' ≤ e := Set.ncard_le_ncard (edgeSet_mono hG'G) (Set.toFinite _)
  have hrem' : (e : ℝ) - e' < ε₁ * (n : ℝ) ^ 2 := by
    have he : e = #G.edgeFinset := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
    have he' : e' = #G'.edgeFinset := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
    rw [he, he']
    push_cast at hrem
    exact hrem
  have hT : (T : ℝ) ≤ (1 - 1 / (p : ℝ)) * (n : ℝ) ^ 2 / 2 := by
    have h := mul_card_edgeFinset_turanGraph_le (r := p) (n := n)
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hc : (2 * p * T : ℝ) ≤ ((p : ℝ) - 1) * (n : ℝ) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr h
      push_cast [Nat.cast_sub (show 1 ≤ p from hp)] at this
      exact this
    rw [show (1 - 1 / (p : ℝ)) * (n : ℝ) ^ 2 / 2 = ((p - 1) * (n : ℝ) ^ 2) / (2 * p) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have ht : ((T - e' : ℕ) : ℝ) ≤ ε / 12 * (n : ℝ) ^ 2 + ε₁ * (n : ℝ) ^ 2 := by
    rcases le_total T e' with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
    · rw [Nat.cast_sub h]; linarith
  have h4 : ((symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard : ℝ) ≤
      3 * ((T - e' : ℕ) : ℝ) + ((e - e' : ℕ) : ℝ) := by
    exact_mod_cast h3.trans (Nat.add_le_add_right h2 _)
  rw [Nat.cast_sub hee] at h4
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have : ε₁ * (n : ℝ) ^ 2 ≤ ε / 8 * (n : ℝ) ^ 2 := by gcongr; linarith
  nlinarith
end ErdosSimonovits
