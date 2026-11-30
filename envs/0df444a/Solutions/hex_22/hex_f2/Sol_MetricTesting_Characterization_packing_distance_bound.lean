-- Prove2me | solution 1 for MetricTesting.Characterization.packing_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:50:55.508515+00:00
-- url     : https://prove2.me/submissions/43db05a8-aa18-4bbb-bc4b-91166ee1a9c4

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli

set_option autoImplicit false

noncomputable section

open MetricTesting.Characterization

attribute [local instance] Classical.propDecidable Classical.decEq

namespace M378A

theorem restrict_eq_of_agree (F : LocalData) {n : ℕ} (D B : Array F.values n)
    (f : Fin F.k ↪ Fin n)
    (h : ∀ e : Edge n, e.1 ⊆ Finset.univ.map f → D e = B e) :
    restrictArray D f = restrictArray B f := by
  funext e
  apply h
  intro x hx
  simp only [edgeMap, Finset.mem_map] at hx
  obtain ⟨a, _, rfl⟩ := hx
  simp

theorem exists_packing (F : LocalData) {n : ℕ} (D : Array F.values n) :
    ∃ P ⊆ Violations F D, EdgeDisjoint P ∧ P.card = packingNumber F D := by
  unfold packingNumber
  have hm := Finset.max'_mem
    (((Violations F D).powerset.filter EdgeDisjoint).image Finset.card)
    (by
      refine ⟨0, Finset.mem_image.mpr ⟨∅, ?_, rfl⟩⟩
      simp [EdgeDisjoint])
  obtain ⟨P, hP, hc⟩ := Finset.mem_image.mp hm
  rw [Finset.mem_filter, Finset.mem_powerset] at hP
  exact ⟨P, hP.1, hP.2, hc⟩

theorem packing_le_edits (F : LocalData) (hP : TargetsNonempty F) {n : ℕ} (hn : F.k ≤ n)
    (D : Array F.values n) : packingNumber F D ≤ minimumEdits F D := by
  obtain ⟨B0, hB0⟩ := hP n hn
  have hex : ∃ m : ℕ, ∃ B : Array F.values n, Valid F B ∧ discrepancy D B = m :=
    ⟨_, B0, hB0, rfl⟩
  have hme : minimumEdits F D = Nat.find hex := by
    unfold minimumEdits; rw [dif_pos hex]
  obtain ⟨B, hBv, hBd⟩ := Nat.find_spec hex
  obtain ⟨P, hPV, hPd, hPc⟩ := exists_packing F D
  rw [← hPc, hme, ← hBd]
  -- choose a discrepancy edge inside each member
  have hch : ∀ S ∈ P, ∃ e : Edge n, e.1 ⊆ S ∧ D e ≠ B e := by
    intro S hS
    have hSV := hPV hS
    simp only [Violations, Finset.mem_filter, Finset.mem_univ, true_and] at hSV
    obtain ⟨_, f, hfS, hf⟩ := hSV
    by_contra hcon
    push Not at hcon
    apply hf
    rw [restrict_eq_of_agree F D B f (fun e he => hcon e (hfS ▸ he))]
    exact hBv f
  rcases P.eq_empty_or_nonempty with hE | ⟨S0, hS0⟩
  · simp [hE]
  haveI : Nonempty (Edge n) := ⟨(hch S0 hS0).choose⟩
  choose! g hg using hch
  unfold discrepancy
  apply Finset.card_le_card_of_injOn g
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact (hg S hS).2
  · intro S hS S' hS' hSS
    by_contra hne
    exact hPd S hS S' hS' hne (g S) ⟨(hg S hS).1, hSS ▸ (hg S' hS').1⟩

end M378A

open M378A in
theorem solution (F : LocalData) (hP : TargetsNonempty F) :
    (∀ (n : ℕ), F.k ≤ n → ∀ D : Array F.values n,
      2 * (packingNumber F D : ℝ) / (n : ℝ)^2 ≤ repairDistance F D) ∧
    (∀ α : ℝ, 0 < α → removalModulus F α ≤ packingModulus F α) := by
  have h1 : ∀ (n : ℕ), F.k ≤ n → ∀ D : Array F.values n,
      2 * (packingNumber F D : ℝ) / (n : ℝ)^2 ≤ repairDistance F D := by
    intro n hn D
    unfold repairDistance
    have := packing_le_edits F hP hn D
    gcongr
  refine ⟨h1, ?_⟩
  intro α hα
  unfold packingModulus
  refine le_iInf fun n => le_iInf fun hn => le_iInf fun D => le_iInf fun hD => ?_
  unfold removalModulus
  refine iInf_le_of_le n (iInf_le_of_le hn (iInf_le_of_le D (iInf_le_of_le ?_ le_rfl)))
  have hk2 := F.arity
  have hnpos : (0 : ℝ) < (n : ℝ)^2 := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have := h1 n hn D
  have h2 : 2 * α ≤ 2 * (packingNumber F D : ℝ) / (n : ℝ)^2 := by
    rw [le_div_iff₀ hnpos]; nlinarith
  linarith
