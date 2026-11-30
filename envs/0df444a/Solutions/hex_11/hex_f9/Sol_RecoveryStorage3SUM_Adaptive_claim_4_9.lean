-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.claim_4_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:57:27.209255+00:00
-- url     : https://prove2.me/submissions/39884ddc-494c-4338-9430-50da8ba4fb16

import Mathlib
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction

set_option autoImplicit false

namespace RS3_claim49
open RecoveryStorage3SUM.Adaptive

lemma c49_mem_partPairs {X B : Finset ℤ} {ab : ℤ × ℤ} (h : ab ∈ partPairs X B) :
    ab.1 ∈ X ∧ ab.2 ∈ B := by
  unfold partPairs at h
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨ha, hb⟩

lemma c49_part_subset {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) : part π i ⊆ A := by
  intro a ha
  unfold part at ha
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact x.2

lemma c49_mem_discovered {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (r : ℕ) (hr : r < run.p) {a : ℤ}
    (ha : a ∈ discovered B R run inv r) : ∃ b, (a, b) ∈ unmarkedClass A B R run.p r := by
  classical
  unfold discovered at ha
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ha
  obtain ⟨k, i, h⟩ := ha
  split at h
  · simp at h
  · rename_i x _
    split_ifs at h with hG
    · split at h
      · rename_i ab hab
        simp only [Finset.mem_singleton] at h
        subst h
        have hmem : ab ∈ partPairs (part (run.π k) i) B := List.mem_of_getElem? hab
        obtain ⟨h1, h2⟩ := c49_mem_partPairs hmem
        unfold paddedMap at hG
        rw [hab] at hG
        simp only at hG
        split_ifs at hG with hm
        · omega
        · refine ⟨ab.2, ?_⟩
          unfold unmarkedClass
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨c49_part_subset _ _ h1, h2⟩, hG, hm⟩
      · simp at h
    · simp at h

lemma c49_out_subset {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (cap r : ℕ) (hr : r < run.p) :
    recoverOutput B R run inv cap r ⊆ unmarkedClass A B R run.p r := by
  classical
  intro x hx
  unfold recoverOutput at hx
  simp only [Finset.mem_filter, List.mem_toFinset] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hx3 := List.mem_of_mem_take hx1
  unfold expansion at hx3
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at hx3
  obtain ⟨a, ha, b, hb, rfl⟩ := hx3
  obtain ⟨b', hb'⟩ := c49_mem_discovered B R run inv r hr ha
  have haA : a ∈ A := by
    unfold unmarkedClass at hb'
    simp only [Finset.mem_filter, Finset.mem_product] at hb'
    exact hb'.1.1
  unfold bucket at hb
  simp only [Finset.mem_sort, Finset.mem_filter] at hb
  obtain ⟨hbB, hres⟩ := hb
  unfold unmarkedClass
  simp only [Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨haA, hbB⟩, ?_, hx2⟩
  have hp : (0 : ℤ) < run.p := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le r) hr)
  unfold residue at hres ⊢
  have h1 : 0 ≤ b % (run.p : ℤ) := Int.emod_nonneg _ hp.ne'
  have h2 : 0 ≤ ((r : ℤ) - a) % (run.p : ℤ) := Int.emod_nonneg _ hp.ne'
  have hres' : b % (run.p : ℤ) = ((r : ℤ) - a) % (run.p : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hres
    simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    exact this
  have : (a + b) % (run.p : ℤ) = (r : ℤ) % run.p := by
    rw [Int.add_emod, hres', ← Int.add_emod]
    congr 1; ring
  rw [this, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)]
  simp

lemma c49_residue_lt (p : ℕ) (hp : 0 < p) (x : ℤ) : residue p x < p := by
  unfold residue
  have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : x % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  omega

theorem main {A : Finset ℤ} {K L : ℕ} (B R A' B' : Finset ℤ) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (run : Attempt A K L) (inv : Fin K → Fin L → ℕ → Option ℕ) (cap : ℕ) (hp : 0 < run.p) (c : ℤ) :
    let r := residue run.p c
    let out := recoverOutput B R run inv cap r
    (countIn A' B' c : ℤ) ≤ zValue A' B' run.p out c ∧
      (CleanFor B R run.p c → out = unmarkedClass A B R run.p r →
        zValue A' B' run.p out c = (countIn A' B' c : ℤ)) := by
  classical
  intro r out
  have hr : r < run.p := c49_residue_lt run.p hp c
  have hsub : out ⊆ unmarkedClass A B R run.p r := c49_out_subset B R run inv cap r hr
  set S1 := (A' ×ˢ B').filter fun x => x.1 + x.2 = c with hS1
  set S2 := out.filter fun x => x ∈ A' ×ˢ B' ∧ x.1 + x.2 ≠ c with hS2
  set Cg := (A' ×ˢ B').filter fun x => residue run.p (x.1 + x.2) = r with hCg
  have hS1sub : S1 ⊆ Cg := by
    intro x hx
    simp only [hS1, hCg, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by rw [hx.2]⟩
  have hS2sub : S2 ⊆ Cg := by
    intro x hx
    simp only [hS2, hCg, Finset.mem_filter] at hx ⊢
    refine ⟨hx.2.1, ?_⟩
    have := hsub hx.1
    unfold unmarkedClass at this
    simp only [Finset.mem_filter] at this
    exact this.2.1
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [hS1, hS2, Finset.mem_filter] at hx1 hx2
    exact hx2.2.2 hx1.2
  have hcard : S1.card + S2.card ≤ Cg.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hS1sub hS2sub)
  have hz : zValue A' B' run.p out c = (Cg.card : ℤ) - (S2.card : ℤ) := by
    unfold zValue congCount
    rfl
  have hcount : countIn A' B' c = S1.card := rfl
  refine ⟨?_, ?_⟩
  · rw [hz, hcount]
    have : (S1.card : ℤ) + S2.card ≤ Cg.card := by exact_mod_cast hcard
    linarith
  · intro hclean hout
    rw [hz, hcount]
    have hCgsub : Cg ⊆ S1 ∪ S2 := by
      intro x hx
      simp only [hCg, Finset.mem_filter, Finset.mem_product] at hx
      by_cases hxc : x.1 + x.2 = c
      · exact Finset.mem_union_left _ (by simp [hS1, hxc, hx.1.1, hx.1.2])
      · apply Finset.mem_union_right
        simp only [hS2, Finset.mem_filter, Finset.mem_product]
        refine ⟨?_, ⟨hx.1.1, hx.1.2⟩, hxc⟩
        rw [hout]
        unfold unmarkedClass
        simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hA' hx.1.1, hB' hx.1.2⟩, hx.2, ?_⟩
        intro hm
        exact hxc (hclean _ hm hx.2)
    have h2 : Cg.card ≤ S1.card + S2.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hCgsub
    have : (Cg.card : ℤ) = S1.card + S2.card := by
      exact_mod_cast le_antisymm h2 hcard
    linarith

end RS3_claim49

open RecoveryStorage3SUM.Adaptive in
theorem solution {A : Finset ℤ} {K L : ℕ} (B R A' B' : Finset ℤ) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (run : Attempt A K L) (inv : Fin K → Fin L → ℕ → Option ℕ) (cap : ℕ) (hp : 0 < run.p) (c : ℤ) :
    let r := residue run.p c
    let out := recoverOutput B R run inv cap r
    (countIn A' B' c : ℤ) ≤ zValue A' B' run.p out c ∧
      (CleanFor B R run.p c → out = unmarkedClass A B R run.p r →
        zValue A' B' run.p out c = (countIn A' B' c : ℤ)) := by
  exact RS3_claim49.main B R A' B' hA' hB' run inv cap hp c