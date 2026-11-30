-- Prove2me | solution 1 for GroupLabeledMatroid.Proximity.closure_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:30:22.103856+00:00
-- url     : https://prove2.me/submissions/dad07b31-a56e-47ed-8e08-b342ef6675b6

import Theorems.hex_21.hex_6d.Thm_GroupLabeledMatroid_Proximity_maximum_cost_circuit
import Theorems.hex_5e.hex_6b.Thm_GroupLabeledMatroid_Proximity_circuit_base_exchange
open scoped Pointwise

open GroupLabeledMatroid.Proximity

namespace P2M_L16

variable {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]

lemma b_mem {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E} (h : IsCostOrder c B b)
    (j : Fin r) : b j ∈ B := by
  rw [← h.2.1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma basePrefix_subset {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (h : IsCostOrder c B b) (k : ℕ) : basePrefix b k ⊆ B := by
  intro x hx
  unfold basePrefix at hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  exact b_mem h j

lemma mem_basePrefix_iff {r : ℕ} {b : Fin r → E} (hb : Function.Injective b) (j : Fin r)
    (k : ℕ) : b j ∈ basePrefix b k ↔ j.val < k := by
  unfold basePrefix
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j', hj', hjj⟩
    rw [hb hjj] at hj'; exact hj'
  · intro hj; exact ⟨j, hj, rfl⟩

lemma cost_prefix_le {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (h : IsCostOrder c B b) (i : Fin r) {x : E} (hx : x ∈ basePrefix b i.val) :
    c x ≤ c (b i) := by
  unfold basePrefix at hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact h.2.2 (le_of_lt (Fin.lt_def.2 hj))

lemma card_B {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (h : IsCostOrder c B b) : B.card = r := by
  rw [← h.2.1, Finset.card_image_of_injective _ h.1]; simp

lemma no_swap {M : Matroid E} {ℓ : E → G} {c : E → ℝ} {B : Finset E}
    (hB : IsUniqueLabelMinimum M ℓ c B) {a e : E} (he : e ∈ B) (ha : a ∉ B)
    (hl : ℓ a = ℓ e) (hc : c a ≤ c e)
    (hbase : M.IsBase ((insert a (B.erase e) : Finset E) : Set E)) : False := by
  have haE : a ∉ B.erase e := by simp [ha]
  have hlab : labelSum ℓ (insert a (B.erase e)) = labelSum ℓ B := by
    unfold labelSum
    rw [Finset.sum_insert haE, hl, Finset.add_sum_erase _ _ he]
  have hcost : costSum c (insert a (B.erase e)) = costSum c B - c e + c a := by
    unfold costSum
    rw [Finset.sum_insert haE, ← Finset.add_sum_erase _ _ he]; ring
  obtain ⟨h1, h2⟩ := hB.2 _ hbase hlab
  have h3 : costSum c (insert a (B.erase e)) = costSum c B := by linarith
  have h4 := h2 h3
  apply ha
  rw [← h4]; exact Finset.mem_insert_self _ _

end P2M_L16

open P2M_L16 in
theorem solution {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]
    (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (A B : Finset E)
    (hblock : IsBlockPair M ℓ c A B) {r : ℕ} (hr : 0 < r)
    (b : Fin r → E) (horder : IsCostOrder c B b) (i : Fin r) (h : G) :
    b i ∈ (stageMinor M b i.val).closure (stageColor M ℓ b i.val h : Set E) ↔
      b i ∈ (stageMinor M b i.val).closure (stageR M ℓ c b i.val h : Set E) := by
  classical
  have hblock' := hblock
  obtain ⟨hA, hB, hdisj, hcover⟩ := hblock'
  have hR : stageR M ℓ c b i.val h =
      (stageColor M ℓ b i.val h).filter (fun e => c e ≤ c (b i)) := by
    unfold stageR; rw [dif_pos i.isLt]
  have hRsub : (stageR M ℓ c b i.val h : Set E) ⊆ (stageColor M ℓ b i.val h : Set E) := by
    rw [hR]; intro x hx; exact (Finset.mem_filter.1 hx).1
  constructor
  swap
  · intro hx; exact (Matroid.closure_subset_closure _ hRsub) hx
  intro hx
  have hBbase := hB.1
  have hbB : b i ∈ B := b_mem horder i
  have hbP : b i ∉ basePrefix b i.val := by rw [mem_basePrefix_iff horder.1]; simp
  have hbE : b i ∈ (stageMinor M b i.val).E := by
    unfold stageMinor; rw [Matroid.contract_ground]
    exact ⟨hBbase.subset_ground hbB, hbP⟩
  by_cases hbX : b i ∈ (stageColor M ℓ b i.val h : Set E)
  · apply Matroid.mem_closure_of_mem' _ _ hbE
    rw [hR, Finset.coe_filter]; exact ⟨hbX, le_refl _⟩
  obtain ⟨C, hCsub, hC, hbC⟩ := Matroid.exists_isCircuit_of_mem_closure hx hbX
  have hpos : 0 < M.eRank.toNat := by
    rw [← hBbase.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_coe,
      card_B horder]; exact hr
  have hstage : ∀ x : E, x ∈ (stageColor M ℓ b i.val h : Set E) → ℓ x = h := by
    intro x hx
    unfold stageColor colorClass at hx
    simp only [Finset.coe_sdiff, Finset.coe_filter, Set.mem_diff, Set.mem_setOf_eq] at hx
    exact hx.1.2
  have key : ∀ f ∈ C, f ≠ b i → c f ≤ c (b i) := by
    intro f hfC hfb
    by_contra hlt
    push Not at hlt
    obtain ⟨C', hC', hCC', hC'sub⟩ :=
      Matroid.IsCircuit.exists_subset_isCircuit_of_contract (M := M)
        (K := (basePrefix b i.val : Set E)) hC
    set CF := (Set.toFinite C').toFinset with hCF
    have hCFc : ((CF : Finset E) : Set E) = C' := Set.Finite.coe_toFinset _
    have hC'F : M.IsCircuit (CF : Set E) := by rw [hCFc]; exact hC'
    obtain ⟨e, heCB, hmax⟩ := maximum_cost_circuit M ℓ c A B hblock hpos CF hC'F
    rw [Finset.mem_inter] at heCB
    have heC' : e ∈ C' := by rw [← hCFc]; exact heCB.1
    have hfe : c f ≤ c e := hmax f (by rw [← Finset.mem_coe, hCFc]; exact hCC' hfC)
    have heP : e ∉ basePrefix b i.val := fun hP => by
      have := cost_prefix_le horder i hP; linarith
    have heb : e ≠ b i := fun hh => by rw [hh] at hfe; linarith
    have heC : e ∈ C := by
      rcases hC'sub heC' with h1 | h1
      · exact h1
      · exact absurd h1 heP
    have heX : e ∈ (stageColor M ℓ b i.val h : Set E) := by
      rcases hCsub heC with h1 | h1
      · exact absurd h1 heb
      · exact h1
    obtain ⟨a, haCB, hbase⟩ :=
      circuit_base_exchange M B CF hBbase hC'F e (Finset.mem_inter.2 ⟨heCB.2, heCB.1⟩)
    rw [Finset.mem_sdiff] at haCB
    have haC' : a ∈ C' := by rw [← hCFc]; exact haCB.1
    have haP : a ∉ basePrefix b i.val := fun hP => haCB.2 (basePrefix_subset horder _ hP)
    have hab : a ≠ b i := fun hh => haCB.2 (hh ▸ hbB)
    have haC : a ∈ C := by
      rcases hC'sub haC' with h1 | h1
      · exact h1
      · exact absurd h1 haP
    have haX : a ∈ (stageColor M ℓ b i.val h : Set E) := by
      rcases hCsub haC with h1 | h1
      · exact absurd h1 hab
      · exact h1
    have hl : ℓ a = ℓ e := by rw [hstage a haX, hstage e heX]
    exact no_swap hB heCB.2 haCB.2 hl (hmax a haCB.1) hbase
  have hsub : C \ {b i} ⊆ (stageR M ℓ c b i.val h : Set E) := by
    intro f hf
    obtain ⟨hfC, hfb⟩ := hf
    have hfb' : f ≠ b i := hfb
    have hfX : f ∈ (stageColor M ℓ b i.val h : Set E) := by
      rcases hCsub hfC with h1 | h1
      · exact absurd h1 hfb'
      · exact h1
    rw [hR, Finset.coe_filter]; exact ⟨hfX, key f hfC hfb'⟩
  exact Matroid.closure_subset_closure _ hsub (hC.mem_closure_sdiff_singleton_of_mem hbC)
