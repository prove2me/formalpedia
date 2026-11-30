-- Prove2me | solution 1 for CLEDPAudit.deadline_count_word_bounds
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T13:59:35.397153+00:00
-- url     : https://prove2.me/submissions/41201eef-9011-4c93-bea6-104f14b96150

import Mathlib
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
open CountingLinExt33.Main
open scoped BigOperators

/-
Source and changes for this packet:
The carried deadline-DP count proof was published on Prove2Me by queelius
(submission 4c303325-4c9f-4285-9eb7-a4ac7624c1da).
Its included predecessors are Helton's equation (5) and ordinary-DP proofs
(37fc4e51-6524-43e3-9a45-6734d0d2d18d and 5827e510-1d75-4f73-9a45-6734d0d2d18d)
and queelius's deadline-constraints proof (bd7cc44a-528f-4398-a97c-1be311874b46).
Reused under Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
This assembly retains the proof bodies, isolates the carried count theorem's
binding, and updates the single reference to that binding. New supporting
lemmas bound the lengths of the partial sums.
-/

section -- AcceptedDeadlineSum


section


section


open CountingLinExt33.Main

namespace CLEDPAudit

noncomputable def corePart {n : ℕ} (B J : Finset (Fin n)) : Finset (Fin n) :=
  J ∩ core B

noncomputable def available {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (J : Finset (Fin n)) (c : Option (Fin n)) : Finset (Fin n) := by
  classical
  exact (B.filter (fun v => g v = c ∧ predecessors P B v ⊆ corePart B J)) \ J

noncomputable def snapshot {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (J : Finset (Fin n)) : DPState n := by
  classical
  exact (corePart B J, fun c => ⟨(available P B g J c).card,
    Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (available P B g J c))⟩)

def legal {n : ℕ} (Q : PartialOrder (Fin n)) (J : Finset (Fin n)) (v : Fin n) : Prop :=
  v ∉ J ∧ IdealOn Q Finset.univ (insert v J)

theorem mem_corePart {n : ℕ} {B J : Finset (Fin n)} {x : Fin n} :
    x ∈ corePart B J ↔ x ∈ J ∧ x ∉ B := by
  classical
  simp [corePart, core]

theorem mem_available {n : ℕ} {P : PartialOrder (Fin n)} {B J : Finset (Fin n)}
    {g : Fin n → Option (Fin n)} {c : Option (Fin n)} {v : Fin n} :
    v ∈ available P B g J c ↔
      v ∈ B ∧ g v = c ∧ predecessors P B v ⊆ corePart B J ∧ v ∉ J := by
  classical
  simp only [available, Finset.mem_sdiff, Finset.mem_filter]
  tauto

@[simp] theorem snapshot_fst {n : ℕ} (P : PartialOrder (Fin n)) (B J : Finset (Fin n))
    (g : Fin n → Option (Fin n)) : (snapshot P B g J).1 = corePart B J := rfl

@[simp] theorem snapshot_val {n : ℕ} (P : PartialOrder (Fin n)) (B J : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (c : Option (Fin n)) :
    ((snapshot P B g J).2 c).val = (available P B g J c).card := rfl

theorem legal_iff {n : ℕ} {Q : PartialOrder (Fin n)} {J : Finset (Fin n)}
    {v : Fin n} (hJ : IdealOn Q Finset.univ J) :
    legal Q J v ↔ v ∉ J ∧ ∀ x, Q.lt x v → x ∈ J := by
  classical
  constructor
  · rintro ⟨hv, him⟩
    refine ⟨hv, fun x hx => ?_⟩
    have h := him.2 v (Finset.mem_insert_self _ _) x (Finset.mem_univ _) hx
    rcases Finset.mem_insert.mp h with h | h
    · subst x
      exact False.elim ((@lt_irrefl _ Q.toPreorder v) hx)
    · exact h
  · rintro ⟨hv, hpre⟩
    refine ⟨hv, Finset.subset_univ _, ?_⟩
    intro y hy x _ hxy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_insert_of_mem (hpre _ hxy)
    · exact Finset.mem_insert_of_mem (hJ.2 _ hy _ (Finset.mem_univ _) hxy)

end CLEDPAudit

end

section


open CountingLinExt33 CountingLinExt33.Main
open scoped BigOperators

namespace CLEDPAudit

theorem mem_maxElems {n : ℕ} {Q : PartialOrder (Fin n)} {J : Finset (Fin n)} {v : Fin n} :
    v ∈ maxElems Q J ↔ v ∈ J ∧ ∀ w ∈ J, ¬ Q.lt v w := by
  classical
  simp [maxElems]

theorem legal_move_iff_erase {n : ℕ} {Q : PartialOrder (Fin n)}
    {J K : Finset (Fin n)} {v : Fin n} :
    (IdealOn Q Finset.univ J ∧ legal Q J v ∧ insert v J = K) ↔
      (IdealOn Q Finset.univ K ∧ v ∈ maxElems Q K ∧ J = K.erase v) := by
  classical
  constructor
  · rintro ⟨hJ, ⟨hv, hinsert⟩, rfl⟩
    refine ⟨hinsert, mem_maxElems.mpr ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
    · intro x hx hlt
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (@lt_irrefl _ Q.toPreorder _) hlt
      · exact hv (hJ.2 x hx v (Finset.mem_univ _) hlt)
    · rw [Finset.erase_insert hv]
  · rintro ⟨hK, hv, rfl⟩
    obtain ⟨hvK, hmax⟩ := mem_maxElems.mp hv
    have hins : insert v (K.erase v) = K := Finset.insert_erase hvK
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ⟨Finset.notMem_erase _ _, hins.symm ▸ hK⟩, hins⟩
    intro y hy x _ hxy
    have hyK := Finset.mem_of_mem_erase hy
    refine Finset.mem_erase.mpr ⟨?_, hK.2 y hyK x (Finset.mem_univ _) hxy⟩
    rintro rfl
    exact hmax y hyK hxy

noncomputable def microEdge {n : ℕ} (Q : PartialOrder (Fin n))
    (J K : Finset (Fin n)) : ℕ := by
  classical
  exact ∑ v : Fin n, if IdealOn Q Finset.univ J ∧ legal Q J v ∧ insert v J = K then 1 else 0

noncomputable def microPaths {n : ℕ} (Q : PartialOrder (Fin n)) :
    ℕ → Finset (Fin n) → ℕ
  | 0, J => if J = ∅ then 1 else 0
  | l + 1, K => by
    classical
    exact if IdealOn Q Finset.univ K then
      ∑ v ∈ maxElems Q K, microPaths Q l (K.erase v) else 0

theorem microPaths_nonzero_support {n : ℕ} (Q : PartialOrder (Fin n))
    (l : ℕ) (J : Finset (Fin n)) (h : microPaths Q l J ≠ 0) :
    IdealOn Q Finset.univ J ∧ J.card = l := by
  classical
  induction l generalizing J with
  | zero =>
      have hJ : J = ∅ := by by_contra hn; simp [microPaths, hn] at h
      subst J
      simp [IdealOn]
  | succ l ih =>
      by_cases hJ : IdealOn Q Finset.univ J
      · simp only [microPaths, hJ, if_true] at h
        have hp := Nat.pos_of_ne_zero h
        obtain ⟨v,hv,hpos⟩ := Finset.sum_pos_iff.mp hp
        have hcard := (ih _ (Nat.ne_of_gt hpos)).2
        rw [Finset.card_erase_of_mem (mem_maxElems.mp hv).1] at hcard
        exact ⟨hJ, by have := Finset.card_pos.mpr ⟨v,(mem_maxElems.mp hv).1⟩; omega⟩
      · simp [microPaths, hJ] at h

theorem microPaths_step {n : ℕ} (Q : PartialOrder (Fin n)) (l : ℕ) (K : Finset (Fin n)) :
    microPaths Q (l + 1) K = ∑ J : Finset (Fin n), microPaths Q l J * microEdge Q J K := by
  classical
  unfold microEdge
  simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp_rw [legal_move_iff_erase]
  have hterm (v : Fin n) :
      (∑ J : Finset (Fin n),
        if IdealOn Q Finset.univ K ∧ v ∈ maxElems Q K ∧ J = K.erase v
        then microPaths Q l J else 0)
      = if IdealOn Q Finset.univ K ∧ v ∈ maxElems Q K then
        microPaths Q l (K.erase v) else 0 := by
    by_cases h : IdealOn Q Finset.univ K ∧ v ∈ maxElems Q K
    · simp [← and_assoc, h]
    · simp [← and_assoc, h]
  simp_rw [hterm]
  by_cases hK : IdealOn Q Finset.univ K
  · simp only [microPaths, hK, true_and, if_true]
    rw [← Finset.sum_filter]
    simp
  · simp [microPaths,hK]

theorem micro_order_recurrence {n : ℕ} (Q : PartialOrder (Fin n))
    (K : Finset (Fin n)) (hK : IdealOn Q Finset.univ K) (hn : K.Nonempty) :
    microPaths Q K.card K = ∑ v ∈ maxElems Q K, microPaths Q (K.erase v).card (K.erase v) := by
  classical
  have hcard : K.card = (K.card - 1) + 1 := by have := Finset.card_pos.mpr hn; omega
  conv_lhs => rw [hcard]
  simp only [microPaths, hK, if_true]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.card_erase_of_mem (mem_maxElems.mp hv).1]

#print axioms microPaths_step
#print axioms micro_order_recurrence

end CLEDPAudit

end

section


open CountingLinExt33 CountingLinExt33.Main
open scoped BigOperators

namespace CLEDPAudit

attribute [local instance] Classical.propDecidable

/-- Finite state projection of weights, with labelled states kept distinct. -/
noncomputable def pushWeight {α β : Type*} [Fintype α] (proj : α → β)
    (mass : α → ℕ) (t : β) : ℕ := by
  classical
  exact ∑ J, if proj J = t then mass J else 0

theorem pushWeight_step {α β : Type*} [Fintype α] [Fintype β]
    (proj : α → β) (mass : α → ℕ) (L : α → α → ℕ) (E : β → β → ℕ)
    (t : β)
    (h : ∀ J : α, mass J ≠ 0 →
      (∑ K : α, if proj K = t then L J K else 0) = E (proj J) t) :
    pushWeight proj (fun K => ∑ J, mass J * L J K) t =
      ∑ s : β, pushWeight proj mass s * E s t := by
  classical
  calc
    _ = ∑ K : α, ∑ J : α, mass J * (if proj K = t then L J K else 0) := by
      unfold pushWeight
      apply Finset.sum_congr rfl
      intro K _
      by_cases hK : proj K = t <;> simp [hK]
    _ = ∑ J : α, mass J * (∑ K : α, if proj K = t then L J K else 0) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ J : α, mass J * E (proj J) t := by
      apply Finset.sum_congr rfl
      intro J _
      by_cases hJ : mass J = 0
      · simp [hJ]
      · rw [h J hJ]
    _ = ∑ s : β, pushWeight proj mass s * E s t := by
      unfold pushWeight
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro J _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem push_microEdge {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (Q : PartialOrder (Fin n))
    (J : Finset (Fin n)) (hJ : IdealOn Q Finset.univ J) (t : DPState n) :
    pushWeight (snapshot P B g) (microEdge Q J) t =
      ∑ v : Fin n, if (legal Q J v ∧ snapshot P B g (insert v J) = t) then 1 else 0 := by
  classical
  unfold pushWeight microEdge
  simp only [hJ, true_and]
  have move (K : Finset (Fin n)) :
      (if snapshot P B g K = t then ∑ v : Fin n, if legal Q J v ∧ insert v J = K then 1 else 0 else 0) =
        ∑ v : Fin n, if legal Q J v ∧ snapshot P B g K = t ∧ insert v J = K then 1 else 0 := by
    by_cases h : snapshot P B g K = t <;> simp [h]
  simp_rw [move]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : legal Q J v
  · simp only [hv, true_and]
    have hchange (K : Finset (Fin n)) :
        (if snapshot P B g K = t ∧ insert v J = K then (1 : ℕ) else 0) =
          if K = insert v J then (if snapshot P B g (insert v J) = t then 1 else 0) else 0 := by
      by_cases hK : K = insert v J
      · subst K
        simp
      · have hrev : insert v J ≠ K := fun he => hK he.symm
        simp [hK,hrev]
    simp_rw [hchange]
    simp
  · simp [hv]

theorem dpPaths_as_pushWeight {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (hinit : snapshot P B g ∅ = dpInitial P B g)
    (hlump : ∀ J : Finset (Fin n), IdealOn (patternOrder P B g hg) Finset.univ J →
      ∀ t : DPState n, pushWeight (snapshot P B g) (microEdge (patternOrder P B g hg) J) t =
        dpEdge P B g hg (snapshot P B g J) t) :
    ∀ l : ℕ, ∀ t : DPState n, dpPaths P B g hg l t =
      pushWeight (snapshot P B g) (microPaths (patternOrder P B g hg) l) t := by
  classical
  intro l
  induction l with
  | zero =>
      intro t
      unfold pushWeight
      simp only [dpPaths, microPaths]
      rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
      · simp [hinit, eq_comm]
      · intro J _ hJ
        simp [hJ]
      · simp
  | succ l ih =>
      intro t
      rw [dpPaths]
      simp only [ih]
      rw [show (microPaths (patternOrder P B g hg) (l+1)) =
          (fun K => ∑ J : Finset (Fin n), microPaths (patternOrder P B g hg) l J *
            microEdge (patternOrder P B g hg) J K) by
        funext K
        exact microPaths_step _ l K]
      symm
      apply pushWeight_step
      intro J hJ
      exact hlump J (microPaths_nonzero_support _ _ _ hJ).1 t

theorem terminal_mass {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (Q : PartialOrder (Fin n)) (l : ℕ)
    (hterm : ∀ J : Finset (Fin n), snapshot P B g J = dpTerminal B ↔ J = Finset.univ) :
    pushWeight (snapshot P B g) (microPaths Q l) (dpTerminal B) =
      microPaths Q l Finset.univ := by
  classical
  unfold pushWeight
  simp_rw [hterm]
  simp

#print axioms dpPaths_as_pushWeight
#print axioms terminal_mass
end CLEDPAudit

end

section


open CountingLinExt33.Main

namespace CLEDPAudit

noncomputable def antiMoves {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (Q : PartialOrder (Fin n))
    (J : Finset (Fin n)) (c : Option (Fin n)) (t : DPState n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v =>
    v ∈ B ∧ g v = c ∧ legal Q J v ∧ snapshot P B g (insert v J) = t

theorem mem_antiMoves {n : ℕ} {P Q : PartialOrder (Fin n)} {B J : Finset (Fin n)}
    {g : Fin n → Option (Fin n)} {c : Option (Fin n)} {t : DPState n} {v : Fin n} :
    v ∈ antiMoves P B g Q J c t ↔
      v ∈ B ∧ g v = c ∧ legal Q J v ∧ snapshot P B g (insert v J) = t := by
  classical
  simp only [antiMoves, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_available_iff_legal {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (Q : PartialOrder (Fin n)) (J : Finset (Fin n))
    (hJ : IdealOn Q Finset.univ J) (hanti : Antichain Q B)
    (hpred : ∀ v ∈ B, predecessors Q B v = predecessors P B v)
    (v : Fin n) (c : Option (Fin n)) :
    v ∈ available P B g J c ↔ v ∈ B ∧ g v = c ∧ legal Q J v := by
  classical
  rw [mem_available, legal_iff hJ]
  constructor
  · rintro ⟨hvB, hvc, hpre, hvJ⟩
    refine ⟨hvB, hvc, hvJ, fun x hxv => ?_⟩
    have hxB : x ∉ B := fun hxB => hanti x hxB v hvB hxv
    have hxpre : x ∈ predecessors Q B v := by
      simp [predecessors, core, hxB, hxv]
    rw [hpred v hvB] at hxpre
    exact (mem_corePart.mp (hpre hxpre)).1
  · rintro ⟨hvB, hvc, hvJ, hpre⟩
    refine ⟨hvB, hvc, ?_, hvJ⟩
    intro x hxpre
    rw [← hpred v hvB] at hxpre
    have hx : x ∉ B ∧ Q.lt x v := by
      simpa [predecessors, core] using hxpre
    exact mem_corePart.mpr ⟨hpre x hx.2, hx.1⟩

private theorem corePart_insert_anti {n : ℕ} {B J : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ B) : corePart B (insert v J) = corePart B J := by
  classical
  ext x
  simp only [mem_corePart, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hnB⟩
    · exact (hnB hv).elim
    · exact ⟨hx, hnB⟩
  · rintro ⟨hx, hnB⟩
    exact ⟨Or.inr hx, hnB⟩

private theorem available_insert_anti {n : ℕ} {P : PartialOrder (Fin n)}
    {B J : Finset (Fin n)} {g : Fin n → Option (Fin n)} {v : Fin n}
    (hv : v ∈ B) (c : Option (Fin n)) :
    available P B g (insert v J) c = (available P B g J c).erase v := by
  classical
  ext x
  simp only [mem_available, corePart_insert_anti hv, Finset.mem_insert, Finset.mem_erase]
  tauto

theorem snapshot_anti_step {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (J : Finset (Fin n))
    (v : Fin n) (c : Option (Fin n)) (hv : v ∈ available P B g J c) :
    AntichainStep c (snapshot P B g J) (snapshot P B g (insert v J)) := by
  classical
  obtain ⟨hvB, hvc, _, _⟩ := mem_available.mp hv
  refine ⟨?_, corePart_insert_anti hvB, ?_, ?_⟩
  · simpa only [snapshot_val] using Finset.card_pos.mpr ⟨v, hv⟩
  · simp only [snapshot_val, available_insert_anti hvB]
    exact Finset.card_erase_add_one hv
  · intro d hdc
    have hnot : v ∉ available P B g J d := by
      intro hmem
      exact hdc ((mem_available.mp hmem).2.1.symm.trans hvc)
    apply Fin.ext
    simp only [snapshot_val, available_insert_anti hvB, Finset.erase_eq_of_notMem hnot]

theorem anti_target_unique {n : ℕ} {c : Option (Fin n)} {s t u : DPState n}
    (ht : AntichainStep c s t) (hu : AntichainStep c s u) : t = u := by
  obtain ⟨_, htcore, htc, htd⟩ := ht
  obtain ⟨_, hucore, huc, hud⟩ := hu
  apply Prod.ext (htcore.trans hucore.symm)
  funext d
  by_cases hd : d = c
  · subst d
    apply Fin.ext
    omega
  · exact (htd d hd).trans (hud d hd).symm

attribute [local instance] Classical.propDecidable

theorem antiMoves_card {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (Q : PartialOrder (Fin n)) (J : Finset (Fin n))
    (hJ : IdealOn Q Finset.univ J) (hanti : Antichain Q B)
    (hpred : ∀ v ∈ B, predecessors Q B v = predecessors P B v)
    (c : Option (Fin n)) (t : DPState n) :
    (antiMoves P B g Q J c t).card =
      if AntichainStep c (snapshot P B g J) t then ((snapshot P B g J).2 c).val else 0 := by
  classical
  by_cases ht : AntichainStep c (snapshot P B g J) t
  · rw [if_pos ht, snapshot_val]
    apply congrArg Finset.card
    ext v
    rw [mem_antiMoves]
    constructor
    · rintro ⟨hvB, hvc, hvlegal, _⟩
      exact (mem_available_iff_legal P B g Q J hJ hanti hpred v c).mpr ⟨hvB, hvc, hvlegal⟩
    · intro hv
      obtain ⟨hvB, hvc, hvlegal⟩ := (mem_available_iff_legal P B g Q J hJ hanti hpred v c).mp hv
      exact ⟨hvB, hvc, hvlegal, anti_target_unique (snapshot_anti_step P B g J v c hv) ht⟩
  · rw [if_neg ht]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvB, hvc, hvlegal, heq⟩ := mem_antiMoves.mp hv
    have hmem := (mem_available_iff_legal P B g Q J hJ hanti hpred v c).mpr ⟨hvB, hvc, hvlegal⟩
    exact ht (heq ▸ snapshot_anti_step P B g J v c hmem)

#print axioms antiMoves_card

end CLEDPAudit

end

section


open CountingLinExt33.Main

namespace CLEDPAudit

private theorem mem_core_iff {n : ℕ} {B : Finset (Fin n)} {x : Fin n} :
    x ∈ core B ↔ x ∉ B := by
  classical
  simp [core]

private theorem corePart_insert {n : ℕ} {B J : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ core B) : corePart B (insert x J) = insert x (corePart B J) := by
  classical
  ext v
  simp only [corePart, Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hv, hc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hv, hc⟩
  · rintro (rfl | ⟨hv, hc⟩)
    · exact ⟨Or.inl rfl, hx⟩
    · exact ⟨Or.inr hv, hc⟩

private theorem ideal_corePart {n : ℕ} (Q : PartialOrder (Fin n))
    (B J : Finset (Fin n)) (hJ : IdealOn Q Finset.univ J) :
    IdealOn Q (core B) (corePart B J) := by
  classical
  refine ⟨Finset.inter_subset_right, ?_⟩
  intro v hv u hu h
  exact Finset.mem_inter.mpr ⟨hJ.2 v (Finset.mem_inter.mp hv).1 u (Finset.mem_univ _) h, hu⟩

private theorem deadline_mem_successors {n : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    {v d : Fin n} (hv : v ∈ B) (hd : g v = some d) :
    d ∈ successors P B v := by
  have hnonempty : (successors P B v).Nonempty := by
    by_contra h
    have hnone := (hg.1 v).2 (Or.inr h)
    rw [hd] at hnone
    cases hnone
  obtain ⟨w, hw, hgw⟩ := (hg.1 v).1 ⟨hv, hnonempty⟩
  exact Option.some.inj (hgw.symm.trans hd) ▸ hw

private theorem deadline_mem_core {n : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    {v d : Fin n} (hv : v ∈ B) (hd : g v = some d) : d ∈ core B := by
  classical
  have h := deadline_mem_successors P B g hg hv hd
  unfold successors at h
  exact (Finset.mem_filter.mp h).1

private theorem predecessors_subset_corePart {n : ℕ} (P Q : PartialOrder (Fin n))
    (B J : Finset (Fin n)) {v : Fin n} (hJ : IdealOn Q Finset.univ J) (hv : v ∈ J)
    (hpre : predecessors Q B v = predecessors P B v) :
    predecessors P B v ⊆ corePart B J := by
  classical
  rw [← hpre]
  intro z hz
  unfold predecessors at hz
  exact Finset.mem_inter.mpr
    ⟨hJ.2 v hv z (Finset.mem_univ z) (Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hz).1⟩

private theorem available_card_add_placed {n : ℕ} (P Q : PartialOrder (Fin n))
    (B J : Finset (Fin n)) (g : Fin n → Option (Fin n)) (c : Option (Fin n))
    (hJ : IdealOn Q Finset.univ J)
    (hpre : ∀ v ∈ B, predecessors Q B v = predecessors P B v) :
    (available P B g J c).card + ((B.filter (fun v => g v = c)) ∩ J).card =
      released P B g (corePart B J) c := by
  classical
  let S := B.filter (fun v => g v = c ∧ predecessors P B v ⊆ corePart B J)
  have hinter : S ∩ J = (B.filter (fun v => g v = c)) ∩ J := by
    ext v
    simp only [S, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hvB, hgv, _⟩, hvJ⟩
      exact ⟨⟨hvB, hgv⟩, hvJ⟩
    · rintro ⟨⟨hvB, hgv⟩, hvJ⟩
      exact ⟨⟨hvB, hgv, predecessors_subset_corePart P Q B J hJ hvJ (hpre v hvB)⟩, hvJ⟩
  change (S \ J).card + ((B.filter (fun v => g v = c)) ∩ J).card = S.card
  rw [← hinter, Finset.card_sdiff_add_card_inter]

private theorem release_mono {n : ℕ} (P : PartialOrder (Fin n)) (B I I' : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (c : Option (Fin n)) (hI : I ⊆ I') :
    released P B g I c ≤ released P B g I' c := by
  classical
  unfold released
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hvB, hgv, hp⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hvB, hgv, hp.trans hI⟩

private theorem core_counts {n : ℕ} (P Q : PartialOrder (Fin n)) (B J : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (c : Option (Fin n)) (x : Fin n)
    (hx : x ∈ core B) (hJ : IdealOn Q Finset.univ J) (hlegal : legal Q J x)
    (hpre : ∀ v ∈ B, predecessors Q B v = predecessors P B v) :
    released P B g (corePart B J) c ≤ released P B g (corePart B (insert x J)) c ∧
    ((snapshot P B g (insert x J)).2 c).val =
      ((snapshot P B g J).2 c).val +
      (released P B g (corePart B (insert x J)) c - released P B g (corePart B J) c) := by
  classical
  have hs := available_card_add_placed P Q B J g c hJ hpre
  have ht := available_card_add_placed P Q B (insert x J) g c hlegal.2 hpre
  have hplaced : (B.filter (fun v => g v = c)) ∩ insert x J =
      (B.filter (fun v => g v = c)) ∩ J := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hvB, hgv⟩, rfl | hv⟩
      · exact False.elim (mem_core_iff.mp hx hvB)
      · exact ⟨⟨hvB, hgv⟩, hv⟩
    · rintro ⟨hv, hj⟩
      exact ⟨hv, Or.inr hj⟩
  rw [hplaced] at ht
  have hmon : released P B g (corePart B J) c ≤ released P B g (corePart B (insert x J)) c := by
    rw [corePart_insert hx]
    exact release_mono P B _ _ g c (Finset.subset_insert _ _)
  refine ⟨hmon, ?_⟩
  simp only [snapshot_val]
  omega

theorem core_move {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (J : Finset (Fin n)) (hJ : IdealOn (patternOrder P B g hg) Finset.univ J)
    (hDeadline : ∀ v ∈ B,
      predecessors (patternOrder P B g hg) B v = predecessors P B v ∧
      (g v = none → successors (patternOrder P B g hg) B v = ∅) ∧
      ∀ y, g v = some y →
        (patternOrder P B g hg).lt v y ∧
        (∀ z ∈ successors P B v, z ≠ y → (patternOrder P B g hg).lt y z) ∧
        ∀ x, x ∈ successors (patternOrder P B g hg) B v ↔
          x ∈ core B ∧ (patternOrder P B g hg).le y x)
    (x : Fin n) (t : DPState n) :
    CoreStep P B g hg x (snapshot P B g J) t ↔
      x ∈ core B ∧ legal (patternOrder P B g hg) J x ∧ snapshot P B g (insert x J) = t := by
  classical
  let Q := patternOrder P B g hg
  have hpre (v : Fin n) (hv : v ∈ B) : predecessors Q B v = predecessors P B v :=
    (hDeadline v hv).1
  constructor
  · rintro ⟨hx, hxI, hI, htIdeal, hz, hcounts⟩
    have hxJ : x ∉ J := by
      intro hj
      exact hxI (Finset.mem_inter.mpr ⟨hj, hx⟩)
    have hi : IdealOn Q (core B) (insert x (corePart B J)) := hI ▸ htIdeal
    have corePred (v : Fin n) (hv : v ∈ core B) (hvx : Q.lt v x) : v ∈ corePart B J := by
      have h := hi.2 x (Finset.mem_insert_self _ _) v hv hvx
      rcases Finset.mem_insert.mp h with h | h
      · subst v
        exact False.elim ((@lt_irrefl _ Q.toPreorder x) hvx)
      · exact h
    have hlegal : legal Q J x := by
      refine (legal_iff hJ).mpr ⟨hxJ, ?_⟩
      intro v hvx
      by_cases hvB : v ∈ B
      · have hxs : x ∈ successors Q B v := by
          unfold successors
          exact Finset.mem_filter.mpr ⟨hx, hvx⟩
        cases hd : g v with
        | none =>
          rw [(hDeadline v hvB).2.1 hd] at hxs
          exact False.elim (Finset.notMem_empty _ hxs)
        | some d =>
          have hvd := (hDeadline v hvB).2.2 d hd
          have hdx : Q.le d x := ((hvd.2.2 x).mp hxs).2
          by_cases heq : d = x
          · subst d
            have hxUpper : x ∈ upperCore P B := by
              unfold upperCore
              exact Finset.mem_biUnion.mpr ⟨v, hvB, deadline_mem_successors P B g hg hvB hd⟩
            have hreleased : predecessors P B v ⊆ corePart B J := by
              rw [← hpre v hvB]
              intro u hu
              unfold predecessors at hu
              obtain ⟨huC, huv⟩ := Finset.mem_filter.mp hu
              exact corePred u huC (@lt_trans _ Q.toPreorder _ _ _ huv hvx)
            by_contra hvJ
            have hm : v ∈ available P B g J (some x) := mem_available.mpr ⟨hvB, hd, hreleased, hvJ⟩
            have hz' : (available P B g J (some x)).card = 0 := hz hxUpper
            exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨v, hm⟩)) hz'
          · have hdlt : Q.lt d x := @lt_of_le_of_ne _ Q d x hdx heq
            have hdJ := (Finset.mem_inter.mp (corePred d (deadline_mem_core P B g hg hvB hd) hdlt)).1
            exact hJ.2 d hdJ v (Finset.mem_univ _) hvd.1
      · exact (Finset.mem_inter.mp (corePred v (mem_core_iff.mpr hvB) hvx)).1
    refine ⟨hx, hlegal, Prod.ext ?_ ?_⟩
    · exact (corePart_insert hx).trans hI.symm
    · funext c
      apply Fin.ext
      have hc := (core_counts P Q B J g c x hx hJ hlegal hpre).2
      have ht := (hcounts c).2
      rw [hI] at ht
      simp only [snapshot_fst] at ht
      rw [← corePart_insert hx] at ht
      exact hc.trans ht.symm
  · rintro ⟨hx, hlegal, rfl⟩
    have hI := corePart_insert (J := J) hx
    refine ⟨hx, ?_, hI, ideal_corePart Q B (insert x J) hlegal.2, ?_, ?_⟩
    · exact fun h => hlegal.1 (Finset.mem_inter.mp h).1
    · intro _
      rw [snapshot_val, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hvB, hgv, _, hvJ⟩ := mem_available.mp hv
      exact hvJ ((legal_iff hJ).mp hlegal |>.2 v ((hDeadline v hvB).2.2 x hgv).1)
    · intro c
      exact core_counts P Q B J g c x hx hJ hlegal hpre

end CLEDPAudit

end

section


open CountingLinExt33 CountingLinExt33.Main
open scoped BigOperators

namespace CLEDPAudit

attribute [local instance] Classical.propDecidable

theorem split_available_moves {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (Q : PartialOrder (Fin n))
    (J : Finset (Fin n)) (t : DPState n) :
    (∑ v : Fin n, if (legal Q J v ∧ snapshot P B g (insert v J) = t) then (1 : ℕ) else 0) =
      (∑ c : Option (Fin n), (antiMoves P B g Q J c t).card) +
      ∑ v : Fin n, if (v ∈ core B ∧ legal Q J v ∧ snapshot P B g (insert v J) = t) then 1 else 0 := by
  classical
  simp_rw [antiMoves, Finset.card_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Option (Fin n))))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ B
  · by_cases hlegal : legal Q J v ∧ snapshot P B g (insert v J) = t
    · simp [hv, hlegal, core]
    · simp [hv, hlegal, core]
  · simp [hv, core]

theorem move_weights_from_local {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (J : Finset (Fin n)) (hJ : IdealOn (patternOrder P B g hg) Finset.univ J)
    (hanti : Antichain (patternOrder P B g hg) B)
    (hDeadline : ∀ v ∈ B,
      predecessors (patternOrder P B g hg) B v = predecessors P B v ∧
      (g v = none → successors (patternOrder P B g hg) B v = ∅) ∧
      ∀ y, g v = some y →
        (patternOrder P B g hg).lt v y ∧
        (∀ z ∈ successors P B v, z ≠ y → (patternOrder P B g hg).lt y z) ∧
        ∀ x, x ∈ successors (patternOrder P B g hg) B v ↔
          x ∈ core B ∧ (patternOrder P B g hg).le y x)
    (t : DPState n) :
    pushWeight (snapshot P B g) (microEdge (patternOrder P B g hg) J) t =
      dpEdge P B g hg (snapshot P B g J) t := by
  classical
  rw [push_microEdge P B g _ J hJ, split_available_moves]
  unfold dpEdge
  congr 1
  · apply Finset.sum_congr rfl
    intro c _
    exact antiMoves_card P B g _ J hJ hanti (fun v hv => (hDeadline v hv).1) c t
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hc : CoreStep P B g hg x (snapshot P B g J) t
    · have hr := (core_move P B g hg J hJ hDeadline x t).mp hc
      simp [hc, hr]
    · have hr := fun h => hc ((core_move P B g hg J hJ hDeadline x t).mpr h)
      simp only [if_neg hc, if_neg hr]

#print axioms move_weights_from_local
end CLEDPAudit

end

section


open CountingLinExt33.Main

namespace CLEDPAudit

/-- The core size and the total number released but no longer available. Signed
coordinates make the one-step equation valid even before restricting to reachable states. -/
noncomputable def stepRank {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (s : DPState n) : ℤ :=
  (s.1.card : ℤ) +
    ∑ c : Option (Fin n), ((released P B g s.1 c : ℤ) - (s.2 c).val)

theorem stepRank_initial {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) :
    stepRank P B g (dpInitial P B g) = 0 := by
  simp [stepRank, dpInitial]

theorem stepRank_antichain {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (s t : DPState n) (c : Option (Fin n))
    (hst : AntichainStep c s t) :
    stepRank P B g t = stepRank P B g s + 1 := by
  classical
  obtain ⟨_, hI, hdrop, hkeep⟩ := hst
  have hpoint (d : Option (Fin n)) :
      ((s.2 d).val : ℤ) = (t.2 d).val + (if d = c then (1 : ℤ) else 0) := by
    by_cases hd : d = c
    · subst d
      simp only [if_pos rfl]
      exact_mod_cast hdrop.symm
    · simp [hd, hkeep d hd]
  have hsum : (∑ d : Option (Fin n), ((s.2 d).val : ℤ)) =
      (∑ d : Option (Fin n), ((t.2 d).val : ℤ)) + 1 := by
    simp_rw [hpoint, Finset.sum_add_distrib]
    simp
  simp only [stepRank, hI, Finset.sum_sub_distrib]
  omega

theorem stepRank_core {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (s t : DPState n) (x : Fin n) (hst : CoreStep P B g hg x s t) :
    stepRank P B g t = stepRank P B g s + 1 := by
  classical
  obtain ⟨_, hx, hI, _, _, hq⟩ := hst
  have hcard : (t.1.card : ℤ) = (s.1.card : ℤ) + 1 := by
    rw [hI, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
  have hsum : (∑ c : Option (Fin n), ((released P B g t.1 c : ℤ) - (t.2 c).val)) =
      ∑ c : Option (Fin n), ((released P B g s.1 c : ℤ) - (s.2 c).val) := by
    apply Finset.sum_congr rfl
    intro c _
    obtain ⟨hm, he⟩ := hq c
    have hcast := congrArg (fun k : ℕ => (k : ℤ)) he
    rw [Nat.cast_add, Nat.cast_sub hm] at hcast
    omega
  unfold stepRank
  rw [hcard, hsum]
  omega

theorem stepRank_edge {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g) (s t : DPState n)
    (he : 0 < dpEdge P B g hg s t) :
    stepRank P B g t = stepRank P B g s + 1 := by
  classical
  by_cases hA : ∃ c, AntichainStep c s t
  · obtain ⟨c, hc⟩ := hA
    exact stepRank_antichain P B g s t c hc
  · have hzero : (∑ c : Option (Fin n), if AntichainStep c s t then (s.2 c).val else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      exact if_neg (fun hc => hA ⟨c, hc⟩)
    unfold dpEdge at he
    rw [hzero, zero_add] at he
    obtain ⟨x, _, hx⟩ := Finset.sum_pos_iff.mp he
    have hC : CoreStep P B g hg x s t := by
      by_contra hn
      simp [hn] at hx
    exact stepRank_core P B g hg s t x hC

theorem stepRank_of_positive_paths {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g) (l : ℕ) (t : DPState n)
    (ht : 0 < dpPaths P B g hg l t) :
    stepRank P B g t = (l : ℤ) := by
  classical
  induction l generalizing t with
  | zero =>
      have hinit : t = dpInitial P B g := by
        by_contra hn
        simp [dpPaths, hn] at ht
      subst t
      exact stepRank_initial P B g
  | succ l ih =>
      rw [dpPaths] at ht
      obtain ⟨s, _, hs⟩ := Finset.sum_pos_iff.mp ht
      rw [stepRank_edge P B g hg s t (Nat.pos_of_mul_pos_left hs),
        ih s (Nat.pos_of_mul_pos_right hs), Nat.cast_succ]

theorem stepRank_terminal {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) :
    stepRank P B g (dpTerminal B) = (n : ℤ) := by
  classical
  have hfun (c : Option (Fin n)) :
      released P B g (core B) c = (B.filter (fun v => g v = c)).card := by
    unfold released
    congr 1
    ext v
    have hv : predecessors P B v ⊆ core B := by unfold predecessors; exact Finset.filter_subset _ _
    simp [hv]
  have hsum : (∑ c : Option (Fin n), released P B g (core B) c) = B.card := by
    simp_rw [hfun]
    exact (Finset.card_eq_sum_card_fiberwise
      (f := g) (s := B) (t := Finset.univ) (by simp)).symm
  have hB : B.card ≤ n := by simpa using Finset.card_le_univ B
  have hcore : (core B).card = n - B.card := by
    unfold core
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B)]
    simp
  simp only [stepRank, dpTerminal, Fin.val_zero, Nat.cast_zero, sub_zero]
  rw [← Nat.cast_sum, hsum, hcore, Nat.cast_sub hB]
  omega

theorem length_clause (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (_hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
    ∀ l : ℕ, l ≠ n → dpPaths P B g hg l (dpTerminal B) = 0 := by
  intro l hl
  apply Nat.eq_zero_of_not_pos
  intro hp
  apply hl
  have hlen := (stepRank_of_positive_paths P B g hg l (dpTerminal B) hp).symm.trans
    (stepRank_terminal P B g)
  exact_mod_cast hlen

end CLEDPAudit

end

section


open CountingLinExt33.Main

namespace CLEDPAudit

theorem snapshot_initial {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) :
    snapshot P B g ∅ = dpInitial P B g := by
  classical
  apply Prod.ext
  · simp [corePart, dpInitial]
  · funext c
    apply Fin.ext
    simp [available, corePart, dpInitial, released]

theorem snapshot_terminal_iff {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (J : Finset (Fin n)) :
    snapshot P B g J = dpTerminal B ↔ J = Finset.univ := by
  classical
  constructor
  · intro ht
    have hc : corePart B J = core B := congrArg Prod.fst ht
    have hval (c : Option (Fin n)) : (available P B g J c).card = 0 := by
      have h := congrArg (fun s : DPState n => (s.2 c).val) ht
      simpa [dpTerminal] using h
    apply Finset.eq_univ_of_forall
    intro v
    by_cases hv : v ∈ B
    · by_contra hm
      have hpre : predecessors P B v ⊆ corePart B J := by
        rw [hc]
        exact Finset.filter_subset _ _
      have ha : v ∈ available P B g J (g v) :=
        mem_available.mpr ⟨hv, rfl, hpre, hm⟩
      have hpos := Finset.card_pos.mpr ⟨v, ha⟩
      rw [hval (g v)] at hpos
      exact Nat.not_lt_zero _ hpos
    · have hvc : v ∈ core B := by simp [core, hv]
      exact (mem_corePart.mp (hc.symm ▸ hvc)).1
  · rintro rfl
    apply Prod.ext
    · simp [corePart, dpTerminal]
    · funext c
      apply Fin.ext
      simp [available, dpTerminal]

end CLEDPAudit

end

section
namespace DeadlineReplay


open CountingLinExt33 CountingLinExt33.Main

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
    Antichain (patternOrder P B g hg) B ∧
    ∀ v ∈ B,
      predecessors (patternOrder P B g hg) B v = predecessors P B v ∧
      (g v = none → successors (patternOrder P B g hg) B v = ∅) ∧
      ∀ y, g v = some y →
        (patternOrder P B g hg).lt v y ∧
        (∀ z ∈ successors P B v, z ≠ y → (patternOrder P B g hg).lt y z) ∧
        ∀ x, x ∈ successors (patternOrder P B g hg) B v ↔
          x ∈ core B ∧ (patternOrder P B g hg).le y x := by
  classical
  let Q := patternOrder P B g hg
  let A := augmented P B g
  have ltQ {x y : Fin n} : Q.lt x y ↔ Relation.TransGen A x y := by
    change ((x = y ∨ Relation.TransGen A x y) ∧ ¬ (y = x ∨ Relation.TransGen A y x)) ↔ _
    constructor
    · rintro ⟨he | hp, hn⟩
      · exact False.elim (hn (Or.inl he.symm))
      · exact hp
    · intro hp
      refine ⟨Or.inr hp, ?_⟩
      rintro (he | hback)
      · exact hg.2 x (he ▸ hp)
      · exact hg.2 x (hp.trans hback)
  have pass {x y : Fin n} (h : A x y) : Q.le x y := Or.inr (Relation.TransGen.single h)
  have pred {v x : Fin n} (O : PartialOrder (Fin n)) :
      x ∈ predecessors O B v ↔ x ∈ core B ∧ O.lt x v := by
    rw [predecessors, Finset.mem_filter]
  have succ {v x : Fin n} (O : PartialOrder (Fin n)) :
      x ∈ successors O B v ↔ x ∈ core B ∧ O.lt v x := by
    rw [successors, Finset.mem_filter]
  have deadline {v y : Fin n} (he : g v = some y) : y ∈ successors P B v := by
    have both : v ∈ B ∧ (successors P B v).Nonempty := by
      by_contra hn
      have hnone := (hg.1 v).2 (not_and_or.mp hn)
      rw [he] at hnone
      contradiction
    obtain ⟨w, hw, hew⟩ := (hg.1 v).1 both
    rw [he] at hew
    exact (Option.some.inj hew).symm ▸ hw
  have lastEdge {x y : Fin n} (h : A x y)
      (hy : ∃ b ∈ B, P.le y b) : P.lt x y := by
    rcases h with h | ⟨w, hw, _, hys, _⟩
    · exact h
    · obtain ⟨b, hb, hyb⟩ := hy
      exact False.elim (hB w hw b hb
        (@lt_of_lt_of_le _ P.toPreorder w y b ((succ P).mp hys).2 hyb))
  have back {x y : Fin n} (path : Relation.TransGen A x y) :
      (∃ b ∈ B, P.le y b) → P.lt x y := by
    induction path with
    | single h => exact lastEdge h
    | @tail z y _ hz ih =>
      intro hbelow
      have hzy := lastEdge hz hbelow
      obtain ⟨b, hb, hyb⟩ := hbelow
      have hzb := P.le_trans z y b (@le_of_lt _ P.toPreorder z y hzy) hyb
      exact @lt_trans _ P.toPreorder x z y (ih ⟨b,hb,hzb⟩) hzy
  have toB {x v : Fin n} (hv : v ∈ B) : Q.lt x v ↔ P.lt x v := by
    constructor
    · intro hxv
      exact back (ltQ.mp hxv) ⟨v, hv, P.le_refl v⟩
    · intro hxv
      exact ltQ.mpr (Relation.TransGen.single (Or.inl hxv))
  have firstEdge {v z : Fin n} (hv : v ∈ B) (h : A v z) : z ∈ successors P B v := by
    rcases h with h | ⟨_, _, hd, _, _⟩
    · have hz : z ∉ B := fun hz => hB v hv z hz h
      exact (succ P).mpr ⟨by simp [core, hz], h⟩
    · have hv' : v ∈ core B := (succ P).mp (deadline hd) |>.1
      exact False.elim ((Finset.mem_sdiff.mp hv').2 hv)
  have first (v : Fin n) (hv : v ∈ B) {x : Fin n} (path : Relation.TransGen A v x) :
      ∃ z ∈ successors P B v, Q.le z x := by
    induction path with
    | @single x h => exact ⟨x, firstEdge hv h, Q.le_refl x⟩
    | @tail z x _ hzx ih =>
      obtain ⟨w, hw, hwz⟩ := ih
      exact ⟨w, hw, Q.le_trans w z x hwz (pass hzx)⟩
  change Antichain Q B ∧ _
  refine ⟨fun u hu v hv h => hB u hu v hv ((toB hv).mp h), ?_⟩
  intro v hv
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [pred, toB hv]
  · intro he
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨z, hz, _⟩ := first v hv (ltQ.mp ((succ Q).mp hx).2)
    obtain ⟨w, _, hw⟩ := (hg.1 v).1 ⟨hv, ⟨z, hz⟩⟩
    rw [he] at hw
    contradiction
  · intro y he
    have hyv : P.lt v y := ((succ P).mp (deadline he)).2
    have hvy : Q.lt v y := ltQ.mpr (Relation.TransGen.single (Or.inl hyv))
    have yBefore : ∀ z ∈ successors P B v, z ≠ y → Q.lt y z := by
      intro z hz hn
      exact ltQ.mpr (Relation.TransGen.single (Or.inr ⟨v, hv, he, hz, Ne.symm hn⟩))
    refine ⟨hvy, yBefore, ?_⟩
    intro x
    rw [succ]
    constructor
    · rintro ⟨hx, h⟩
      obtain ⟨z, hz, hzX⟩ := first v hv (ltQ.mp h)
      have hyz : Q.le y z := by
        by_cases heq : z = y
        · subst z
          exact Q.le_refl y
        · exact @le_of_lt _ Q.toPreorder y z (yBefore z hz heq)
      exact ⟨hx, Q.le_trans y z x hyz hzX⟩
    · rintro ⟨hx, hyx⟩
      exact ⟨hx, @lt_of_lt_of_le _ Q.toPreorder v y x hvy hyx⟩

end DeadlineReplay
end

section
namespace OrdinaryReplay


open CountingLinExt33.Main
open CountingLinExt33

private abbrev Extensions {n : ℕ} (P : PartialOrder (Fin n)) (I : Finset (Fin n)) (m : ℕ) :=
  {e : I ≃ Fin m // ∀ a b : I, P.lt a.1 b.1 → e a < e b}

private theorem mem_maximums {n : ℕ} (P : PartialOrder (Fin n)) (I : Finset (Fin n))
    (v : Fin n) : v ∈ maxElems P I ↔ v ∈ I ∧ ∀ w ∈ I, ¬ P.lt v w := by
  classical
  simp [maxElems]

private theorem induced_ext_empty {n : ℕ} (P : PartialOrder (Fin n)) :
    inducedExtensionCount P ∅ = 1 := by
  change Nat.card (Extensions P ∅ 0) = 1
  apply Nat.card_eq_one_iff_exists.2
  let e : (∅ : Finset (Fin n)) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  refine ⟨⟨e, fun a => isEmptyElim a⟩, fun s => ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  exact fun a => isEmptyElim a

private theorem induced_ext_univ {n : ℕ} (P : PartialOrder (Fin n)) :
    inducedExtensionCount P Finset.univ = extensionCount P := by
  classical
  let all : Finset (Fin n) := Finset.univ
  let inclusion : all ≃ Fin n := Equiv.subtypeUnivEquiv (Finset.mem_univ)
  let ranks : Fin all.card ≃o Fin (Fintype.card (Fin n)) := Fin.castOrderIso Finset.card_univ
  change Nat.card (Extensions P all all.card) = Nat.card ↥(@FCP.Order.LinearExtensions _ _ P)
  let map : (all ≃ Fin all.card) ≃ (Fin n ≃ Fin (Fintype.card (Fin n))) :=
    Equiv.equivCongr inclusion ranks.toEquiv
  apply Nat.card_congr
  apply Equiv.subtypeEquiv map
  intro e
  change (∀ a b : all, P.lt a.1 b.1 → e a < e b) ↔
    map e ∈ @FCP.Order.LinearExtensions (Fin n) _ P
  constructor
  · intro he x y hxy
    rcases @lt_or_eq_of_le _ P x y hxy with hlt | rfl
    · exact ranks.monotone (he ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩ hlt).le
    · exact le_rfl
  · intro he a b hab
    obtain ⟨hle, hnle⟩ := (P.lt_iff_le_not_ge a.1 b.1).1 hab
    have h : e a ≤ e b := ranks.le_iff_le.1 (he a.1 b.1 hle)
    exact lt_of_le_of_ne h (fun h => hnle (congrArg Subtype.val (e.injective h) ▸ P.le_refl a.1))

private noncomputable def lastVertex {n m : ℕ} (P : PartialOrder (Fin n))
    (I : Finset (Fin n)) (e : Extensions P I (m+1)) : maxElems P I := by
  classical
  let a := e.1.symm (Fin.last m)
  refine ⟨a.1, (mem_maximums P I a.1).2 ⟨a.2, ?_⟩⟩
  intro b hb hab
  have hlt := e.2 a ⟨b, hb⟩ hab
  have he : e.1 a = Fin.last m := e.1.apply_symm_apply _
  rw [he] at hlt
  exact (Fin.not_lt.2 (Fin.le_last _)) hlt

private noncomputable def eraseLastEquiv {n m : ℕ} (P : PartialOrder (Fin n))
    (I : Finset (Fin n)) (hI : I.card = m + 1) (v : maxElems P I) :
    {e : Extensions P I (m+1) // lastVertex P I e = v} ≃
      Extensions P (I.erase v.1) m := by
  classical
  let a : I := ⟨v.1, ((mem_maximums P I v.1).1 v.2).1⟩
  let lift (x : I.erase v.1) : I := ⟨x.1, Finset.mem_of_mem_erase x.2⟩
  have herase : (I.erase v.1).card = m := by
    rw [Finset.card_erase_of_mem a.2, hI]
    omega
  have last_iff (e : Extensions P I (m+1)) :
      lastVertex P I e = v ↔ e.1 a = Fin.last m := by
    constructor
    · intro h
      have h' : e.1.symm (Fin.last m) = a := Subtype.ext (congrArg (fun u : maxElems P I => u.val) h)
      rw [← h', e.1.apply_symm_apply]
    · intro h
      apply Subtype.ext
      change (e.1.symm (Fin.last m)).val = a.val
      rw [← h, e.1.symm_apply_apply]
  let source := {e : Extensions P I (m+1) // lastVertex P I e = v}
  let restrict (e : source) (x : I.erase v.1) : Fin m :=
    ⟨(e.1.1 (lift x)).val, by
      have hne : e.1.1 (lift x) ≠ Fin.last m := fun h =>
        (Finset.ne_of_mem_erase x.2) (congrArg Subtype.val (e.1.1.injective
          (h.trans ((last_iff e.1).1 e.2).symm)))
      have hlt := lt_of_le_of_ne (Fin.le_last (e.1.1 (lift x))) hne
      exact hlt⟩
  let drop (e : source) : Extensions P (I.erase v.1) m := by
    have hi : Function.Injective (restrict e) := by
      intro x y h
      have hσ : e.1.1 (lift x) = e.1.1 (lift y) := Fin.ext (congrArg (fun j : Fin m => j.val) h)
      exact Subtype.ext (congrArg (fun u : I => u.val) (e.1.1.injective hσ))
    have heq : Fintype.card ↥(I.erase v.1) = Fintype.card (Fin m) := by rw [Fintype.card_coe, herase, Fintype.card_fin]
    refine ⟨Equiv.ofBijective (restrict e)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨hi, heq⟩), ?_⟩
    intro x y h
    exact e.1.2 (lift x) (lift y) h
  have drop_apply (e : source) (x : I.erase v.1) :
      ((drop e).1 x).castSucc = e.1.1 (lift x) := rfl
  let extend (e : Extensions P (I.erase v.1) m) (x : I) : Fin (m+1) :=
    if h : x.1 = v.1 then Fin.last m
    else (e.1 ⟨x.1, Finset.mem_erase.2 ⟨h, x.2⟩⟩).castSucc
  have extend_lift (e : Extensions P (I.erase v.1) m) (x : I.erase v.1) :
      extend e (lift x) = (e.1 x).castSucc := by simp [extend, lift, Finset.ne_of_mem_erase x.2]
  have extend_last (e : Extensions P (I.erase v.1) m) :
      extend e a = Fin.last m := dif_pos rfl
  have decompose (x : I) : x = a ∨ ∃ y, lift y = x := by
    by_cases hx : x.1 = v.1
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr ⟨⟨x.1, Finset.mem_erase.2 ⟨hx, x.2⟩⟩, rfl⟩
  let append (e : Extensions P (I.erase v.1) m) : source := by
    have hi : Function.Injective (extend e) := by
      intro x y h
      rcases decompose x with rfl | ⟨x, rfl⟩ <;> rcases decompose y with rfl | ⟨y, rfl⟩
      · rfl
      · rw [extend_last, extend_lift] at h
        exact (Fin.ne_of_lt (Fin.castSucc_lt_last (e.1 y)) h.symm).elim
      · rw [extend_lift, extend_last] at h
        exact (Fin.ne_of_lt (Fin.castSucc_lt_last (e.1 x)) h).elim
      · rw [extend_lift, extend_lift] at h
        exact congrArg lift (e.1.injective (Fin.castSucc_injective _ h))
    have heq : Fintype.card ↥I = Fintype.card (Fin (m+1)) := by simp [hI]
    let e' := Equiv.ofBijective (extend e) ((Fintype.bijective_iff_injective_and_card _).2 ⟨hi, heq⟩)
    have hlt : ∀ x y : I, P.lt x.1 y.1 → e' x < e' y := by
      intro x y hxy
      change extend e x < extend e y
      rcases decompose x with rfl | ⟨x, rfl⟩
      · exact (((mem_maximums P I v.1).1 v.2).2 y.1 y.2 hxy).elim
      · rcases decompose y with rfl | ⟨y, rfl⟩
        · rw [extend_lift, extend_last]
          exact Fin.castSucc_lt_last _
        · rw [extend_lift, extend_lift]
          exact Fin.castSucc_lt_castSucc_iff.2 (e.2 x y hxy)
    exact ⟨⟨e', hlt⟩, (last_iff ⟨e', hlt⟩).2 (extend_last e)⟩
  refine ⟨drop, append, ?_, ?_⟩
  · intro e
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change extend (drop e) x = e.1.1 x
    rcases decompose x with rfl | ⟨x, rfl⟩
    · rw [extend_last, (last_iff e.1).1 e.2]
    · rw [extend_lift, drop_apply]
  · intro e
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Fin.castSucc_injective m
    rw [drop_apply]
    exact extend_lift e x

private theorem induced_ext_recurrence {n : ℕ} (P : PartialOrder (Fin n))
    (I : Finset (Fin n)) (hI : I.Nonempty) :
    inducedExtensionCount P I = ∑ v ∈ maxElems P I, inducedExtensionCount P (I.erase v) := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.2 hI))
  have hm' : I.card = m+1 := hm
  let e := Equiv.sigmaFiberEquiv (lastVertex (m := m) P I)
  let : Fintype (Extensions P I (m+1)) := Fintype.ofFinite _
  let : (v : maxElems P I) →
      Fintype {e : Extensions P I (m+1) // lastVertex P I e = v} := fun _ => Fintype.ofFinite _
  have hc := Fintype.card_congr e
  rw [Fintype.card_sigma] at hc
  have hcount : inducedExtensionCount P I = Nat.card (Extensions P I (m+1)) := by
    change Nat.card (Extensions P I I.card) = _
    rw [hm']
  rw [hcount, Nat.card_eq_fintype_card, ← hc]
  trans ∑ v : maxElems P I, inducedExtensionCount P (I.erase v.1)
  · apply Finset.sum_congr rfl
    intro v _
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (eraseLastEquiv P I hm' v)]
    change Nat.card (Extensions P (I.erase v.1) m) =
      Nat.card (Extensions P (I.erase v.1) (I.erase v.1).card)
    have hv := ((mem_maximums P I v.1).1 v.2).1
    rw [Finset.card_erase_of_mem hv, hm', Nat.add_sub_cancel]
  · exact Finset.sum_coe_sort (s := maxElems P I) (f := fun v => inducedExtensionCount P (I.erase v))

theorem solution (n : ℕ) (P : PartialOrder (Fin n))
    (F : Finset (Fin n) → ℕ) (h0 : F ∅ = 1)
    (hrec : ∀ I : Finset (Fin n), IdealOn P Finset.univ I → I.Nonempty →
      F I = ∑ v ∈ maxElems P I, F (I.erase v)) :
    (∀ I : Finset (Fin n), IdealOn P Finset.univ I → F I = inducedExtensionCount P I) ∧
    F Finset.univ = extensionCount P := by
  classical
  have heq (I : Finset (Fin n)) : IdealOn P Finset.univ I → F I = inducedExtensionCount P I := by
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      intro hI
      by_cases hne : I.Nonempty
      · rw [hrec I hI hne, induced_ext_recurrence P I hne]
        apply Finset.sum_congr rfl
        intro v hv
        obtain ⟨hvI, hmax⟩ := (mem_maximums P I v).1 hv
        refine ih _ (Finset.erase_ssubset hvI) ⟨Finset.subset_univ _, ?_⟩
        intro b hb a ha hab
        obtain ⟨hbv, hbI⟩ := Finset.mem_erase.1 hb
        exact Finset.mem_erase.2 ⟨fun h => hmax b hbI (h ▸ hab), hI.2 b hbI a ha hab⟩
      · have hnil := Finset.not_nonempty_iff_eq_empty.1 hne
        rw [hnil, h0, induced_ext_empty]
  exact ⟨heq, (heq Finset.univ ⟨Finset.Subset.rfl, fun _ _ _ ha _ => ha⟩).trans (induced_ext_univ P)⟩

end OrdinaryReplay
end

section


open CountingLinExt33 CountingLinExt33.Main
open scoped BigOperators

namespace CLEDPAudit

theorem lemma_5_checked (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
    (∀ l : ℕ, l ≠ n → dpPaths P B g hg l (dpTerminal B) = 0) ∧
      dpPaths P B g hg n (dpTerminal B) = extensionCount (patternOrder P B g hg) := by
  classical
  refine ⟨length_clause n P B hB g hg, ?_⟩
  let Q := patternOrder P B g hg
  obtain ⟨hanti, hdeadline⟩ := DeadlineReplay.solution n P B hB g hg
  have hdp := dpPaths_as_pushWeight P B g hg (snapshot_initial P B g)
    (fun J hJ t => move_weights_from_local P B g hg J hJ hanti hdeadline t)
  rw [hdp, terminal_mass P B g Q n (snapshot_terminal_iff P B g)]
  let F : Finset (Fin n) → ℕ := fun J => microPaths Q J.card J
  have h0 : F ∅ = 1 := by simp [F, microPaths]
  have hrec (J : Finset (Fin n)) (hJ : IdealOn Q Finset.univ J) (hn : J.Nonempty) :
      F J = ∑ v ∈ maxElems Q J, F (J.erase v) := micro_order_recurrence Q J hJ hn
  have heq := (OrdinaryReplay.solution n Q F h0 hrec).2
  simpa only [F, Finset.card_univ, Fintype.card_fin] using heq

#print axioms lemma_5_checked
end CLEDPAudit

end

open CountingLinExt33.Main
theorem _root_.CLEDPAudit.SumKernel.lemma5Proof (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
    (∀ l : ℕ, l ≠ n → dpPaths P B g hg l (dpTerminal B) = 0) ∧
      dpPaths P B g hg n (dpTerminal B) = extensionCount (patternOrder P B g hg) :=
  CLEDPAudit.lemma_5_checked n P B hB g hg

end

section
namespace CLEDPAudit.SumEq5


open CountingLinExt33.Main
open CountingLinExt33

private noncomputable def firstPattern {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) (v : Fin n) : Option (Fin n) := by
  classical
  exact if h : v ∈ B ∧ (successors P B v).Nonempty then
    some (rank.symm (((successors P B v).image rank).min' (h.2.image rank)))
  else none

private theorem first_spec {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) {v : Fin n}
    (h : v ∈ B ∧ (successors P B v).Nonempty) :
    ∃ y ∈ successors P B v, firstPattern P B rank v = some y ∧
      ∀ z ∈ successors P B v, rank y ≤ rank z := by
  classical
  let S := successors P B v
  let x := (S.image rank).min' (h.2.image rank)
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image rank) (h.2.image rank))
  refine ⟨y, hy, ?_, fun z hz => ?_⟩
  · rw [firstPattern, dif_pos h, ← hyx, Equiv.symm_apply_apply]
  · rw [hyx]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem rank hz)

private theorem first_none {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) {v : Fin n}
    (h : v ∉ B ∨ ¬ (successors P B v).Nonempty) :
    firstPattern P B rank v = none := by
  classical
  rw [firstPattern, dif_neg]
  exact fun hv => h.elim (fun hb => hb hv.1) (fun hs => hs hv.2)

private theorem first_isPattern {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) : IsPattern P B (firstPattern P B rank) :=
  fun _ => ⟨fun h => let ⟨y, hy, heq, _⟩ := first_spec P B rank h; ⟨y, hy, heq⟩,
    first_none P B rank⟩

private theorem first_le {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k) {v y z : Fin n}
    (hv : v ∈ B) (hy : firstPattern P B rank v = some y) (hz : z ∈ successors P B v) :
    rank y ≤ rank z := by
  obtain ⟨a, _, ha, hmin⟩ := first_spec P B rank ⟨hv, ⟨z, hz⟩⟩
  obtain rfl := Option.some.inj (hy.symm.trans ha)
  exact hmin z hz

private theorem path_lt {n k : ℕ} {r : Fin n → Fin n → Prop} (rank : Fin n ≃ Fin k)
    (hr : ∀ x y, r x y → rank x < rank y) {x y : Fin n} (h : Relation.TransGen r x y) :
    rank x < rank y := by
  induction h with
  | single h => exact hr _ _ h
  | tail _ h ih => exact ih.trans (hr _ _ h)

private theorem first_compatible {n k : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (rank : Fin n ≃ Fin k)
    (hp : ∀ x y, P.lt x y → rank x < rank y) : Compatible P B (firstPattern P B rank) := by
  refine ⟨first_isPattern P B rank, fun x h => (lt_irrefl (rank x)) (path_lt rank ?_ h)⟩
  intro a b hab
  rcases hab with hab | ⟨v, hv, ha, hb, hne⟩
  · exact hp _ _ hab
  · exact lt_of_le_of_ne (first_le P B rank hv ha hb) (fun he => hne (rank.injective he))

private theorem lt_of_edge {n : ℕ} {r : Fin n → Fin n → Prop}
    (h : ∀ x, ¬ Relation.TransGen r x x) {x y : Fin n} (hxy : r x y) :
    (reachOrder r h).lt x y := by
  have hp := Relation.TransGen.single hxy
  refine ⟨Or.inr hp, ?_⟩
  rintro (rfl | hyx)
  · exact h _ hp
  · exact h x (hp.trans hyx)

private theorem extension_lt {n : ℕ} {P : PartialOrder (Fin n)}
    {π : Fin n ≃ Fin (Fintype.card (Fin n))}
    (hπ : π ∈ @FCP.Order.LinearExtensions (Fin n) _ P)
    {x y : Fin n} (hxy : P.lt x y) : π x < π y := by
  obtain ⟨hle, hnle⟩ := (P.lt_iff_le_not_ge x y).1 hxy
  exact lt_of_le_of_ne (hπ x y hle) (fun he => hnle ((π.injective he) ▸ P.le_refl x))

theorem _root_.CLEDPAudit.SumEq5.eq5Proof (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n)) (_hB : Antichain P B) :
    (∀ π ∈ @FCP.Order.LinearExtensions (Fin n) _ P,
        ∃! g : Fin n → Option (Fin n), Compatible P B g ∧ PlacesFirst P B g π) ∧
    (∀ (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
        (π : Fin n ≃ Fin (Fintype.card (Fin n))),
        π ∈ @FCP.Order.LinearExtensions (Fin n) _ (patternOrder P B g hg) ↔
          π ∈ @FCP.Order.LinearExtensions (Fin n) _ P ∧ PlacesFirst P B g π) ∧
    extensionCount P =
      patternSum P B (fun g hg => extensionCount (patternOrder P B g hg)) := by
  classical
  have unique (π : Fin n ≃ Fin (Fintype.card (Fin n)))
      (hπ : π ∈ @FCP.Order.LinearExtensions (Fin n) _ P) :
      ∃! g : Fin n → Option (Fin n), Compatible P B g ∧ PlacesFirst P B g π := by
    refine ⟨firstPattern P B π, ⟨first_compatible P B π (fun _ _ => extension_lt hπ), ?_⟩, ?_⟩
    · intro v hv y hy z hz
      exact first_le P B π hv hy hz
    · intro g hg
      funext v
      by_cases hv : v ∈ B ∧ (successors P B v).Nonempty
      · obtain ⟨y, hy, hey⟩ := (hg.1.1 v).1 hv
        obtain ⟨z, hz, hez, hmin⟩ := first_spec P B π hv
        have he : y = z := π.injective (le_antisymm (hg.2 v hv.1 y hey z hz) (hmin y hy))
        rw [hey, hez, he]
      · have hv' : v ∉ B ∨ ¬ (successors P B v).Nonempty := not_and_or.1 hv
        rw [(hg.1.1 v).2 hv', first_none P B π hv']
  have fiber (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
      (π : Fin n ≃ Fin (Fintype.card (Fin n))) :
      π ∈ @FCP.Order.LinearExtensions (Fin n) _ (patternOrder P B g hg) ↔
        π ∈ @FCP.Order.LinearExtensions (Fin n) _ P ∧ PlacesFirst P B g π := by
    constructor
    · intro hπ
      constructor
      · intro x y hxy
        rcases @lt_or_eq_of_le _ P x y hxy with hlt | rfl
        · exact (extension_lt hπ (lt_of_edge hg.2 (Or.inl hlt))).le
        · exact le_rfl
      · intro v hv y hy z hz
        by_cases h : y = z
        · exact h ▸ le_rfl
        · exact (extension_lt hπ (lt_of_edge hg.2 (Or.inr ⟨v, hv, hy, hz, h⟩))).le
    · rintro ⟨hπ, hfirst⟩ x y hxy
      rcases hxy with rfl | hxy
      · exact le_rfl
      · apply (path_lt π ?_ hxy).le
        intro a b hab
        rcases hab with hab | ⟨v, hv, ha, hb, hne⟩
        · exact extension_lt hπ hab
        · exact lt_of_le_of_ne (hfirst v hv a ha b hb) (fun he => hne (π.injective he))
  refine ⟨unique, fiber, ?_⟩
  let Patterns := {g : Fin n → Option (Fin n) // Compatible P B g}
  let Extensions := ↥(@FCP.Order.LinearExtensions (Fin n) _ P)
  let Fiber (g : Patterns) := ↥(@FCP.Order.LinearExtensions (Fin n) _ (patternOrder P B g.1 g.2))
  let forget (s : (g : Patterns) × Fiber g) : Extensions :=
    ⟨s.2.1, ((fiber s.1.1 s.1.2 s.2.1).1 s.2.2).1⟩
  have hbij : Function.Bijective forget := by
    constructor
    · rintro ⟨g, x⟩ ⟨g', y⟩ he
      have hxy : x.val = y.val := congrArg Subtype.val he
      have hx := ((fiber g.1 g.2 x.1).1 x.2)
      have hy := ((fiber g'.1 g'.2 y.1).1 y.2)
      obtain ⟨w, _, hw⟩ := unique x.1 hx.1
      have heq : g = g' := Subtype.ext ((hw g.1 ⟨g.2, hx.2⟩).trans
        (hw g'.1 ⟨g'.2, hxy.symm ▸ hy.2⟩).symm)
      cases heq
      exact congrArg (Sigma.mk g) (Subtype.ext hxy)
    · intro x
      obtain ⟨g, hg, _⟩ := unique x.1 x.2
      exact ⟨⟨⟨g, hg.1⟩, ⟨x.1, (fiber g hg.1 x.1).2 ⟨x.2, hg.2⟩⟩⟩, rfl⟩
  let : (g : Patterns) → Fintype (Fiber g) := fun _ => Fintype.ofFinite _
  let : Fintype Extensions := Fintype.ofFinite _
  have hcard := Fintype.card_congr (Equiv.ofBijective forget hbij)
  rw [Fintype.card_sigma] at hcard
  change Nat.card Extensions = patternSum P B (fun g hg => Nat.card (Fiber ⟨g, hg⟩))
  unfold patternSum
  simpa only [Nat.card_eq_fintype_card] using hcard.symm

end CLEDPAudit.SumEq5
end

section


open CountingLinExt33 CountingLinExt33.Main

namespace CLEDPAudit

/-- Sum the per-pattern path-weight equalities using the counting clause of Equation (5). -/
theorem deadline_dp_count_of_clauses (n : ℕ) (P : PartialOrder (Fin n))
    (B : Finset (Fin n))
    (hcount : ∀ (g : Fin n → Option (Fin n)) (hg : Compatible P B g),
      dpPaths P B g hg n (dpTerminal B) = extensionCount (patternOrder P B g hg))
    (heq5 : extensionCount P =
      patternSum P B (fun g hg => extensionCount (patternOrder P B g hg))) :
    deadlineCount P B = extensionCount P := by
  unfold deadlineCount
  rw [heq5]
  congr 1
  funext g hg
  exact hcount g hg

#print axioms deadline_dp_count_of_clauses

end CLEDPAudit

end

open CountingLinExt33 CountingLinExt33.Main in
theorem _root_.CLEDPAudit.countWordsAcceptedDeadlineCount (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) : deadlineCount P B = extensionCount P :=
  CLEDPAudit.deadline_dp_count_of_clauses n P B
    (fun g hg => (CLEDPAudit.SumKernel.lemma5Proof n P B hB g hg).2)
    (CLEDPAudit.SumEq5.eq5Proof n P B hB).2.2

end

section -- DeadlineCountWords


open CountingLinExt33 CountingLinExt33.Main
open scoped BigOperators

namespace CLEDPAudit

/-- The labelled transitions out of an ideal use distinct elements outside it.
This also bounds the zero outgoing weight from a non-ideal. -/
theorem microEdge_outgoing_le {n : ℕ} (Q : PartialOrder (Fin n)) (J : Finset (Fin n)) :
    (∑ K : Finset (Fin n), microEdge Q J K) ≤ n - J.card := by
  classical
  unfold microEdge
  rw [Finset.sum_comm]
  calc
    _ = ∑ v : Fin n, if IdealOn Q Finset.univ J ∧ legal Q J v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [← and_assoc]
      by_cases hv : IdealOn Q Finset.univ J ∧ legal Q J v <;> simp [hv]
    _ ≤ ∑ v : Fin n, if v ∉ J then 1 else 0 := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : IdealOn Q Finset.univ J ∧ legal Q J v
      · simp [hv, hv.2.1]
      · simp [hv]
    _ = n - J.card := by
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ.filter fun v : Fin n => v ∉ J) = Finset.univ \ J := by
        ext v
        simp
      rw [hfilter]
      simp [Finset.card_sdiff_of_subset (Finset.subset_univ J)]

/-- The total count of labelled length-`l` ideal prefixes is at most
the number of injective words of that length. -/
theorem microPaths_mass_le_descFactorial {n : ℕ} (Q : PartialOrder (Fin n)) (l : ℕ) :
    (∑ J : Finset (Fin n), microPaths Q l J) ≤ n.descFactorial l := by
  classical
  induction l with
  | zero =>
      simp [microPaths]
  | succ l ih =>
      rw [Nat.descFactorial_succ]
      calc
        _ = ∑ J : Finset (Fin n), microPaths Q l J *
            (∑ K : Finset (Fin n), microEdge Q J K) := by
          simp only [microPaths_step]
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ ≤ ∑ J : Finset (Fin n), microPaths Q l J * (n - l) := by
          apply Finset.sum_le_sum
          intro J _
          by_cases hJ : microPaths Q l J = 0
          · simp [hJ]
          · apply Nat.mul_le_mul_left
            rw [← (microPaths_nonzero_support Q l J hJ).2]
            exact microEdge_outgoing_le Q J
        _ = (n - l) * ∑ J : Finset (Fin n), microPaths Q l J := by
          rw [← Finset.sum_mul, Nat.mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ ih

/-- Summing over a finite state projection preserves total mass. -/
private theorem sum_pushWeight {α β : Type*} [Fintype α] [Fintype β]
    (proj : α → β) (mass : α → ℕ) :
    (∑ t : β, pushWeight proj mass t) = ∑ J : α, mass J := by
  classical
  unfold pushWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.sum_eq_single (proj J)]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

/-- On every layer the published state counts are the pushforward of the
labelled-prefix counts. This reuses the accepted Lemma 5's edge-fibre identity. -/
theorem dpPaths_eq_pushWeight {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (l : ℕ) (t : DPState n) :
    dpPaths P B g hg l t =
      pushWeight (snapshot P B g) (microPaths (patternOrder P B g hg) l) t := by
  obtain ⟨hanti, hdeadline⟩ := DeadlineReplay.solution n P B hB g hg
  exact dpPaths_as_pushWeight P B g hg (snapshot_initial P B g)
    (fun J hJ t => move_weights_from_local P B g hg J hJ hanti hdeadline t) l t

/-- Summing the published deadline counts over all states preserves the labelled-prefix mass. -/
theorem dpPaths_mass_eq_microPaths {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) (l : ℕ) :
    (∑ t : DPState n, dpPaths P B g hg l t) =
      ∑ J : Finset (Fin n), microPaths (patternOrder P B g hg) l J := by
  simp only [dpPaths_eq_pushWeight P B hB g hg, sum_pushWeight]

/-- A positive state at depth `l` has at most `n-l` outgoing moves,
counted with the exact published transition multiplicities. -/
theorem dpEdge_outgoing_le_of_positive_paths {n l : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (hB : Antichain P B) (g : Fin n → Option (Fin n))
    (hg : Compatible P B g) (s : DPState n) (hs : 0 < dpPaths P B g hg l s) :
    (∑ t : DPState n, dpEdge P B g hg s t) ≤ n - l := by
  classical
  rw [dpPaths_eq_pushWeight P B hB g hg, pushWeight] at hs
  obtain ⟨J, _, hJ⟩ := Finset.sum_pos_iff.mp hs
  have hmatch : snapshot P B g J = s := by
    by_contra hbad
    simp [hbad] at hJ
  simp only [hmatch, if_true] at hJ
  obtain ⟨hideal, hcard⟩ := microPaths_nonzero_support _ l J (Nat.ne_of_gt hJ)
  obtain ⟨hanti, hdeadline⟩ := DeadlineReplay.solution n P B hB g hg
  calc
    (∑ t : DPState n, dpEdge P B g hg s t) =
      ∑ t : DPState n, pushWeight (snapshot P B g) (microEdge (patternOrder P B g hg) J) t := by
        simp only [move_weights_from_local P B g hg J hideal hanti hdeadline, hmatch]
    _ = ∑ K : Finset (Fin n), microEdge (patternOrder P B g hg) J K := sum_pushWeight _ _
    _ ≤ n - l := hcard ▸ microEdge_outgoing_le _ J

theorem dpPaths_mass_le_descFactorial {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) (l : ℕ) :
    (∑ t : DPState n, dpPaths P B g hg l t) ≤ n.descFactorial l := by
  rw [dpPaths_mass_eq_microPaths P B hB g hg]
  exact microPaths_mass_le_descFactorial _ _

theorem dpPaths_le_descFactorial {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (l : ℕ) (t : DPState n) :
    dpPaths P B g hg l t ≤ n.descFactorial l := by
  classical
  exact (Finset.single_le_sum (f := dpPaths P B g hg l)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans
      (dpPaths_mass_le_descFactorial P B hB g hg l)

theorem dpPaths_zero_of_lt {n l : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (hl : n < l) (t : DPState n) :
    dpPaths P B g hg l t = 0 := by
  have h := dpPaths_le_descFactorial P B hB g hg l t
  rwa [Nat.descFactorial_eq_zero_iff_lt.mpr hl, Nat.le_zero] at h

theorem dpPaths_zero_empty_ground (P : PartialOrder (Fin 0)) (B : Finset (Fin 0))
    (g : Fin 0 → Option (Fin 0)) (hg : Compatible P B g) (t : DPState 0) :
    dpPaths P B g hg 0 t = 1 := by
  have ht : t = dpInitial P B g := by
    apply Prod.ext
    · exact (Finset.eq_empty_of_isEmpty t.1).trans
        (Finset.eq_empty_of_isEmpty (dpInitial P B g).1).symm
    · funext c
      apply Fin.ext
      have ht_bound := (t.2 c).isLt
      have hi_bound := ((dpInitial P B g).2 c).isLt
      omega
  simp [dpPaths, ht]

theorem descFactorial_le_factorial_of_layer (n l : ℕ) :
    n.descFactorial l ≤ n.factorial := by
  by_cases hl : l ≤ n
  · have hp : 1 ≤ (n - l).factorial := Nat.factorial_pos _
    calc
      _ = 1 * n.descFactorial l := (Nat.one_mul _).symm
      _ ≤ (n - l).factorial * n.descFactorial l := Nat.mul_le_mul_right _ hp
      _ = _ := Nat.factorial_mul_descFactorial hl
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hl)]
    exact Nat.zero_le _

theorem dpPaths_le_factorial {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (l : ℕ) (t : DPState n) :
    dpPaths P B g hg l t ≤ n.factorial :=
  (dpPaths_le_descFactorial P B hB g hg l t).trans (descFactorial_le_factorial_of_layer n l)

/-- Every partial accumulation in the exact published recurrence is at most
the next layer's prefix bound. A singleton gives the bound on a weighted product. -/
theorem incoming_le_descFactorial {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (l : ℕ) (t : DPState n) (S : Finset (DPState n)) :
    (∑ s ∈ S, dpPaths P B g hg l s * dpEdge P B g hg s t) ≤ n.descFactorial (l + 1) := by
  have hle : (∑ s ∈ S, dpPaths P B g hg l s * dpEdge P B g hg s t) ≤
      dpPaths P B g hg (l + 1) t := by
    rw [dpPaths]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact hle.trans (dpPaths_le_descFactorial P B hB g hg _ _)

/-- A partial weight at a predecessor may sum any portion of its edge multiplicity. -/
theorem incoming_partial_le_descFactorial {n : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (l : ℕ) (t : DPState n) (S : Finset (DPState n)) (w : DPState n → ℕ)
    (hw : ∀ s ∈ S, w s ≤ dpEdge P B g hg s t) :
    (∑ s ∈ S, dpPaths P B g hg l s * w s) ≤ n.descFactorial (l + 1) := by
  apply le_trans _ (incoming_le_descFactorial P B hB g hg l t S)
  exact Finset.sum_le_sum (fun s hs => Nat.mul_le_mul_left _ (hw s hs))

theorem factorial_count_logLen_le_clog {n count : ℕ} (h : count ≤ n.factorial) :
    MinrankTW.logLen count ≤ n * Nat.clog 2 n + 2 := by
  have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hpow : count ≤ 2 ^ (n * Nat.clog 2 n) := calc
    count ≤ n.factorial := h
    _ ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ Nat.clog 2 n) ^ n := Nat.pow_le_pow_left hn n
    _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm]
  unfold MinrankTW.logLen
  have hsize := Nat.size_le_size hpow
  rw [Nat.size_pow] at hsize
  omega

theorem factorial_count_logLen_le {n count : ℕ} (h : count ≤ n.factorial) :
    MinrankTW.logLen count ≤ n * n + 2 := by
  have hclog : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  exact (factorial_count_logLen_le_clog h).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left n hclog) 2)

/-- Polynomial register-word bound using the canonical logarithmic-cost RAM length. -/
theorem dpPaths_logLen_le {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (l : ℕ) (t : DPState n) :
    MinrankTW.logLen (dpPaths P B g hg l t) ≤ n * n + 2 :=
  factorial_count_logLen_le (dpPaths_le_factorial P B hB g hg l t)

theorem incoming_logLen_le {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (l : ℕ) (t : DPState n) (S : Finset (DPState n)) :
    MinrankTW.logLen (∑ s ∈ S, dpPaths P B g hg l s * dpEdge P B g hg s t) ≤ n * n + 2 :=
  factorial_count_logLen_le ((incoming_le_descFactorial P B hB g hg l t S).trans
    (descFactorial_le_factorial_of_layer n _))

theorem incoming_partial_logLen_le {n : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (l : ℕ) (t : DPState n) (S : Finset (DPState n)) (w : DPState n → ℕ)
    (hw : ∀ s ∈ S, w s ≤ dpEdge P B g hg s t) :
    MinrankTW.logLen (∑ s ∈ S, dpPaths P B g hg l s * w s) ≤ n * n + 2 :=
  factorial_count_logLen_le ((incoming_partial_le_descFactorial P B hB g hg l t S w hw).trans
    (descFactorial_le_factorial_of_layer n _))

theorem extensionCount_le_factorial {n : ℕ} (P : PartialOrder (Fin n)) :
    extensionCount P ≤ n.factorial := by
  unfold extensionCount
  calc
    _ ≤ Nat.card (Fin n ≃ Fin (Fintype.card (Fin n))) := Set.ncard_le_card _
    _ = Nat.card (Equiv.Perm (Fin n)) :=
      Nat.card_congr (Equiv.equivCongr (Equiv.refl _) (finCongr (Fintype.card_fin n)))
    _ = n.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Partial sums of terminal counts over distinct compatible patterns are bounded
by the full extension count, by the accepted deadline-count equality. -/
theorem partialPatternCount_le_factorial {n : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (hB : Antichain P B)
    (S : Finset {g : Fin n → Option (Fin n) // Compatible P B g}) :
    (∑ g ∈ S, dpPaths P B g.1 g.2 n (dpTerminal B)) ≤ n.factorial := by
  classical
  calc
    _ ≤ deadlineCount P B := by
      unfold deadlineCount patternSum
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = extensionCount P := _root_.CLEDPAudit.countWordsAcceptedDeadlineCount n P B hB
    _ ≤ _ := extensionCount_le_factorial P

theorem partialPatternCount_logLen_le {n : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (hB : Antichain P B)
    (S : Finset {g : Fin n → Option (Fin n) // Compatible P B g}) :
    MinrankTW.logLen (∑ g ∈ S, dpPaths P B g.1 g.2 n (dpTerminal B)) ≤ n * n + 2 :=
  factorial_count_logLen_le (partialPatternCount_le_factorial P B hB S)

#print axioms dpPaths_mass_le_descFactorial
#print axioms dpPaths_zero_of_lt
#print axioms dpPaths_zero_empty_ground
#print axioms dpPaths_logLen_le
#print axioms incoming_logLen_le
#print axioms dpEdge_outgoing_le_of_positive_paths
#print axioms incoming_partial_logLen_le
#print axioms partialPatternCount_logLen_le

end CLEDPAudit

end

section -- DeadlineCountWordsPublication


open CountingLinExt33.Main
open scoped BigOperators

namespace CLEDPAudit

/-- Word lengths for partial incoming updates and for the accumulator over
distinct compatible patterns in the deadline dynamic program. The edge weight at
each predecessor may be any natural number up to the published multiplicity. -/
theorem deadline_count_words (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) :
    (∀ (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
        (l : ℕ) (t : DPState n) (S : Finset (DPState n)) (w : DPState n → ℕ),
      (∀ s ∈ S, w s ≤ dpEdge P B g hg s t) →
        MinrankTW.logLen (∑ s ∈ S, dpPaths P B g hg l s * w s) ≤ n * n + 2) ∧
    (∀ S : Finset {g : Fin n → Option (Fin n) // Compatible P B g},
      MinrankTW.logLen (∑ g ∈ S, dpPaths P B g.1 g.2 n (dpTerminal B)) ≤ n * n + 2) :=
  ⟨fun g hg l t S w hw => incoming_partial_logLen_le P B hB g hg l t S w hw,
    fun S => partialPatternCount_logLen_le P B hB S⟩

end CLEDPAudit

end

namespace CLEDPAudit

theorem _root_.solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) :
    (∀ (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
        (l : ℕ) (t : DPState n) (S : Finset (DPState n)) (w : DPState n → ℕ),
      (∀ s ∈ S, w s ≤ dpEdge P B g hg s t) →
        MinrankTW.logLen (∑ s ∈ S, dpPaths P B g hg l s * w s) ≤ n * n + 2) ∧
    (∀ S : Finset {g : Fin n → Option (Fin n) // Compatible P B g},
      MinrankTW.logLen (∑ g ∈ S, dpPaths P B g.1 g.2 n (dpTerminal B)) ≤ n * n + 2) := CLEDPAudit.deadline_count_words n P B hB

end CLEDPAudit
