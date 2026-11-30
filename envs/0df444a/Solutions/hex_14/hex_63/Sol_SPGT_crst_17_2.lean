-- Prove2me | solution 1 for SPGT.crst_17_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:21:57.475832+00:00
-- url     : https://prove2.me/submissions/4f91dddd-5603-4941-9eca-fc4ded0e6c8c

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_f9.hex_ca.Thm_SPGT_Tools_lemma_2_10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Theorems.hex_5a.hex_a5.Thm_SPGT_crst_17_1
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem isHole_of_IHole {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) :
    IsHole H ((List.range m).map c) := by
  unfold StrongPerfectGraph.Main.IsHole
  refine ⟨by simpa using h.four, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (List.nodup_range)
    intro x hx y hy hxy
    exact h.inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    rw [h.adj i j hi hj, succ_mod_eq' hi, succ_mod_eq' hj]
    split_ifs <;> omega
theorem cyc_range_map (c : ℕ → V) (m i t : ℕ) (hm : 0 < m) :
    cyc ((List.range m).map c) i t = some (c ((i + t) % m)) := by
  unfold cyc
  simp only [List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hm)]
  rfl
theorem mem_range_map {c : ℕ → V} {m : ℕ} {v : V} :
    v ∈ (List.range m).map c ↔ ∃ t, t < m ∧ c t = v := by
  simp [List.mem_map, List.mem_range]
theorem link_triangle {G : SimpleGraph V} (hB : IsBerge G) (v : V) (p : Fin 3 → ℕ → V)
    (k : Fin 3 → ℕ) (hp : ∀ i, IP G (p i) (k i)) (hv : ∀ i t, t ≤ k i → v ≠ p i t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j → p i s ≠ p j t)
    (hedge : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j →
      (G.Adj (p i s) (p j t) ↔ (s = 0 ∧ t = 0)))
    (hnb : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t)) :
    ∃ i j, i ≠ j ∧ G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
  classical
  have hmin : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t) ∧ ∀ s, s < t → ¬ G.Adj v (p i s) := by
    intro i
    obtain ⟨w, -, hw1, hw2, hw3⟩ := exists_min (P := fun t => t ≤ k i ∧ G.Adj v (p i t))
      (i := 0) (j := k i) (by obtain ⟨t, ht, ha⟩ := hnb i; exact ⟨t, by omega, ht, ⟨ht, ha⟩⟩)
    exact ⟨w, hw2.1, hw2.2, fun s hs ha => hw3 s (by omega) hs ⟨by omega, ha⟩⟩
  choose t ht hta htm using hmin
  have key : ∀ i j, i ≠ j → t i % 2 = t j % 2 → G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
    intro i j hij hpar
    by_cases h00 : t i = 0 ∧ t j = 0
    · exact ⟨by simpa [h00.1] using hta i, by simpa [h00.2] using hta j⟩
    exfalso
    have hti := ht i
    have htj := ht j
    have hrev := (hp i).sub 0 (t i) (Nat.zero_le _) (ht i) |>.rev
    have hpj := (hp j).sub 0 (t j) (Nat.zero_le _) (ht j)
    simp only [Nat.zero_add, Nat.sub_zero] at hrev hpj
    have happ := IP.append hrev hpj
      (fun s u hs hu => hdisj i j hij _ _ (by omega) (by omega))
      (fun s u hs hu => by
        rw [hedge i j hij _ _ (by omega) (by omega)]
        omega)
    have := apex_even hB.1 happ (by omega) v
      (fun s hs => by
        by_cases h1 : s ≤ t i
        · rw [app_le h1]; exact hv i _ (by omega)
        · rw [app_gt (by omega)]; exact hv j _ (by omega))
      (by rw [app_le (Nat.zero_le _)]; simpa using hta i)
      (by
        rw [app_gt (by omega)]
        have : t i + t j + 1 - t i - 1 = t j := by omega
        rw [this]; exact hta j)
      (fun s h1 h2 => by
        by_cases h3 : s ≤ t i
        · rw [app_le h3]; exact htm i _ (by omega)
        · rw [app_gt (by omega)]; exact htm j _ (by omega))
    rw [Nat.even_iff] at this
    omega
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  by_cases e1 : t 0 % 2 = t 1 % 2
  · exact ⟨0, 1, h01, key 0 1 h01 e1⟩
  by_cases e2 : t 0 % 2 = t 2 % 2
  · exact ⟨0, 2, h02, key 0 2 h02 e2⟩
  exact ⟨1, 2, h12, key 1 2 h12 (by omega)⟩
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
def cons (z : V) (q : ℕ → V) : ℕ → V := fun t => if t = 0 then z else q (t - 1)
@[simp] theorem cons_zero (z : V) (q : ℕ → V) : cons z q 0 = z := by simp [cons]
@[simp] theorem cons_succ (z : V) (q : ℕ → V) (t : ℕ) : cons z q (t + 1) = q t := by simp [cons]
theorem _root_.SPGT.RR.IP.zero' (H : SimpleGraph V) (p : ℕ → V) : IP H p 0 :=
  ⟨fun i j hi hj _ => by omega, fun i j hi hj => by
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars
    simp⟩
theorem _root_.SPGT.RR.IP.mono_len {H : SimpleGraph V} {p : ℕ → V} {k k' : ℕ} (h : IP H p k) (hk : k' ≤ k) :
    IP H p k' :=
  ⟨fun i j hi hj hij => h.inj i j (by omega) (by omega) hij,
   fun i j hi hj => h.adj i j (by omega) (by omega)⟩
theorem _root_.SPGT.RR.IP.revsub {H : SimpleGraph V} {p : ℕ → V} {k : ℕ} (h : IP H p k) {j : ℕ} (hj : j ≤ k) :
    IP H (fun t => p (j - t)) j :=
  ⟨fun a b ha hb hab => by
    have := h.inj (j - a) (j - b) (by omega) (by omega) hab
    omega,
   fun a b ha hb => by
    rw [h.adj (j - a) (j - b) (by omega) (by omega)]
    omega⟩
theorem _root_.SPGT.RR.IP.cons' {H : SimpleGraph V} {q : ℕ → V} {l : ℕ} (h : IP H q l) (z : V)
    (hz : ∀ t, t ≤ l → z ≠ q t) (ha : ∀ t, t ≤ l → (H.Adj z (q t) ↔ t = 0)) :
    IP H (cons z q) (l + 1) := by
  refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · simp only [cons_zero, cons_succ] at hij
      exact absurd hij (hz j (by omega))
    · simp only [cons_zero, cons_succ] at hij
      exact absurd hij.symm (hz i (by omega))
    · simp only [cons_succ] at hij
      have := h.inj i j (by omega) (by omega) hij
      omega
  · rcases i with _ | i <;> rcases j with _ | j
    · simp
    · simp only [cons_zero, cons_succ]
      rw [ha j (by omega)]
      omega
    · simp only [cons_zero, cons_succ]
      rw [SimpleGraph.adj_comm, ha i (by omega)]
      omega
    · simp only [cons_succ]
      rw [h.adj i j (by omega) (by omega)]
      omega
theorem consec_or_even {G : SimpleGraph V} (hB : IsBerge G) {p : ℕ → V} {k : ℕ} (hp : IP G p k)
    {z : V} (hz : ∀ t, t ≤ k → z ≠ p t) :
    ∀ n i j, j - i = n → i ≤ j → j ≤ k → G.Adj z (p i) → G.Adj z (p j) →
      (∃ s, i ≤ s ∧ s < j ∧ G.Adj z (p s) ∧ G.Adj z (p (s + 1))) ∨ Even (j - i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro i j hn hij hjk hi hj
  by_cases hij' : i = j
  · subst hij'; right; simp
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := exists_max (P := fun t => G.Adj z (p t)) (i := i)
    (j := j - 1) ⟨i, le_rfl, by omega, hi⟩
  by_cases hsj : s + 1 = j
  · left
    exact ⟨s, hs1, by omega, hs3, by rw [hsj]; exact hj⟩
  have he := seg_even hB hp hz (i := s) (j := j) (by omega) hjk hs3 hj
    (fun t h1 h2 => hs4 t h1 (by omega))
  rcases IH (s - i) (by omega) i s rfl hs1 (by omega) hi hs3 with h | h
  · left
    obtain ⟨s', h1, h2, h3, h4⟩ := h
    exact ⟨s', h1, by omega, h3, h4⟩
  · right
    obtain ⟨u, hu⟩ := he
    obtain ⟨w, hw⟩ := h
    exact ⟨u + w, by omega⟩
theorem reach_seg {G : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (T : Finset V) :
    ∀ d i, i + d ≤ ℓ → (∀ t, i ≤ t → t ≤ i + d → q t ∈ T) →
      (Hgraph G T).Reachable (q i) (q (i + d)) := by
  intro d
  induction d with
  | zero => intro i _ _; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro i hd hT
    refine (ih i (by omega) (fun t h1 h2 => hT t h1 (by omega))).trans ?_
    refine SimpleGraph.Adj.reachable ?_
    refine ⟨?_, hT _ (by omega) (by omega), hT _ (by omega) (by omega)⟩
    rw [hq.adj _ _ (by omega) (by omega)]
    omega
theorem reach_seg' {G : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (T : Finset V)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ℓ) (hT : ∀ t, i ≤ t → t ≤ j → q t ∈ T) :
    (Hgraph G T).Reachable (q i) (q j) := by
  have := reach_seg hq T (j - i) i (by omega) (fun t h1 h2 => hT t h1 (by omega))
  rwa [Nat.add_sub_cancel' hij] at this
theorem AC_compl_iff {G : SimpleGraph V} {X : Finset V} :
    AC Gᶜ X ↔ X.Nonempty ∧ ∀ a ∈ X, ∀ b ∈ X, (Hgraph G X).Reachable a b := by
  unfold AC
  rw [compl_compl]
theorem comp_exists [DecidableEq V] (G : SimpleGraph V) (T : Finset V) {u : V} (hu : u ∈ T) :
    ∃ K : Finset V, K ⊆ T ∧ AC Gᶜ K ∧ ∀ v ∈ T, (Hgraph G T).Reachable u v → v ∈ K := by
  classical
  let K := T.filter (fun v => (Hgraph G T).Reachable u v)
  have hK : ∀ v, (Hgraph G T).Reachable u v → (Hgraph G K).Reachable u v := by
    intro v h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail hab hbc ih =>
      rename_i b c
      have hbK : b ∈ K := Finset.mem_filter.mpr ⟨hbc.2.1,
        (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab⟩
      have hcK : c ∈ K := Finset.mem_filter.mpr ⟨hbc.2.2,
        ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab).trans hbc.reachable⟩
      exact ih.trans (SimpleGraph.Adj.reachable ⟨hbc.1, hbK, hcK⟩)
  refine ⟨K, Finset.filter_subset _ _, ?_, fun v hv h => Finset.mem_filter.mpr ⟨hv, h⟩⟩
  rw [AC_compl_iff]
  refine ⟨⟨u, Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl _⟩⟩, fun a ha b hb => ?_⟩
  exact (hK a (Finset.mem_filter.mp ha).2).symm.trans (hK b (Finset.mem_filter.mp hb).2)
theorem mem_L {p : ℕ → V} {k : ℕ} {x : V} : x ∈ (List.range (k + 1)).map p ↔ ∃ t, t ≤ k ∧ p t = x := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
theorem head_L (p : ℕ → V) (k : ℕ) : ((List.range (k + 1)).map p).head? = some (p 0) := by
  rw [List.head?_map, List.head?_range]
  rfl
theorem last_L (p : ℕ → V) (k : ℕ) : ((List.range (k + 1)).map p).getLast? = some (p k) := by
  rw [List.getLast?_map, List.getLast?_range]
  rfl
theorem pair_ok {G : SimpleGraph V} {p p' : ℕ → V} {k k' : ℕ} (h : IP G p k) (h' : IP G p' k')
    (e : ∀ s t, s ≤ k → t ≤ k' → (G.Adj (p s) (p' t) ↔ (s = 0 ∧ t = 0) ∨ (s = k ∧ t = k'))) :
    ∀ x ∈ (List.range (k + 1)).map p, ∀ y ∈ (List.range (k' + 1)).map p',
      (G.Adj x y ↔ (((List.range (k + 1)).map p).head? = some x ∧
          ((List.range (k' + 1)).map p').head? = some y) ∨
        (((List.range (k + 1)).map p).getLast? = some x ∧
          ((List.range (k' + 1)).map p').getLast? = some y)) := by
  intro x hx y hy
  obtain ⟨s, hs, rfl⟩ := mem_L.mp hx
  obtain ⟨t, ht, rfl⟩ := mem_L.mp hy
  rw [head_L, head_L, last_L, last_L, e s t hs ht]
  simp only [Option.some.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h.inj _ _ (Nat.zero_le _) hs h1 |>.symm, h'.inj _ _ (Nat.zero_le _) ht h2 |>.symm⟩
    · exact Or.inr ⟨h.inj _ _ le_rfl hs h1 |>.symm, h'.inj _ _ le_rfl ht h2 |>.symm⟩
theorem prism3 {G : SimpleGraph V} (hLP : ¬ ContainsLongPrism G) {p0 p1 p2 : ℕ → V}
    {k0 k1 k2 : ℕ} (h0 : IP G p0 k0) (h1 : IP G p1 k1) (h2 : IP G p2 k2) (hk0 : 1 ≤ k0)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (d01 : ∀ s t, s ≤ k0 → t ≤ k1 → p0 s ≠ p1 t) (d02 : ∀ s t, s ≤ k0 → t ≤ k2 → p0 s ≠ p2 t)
    (d12 : ∀ s t, s ≤ k1 → t ≤ k2 → p1 s ≠ p2 t)
    (e01 : ∀ s t, s ≤ k0 → t ≤ k1 → (G.Adj (p0 s) (p1 t) ↔ (s = 0 ∧ t = 0) ∨ (s = k0 ∧ t = k1)))
    (e02 : ∀ s t, s ≤ k0 → t ≤ k2 → (G.Adj (p0 s) (p2 t) ↔ (s = 0 ∧ t = 0) ∨ (s = k0 ∧ t = k2)))
    (e12 : ∀ s t, s ≤ k1 → t ≤ k2 → (G.Adj (p1 s) (p2 t) ↔ (s = 0 ∧ t = 0) ∨ (s = k1 ∧ t = k2))) :
    k0 = 1 ∧ k1 = 1 ∧ k2 = 1 := by
  have sym : ∀ {p p' : ℕ → V} {k k' : ℕ},
      (∀ s t, s ≤ k → t ≤ k' → (G.Adj (p s) (p' t) ↔ (s = 0 ∧ t = 0) ∨ (s = k ∧ t = k'))) →
      (∀ s t, s ≤ k' → t ≤ k → (G.Adj (p' s) (p t) ↔ (s = 0 ∧ t = 0) ∨ (s = k' ∧ t = k))) := by
    intro p p' k k' e s t hs ht
    rw [SimpleGraph.adj_comm, e t s ht hs]
    tauto
  have dsym : ∀ {p p' : ℕ → V} {k k' : ℕ}, (∀ s t, s ≤ k → t ≤ k' → p s ≠ p' t) →
      ∀ x ∈ (List.range (k' + 1)).map p', x ∉ (List.range (k + 1)).map p := by
    intro p p' k k' d x hx hx'
    obtain ⟨s, hs, rfl⟩ := mem_L.mp hx
    obtain ⟨t, ht, ht'⟩ := mem_L.mp hx'
    exact d t s ht hs ht'
  let P : Fin 3 → List V := ![(List.range (k0 + 1)).map p0, (List.range (k1 + 1)).map p1,
    (List.range (k2 + 1)).map p2]
  have hP : IsPrism G P := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact ⟨isInducedPath_of_IP h0, by simp [P]; omega⟩
      · exact ⟨isInducedPath_of_IP h1, by simp [P]; omega⟩
      · exact ⟨isInducedPath_of_IP h2, by simp [P]; omega⟩
    · have d10 := fun s t hs ht => (d01 t s ht hs).symm
      have d20 := fun s t hs ht => (d02 t s ht hs).symm
      have d21 := fun s t hs ht => (d12 t s ht hs).symm
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [P]
      · exact dsym d10
      · exact dsym d20
      · exact dsym d01
      · exact dsym d21
      · exact dsym d02
      · exact dsym d12
    · fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [P]
      · exact pair_ok h0 h1 e01
      · exact pair_ok h0 h2 e02
      · exact pair_ok h1 h0 (sym e01)
      · exact pair_ok h1 h2 e12
      · exact pair_ok h2 h0 (sym e02)
      · exact pair_ok h2 h1 (sym e12)
  by_contra hne
  apply hLP
  refine ⟨P, hP, ?_⟩
  by_cases a0 : k0 = 1
  · by_cases a1 : k1 = 1
    · exact ⟨2, by simp [P]; omega⟩
    · exact ⟨1, by simp [P]; omega⟩
  · exact ⟨0, by simp [P]; omega⟩
theorem link3 {G : SimpleGraph V} (hB : IsBerge G) (v : V) {p0 p1 p2 : ℕ → V}
    {k0 k1 k2 : ℕ} (h0 : IP G p0 k0) (h1 : IP G p1 k1) (h2 : IP G p2 k2)
    (hv0 : ∀ t, t ≤ k0 → v ≠ p0 t) (hv1 : ∀ t, t ≤ k1 → v ≠ p1 t)
    (hv2 : ∀ t, t ≤ k2 → v ≠ p2 t)
    (d01 : ∀ s t, s ≤ k0 → t ≤ k1 → p0 s ≠ p1 t) (d02 : ∀ s t, s ≤ k0 → t ≤ k2 → p0 s ≠ p2 t)
    (d12 : ∀ s t, s ≤ k1 → t ≤ k2 → p1 s ≠ p2 t)
    (e01 : ∀ s t, s ≤ k0 → t ≤ k1 → (G.Adj (p0 s) (p1 t) ↔ (s = 0 ∧ t = 0)))
    (e02 : ∀ s t, s ≤ k0 → t ≤ k2 → (G.Adj (p0 s) (p2 t) ↔ (s = 0 ∧ t = 0)))
    (e12 : ∀ s t, s ≤ k1 → t ≤ k2 → (G.Adj (p1 s) (p2 t) ↔ (s = 0 ∧ t = 0)))
    (n0 : ∃ t, t ≤ k0 ∧ G.Adj v (p0 t)) (n1 : ∃ t, t ≤ k1 ∧ G.Adj v (p1 t))
    (n2 : ∃ t, t ≤ k2 ∧ G.Adj v (p2 t)) :
    (G.Adj v (p0 0) ∧ G.Adj v (p1 0)) ∨ (G.Adj v (p0 0) ∧ G.Adj v (p2 0)) ∨
      (G.Adj v (p1 0) ∧ G.Adj v (p2 0)) := by
  have sym : ∀ {p p' : ℕ → V} {k k' : ℕ},
      (∀ s t, s ≤ k → t ≤ k' → (G.Adj (p s) (p' t) ↔ (s = 0 ∧ t = 0))) →
      (∀ s t, s ≤ k' → t ≤ k → (G.Adj (p' s) (p t) ↔ (s = 0 ∧ t = 0))) := by
    intro p p' k k' e s t hs ht
    rw [SimpleGraph.adj_comm, e t s ht hs]
    tauto
  have d10 := fun s t hs ht => (d01 t s ht hs).symm
  have d20 := fun s t hs ht => (d02 t s ht hs).symm
  have d21 := fun s t hs ht => (d12 t s ht hs).symm
  obtain ⟨i, j, hij, hi, hj⟩ := link_triangle hB v ![p0, p1, p2] ![k0, k1, k2]
    (fun i => by fin_cases i <;> simpa)
    (fun i t ht => by fin_cases i <;> simp at ht ⊢ <;> [exact hv0 t ht; exact hv1 t ht; exact hv2 t ht])
    (fun i j hij s t hs ht => by
      fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢ <;> (first | exact d01 s t hs ht | exact d02 s t hs ht | exact d12 s t hs ht | exact d10 s t hs ht | exact d20 s t hs ht | exact d21 s t hs ht))
    (fun i j hij s t hs ht => by
      fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢ <;> (first | exact e01 s t hs ht | exact e02 s t hs ht | exact e12 s t hs ht | exact sym e01 s t hs ht | exact sym e02 s t hs ht | exact sym e12 s t hs ht))
    (fun i => by fin_cases i <;> simpa)
  fin_cases i <;> fin_cases j <;> simp at hij hi hj <;> tauto
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem hgraph_induce {H : SimpleGraph V} {T : Finset V} {u v : V} (hu : u ∈ T) (hv : v ∈ T)
    (h : (Hgraph H T).Reachable u v) :
    (H.induce (T : Set V)).Reachable ⟨u, Finset.mem_coe.mpr hu⟩ ⟨v, Finset.mem_coe.mpr hv⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail hab hbc ih =>
    rename_i b c
    exact (ih hbc.2.1).trans (SimpleGraph.Adj.reachable (by simpa using hbc.1))
theorem reach_of_isConn {H : SimpleGraph V} {S : Set V} {T : Finset V} (hST : ∀ v, v ∈ T ↔ v ∈ S)
    (h : IsConnectedSet H S) : ∀ u ∈ T, ∀ v ∈ T, (Hgraph H T).Reachable u v := by
  intro u hu v hv
  have hr := h u ((hST u).mp hu) v ((hST v).mp hv)
  let f : H.induce S →g Hgraph H T :=
    ⟨fun x => x.1, fun {x y} hxy => ⟨hxy, (hST _).mpr x.2, (hST _).mpr y.2⟩⟩
  exact hr.map f
theorem isConn_of_reach {H : SimpleGraph V} {T : Finset V}
    (h : ∀ u ∈ T, ∀ v ∈ T, (Hgraph H T).Reachable u v) : IsConnectedSet H (T : Set V) := by
  intro u hu v hv
  exact hgraph_induce (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv)
    (h u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv))
theorem isConn_of_AC {G : SimpleGraph V} {X : Finset V} (hX : AC G X) :
    IsConnectedSet Gᶜ (X : Set V) := isConn_of_reach hX.2
theorem AC_pair [DecidableEq V] {G : SimpleGraph V} {y1 y2 : V} (hne : y1 ≠ y2)
    (hn : ¬ G.Adj y1 y2) : AC G {y1, y2} := by
  refine ⟨⟨y1, by simp⟩, fun u hu v hv => ?_⟩
  have e : (Hgraph Gᶜ {y1, y2}).Adj y1 y2 := ⟨⟨hne, hn⟩, by simp, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact e.reachable
  · exact e.reachable.symm
  · exact SimpleGraph.Reachable.refl _
theorem comp_exists' [DecidableEq V] (G : SimpleGraph V) (T : Finset V) {u : V} (hu : u ∈ T) :
    ∃ K : Finset V, K ⊆ T ∧ u ∈ K ∧ AC Gᶜ K ∧
      (∀ v ∈ T, (Hgraph G T).Reachable u v → v ∈ K) ∧ (∀ v ∈ K, (Hgraph G T).Reachable u v) := by
  classical
  let K := T.filter (fun v => (Hgraph G T).Reachable u v)
  have hK : ∀ v, (Hgraph G T).Reachable u v → (Hgraph G K).Reachable u v := by
    intro v h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail hab hbc ih =>
      rename_i b c
      have hbK : b ∈ K := Finset.mem_filter.mpr ⟨hbc.2.1,
        (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab⟩
      have hcK : c ∈ K := Finset.mem_filter.mpr ⟨hbc.2.2,
        ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab).trans hbc.reachable⟩
      exact ih.trans (SimpleGraph.Adj.reachable ⟨hbc.1, hbK, hcK⟩)
  refine ⟨K, Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl _⟩,
    ?_, fun v hv h => Finset.mem_filter.mpr ⟨hv, h⟩, fun v hv => (Finset.mem_filter.mp hv).2⟩
  rw [AC_compl_iff]
  refine ⟨⟨u, Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl _⟩⟩, fun a ha b hb => ?_⟩
  exact (hK a (Finset.mem_filter.mp ha).2).symm.trans (hK b (Finset.mem_filter.mp hb).2)
theorem get_rm {c : ℕ → V} {m i : ℕ} {v : V} :
    ((List.range m).map c)[i]? = some v ↔ i < m ∧ c i = v := by
  rw [List.getElem?_map]
  by_cases h : i < m
  · rw [List.getElem?_range h]; simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]; simp [h]
def hc172 (a0 b0 : V) (p : ℕ → V) (ℓ : ℕ) : ℕ → V := app (cons a0 p) (ℓ + 1) (fun _ => b0)
theorem hc172_zero (a0 b0 : V) (p : ℕ → V) (ℓ : ℕ) : hc172 a0 b0 p ℓ 0 = a0 := by
  simp [hc172, app_le]
theorem hc172_succ (a0 b0 : V) (p : ℕ → V) {ℓ t : ℕ} (ht : t ≤ ℓ) :
    hc172 a0 b0 p ℓ (t + 1) = p t := by
  rw [hc172, app_le (by omega), cons_succ]
theorem hc172_last (a0 b0 : V) (p : ℕ → V) (ℓ : ℕ) : hc172 a0 b0 p ℓ (ℓ + 2) = b0 := by
  rw [hc172, app_gt (by omega)]
theorem ihole172 {G : SimpleGraph V} {a0 b0 : V} {p : ℕ → V} {ℓ : ℕ} (hp : IP G p ℓ)
    (hℓ : 1 ≤ ℓ) (hab : G.Adj a0 b0) (ha0 : ∀ t, t ≤ ℓ → (G.Adj a0 (p t) ↔ t = 0))
    (hb0 : ∀ t, t ≤ ℓ → (G.Adj b0 (p t) ↔ t = ℓ)) (hpa : ∀ t, t ≤ ℓ → p t ≠ a0 ∧ p t ≠ b0) :
    IHole G (hc172 a0 b0 p ℓ) (ℓ + 3) := by
  have h1 : IP G (cons a0 p) (ℓ + 1) := hp.cons' a0 (fun t ht h => (hpa t ht).1 h.symm) ha0
  have := hole_of_append h1 (IP.single G b0) (fun i j hi hj => ?_) (fun i j hi hj => ?_) (by omega)
  · simpa [hc172] using this
  · rcases i with _ | i
    · simp only [cons_zero]; exact hab.ne
    · simp only [cons_succ]; exact (hpa i (by omega)).2
  · have hj0 : j = 0 := by omega
    subst hj0
    rcases i with _ | i
    · simp only [cons_zero]; simp [hab]
    · simp only [cons_succ]
      rw [SimpleGraph.adj_comm, hb0 i (by omega)]
      simp only [and_true]
      omega
theorem lemW {G : SimpleGraph V} (hB : IsBerge G) (hOW : ¬ ContainsOddWheel G) {X : Finset V}
    (hX : AC G X) {a0 b0 : V} {p : ℕ → V} {ℓ : ℕ} (hp : IP G p ℓ) (hℓ : 1 ≤ ℓ)
    (hab : G.Adj a0 b0) (ha0 : ∀ t, t ≤ ℓ → (G.Adj a0 (p t) ↔ t = 0))
    (hb0 : ∀ t, t ≤ ℓ → (G.Adj b0 (p t) ↔ t = ℓ)) (hpa : ∀ t, t ≤ ℓ → p t ≠ a0 ∧ p t ≠ b0)
    (hpX : ∀ t, t ≤ ℓ → p t ∉ X) (hc0 : XC G X a0) (hc1 : XC G X b0)
    (hn0 : ¬ XC G X (p 0)) (hnl : ¬ XC G X (p ℓ)) (hm : ∃ t, t ≤ ℓ ∧ XC G X (p t)) : False := by
  obtain ⟨t, ht, htc⟩ := hm
  obtain ⟨t1, -, ht1l, ht1a, ht1m⟩ := exists_min (P := fun s => XC G X (p s)) (i := 0) (j := ℓ)
    ⟨t, by omega, ht, htc⟩
  obtain ⟨t2, -, ht2l, ht2a, ht2m⟩ := exists_max (P := fun s => XC G X (p s)) (i := 0) (j := ℓ)
    ⟨t, by omega, ht, htc⟩
  have ht1t : t1 ≤ t := by
    by_contra h; exact ht1m t (by omega) (by omega) htc
  have ht2t : t ≤ t2 := by
    by_contra h; exact ht2m t (by omega) ht htc
  have ht1 : 1 ≤ t1 := by
    by_contra h; have : t1 = 0 := by omega
    exact hn0 (this ▸ ht1a)
  have ht2 : t2 < ℓ := by
    by_contra h; have : t2 = ℓ := by omega
    exact hnl (this ▸ ht2a)
  have hr : IP G (pair2 b0 a0) 1 := by
    refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
    · interval_cases i <;> interval_cases j <;> simp_all
    · interval_cases i <;> interval_cases j <;> simp_all [hab.symm]
  have hH : IHole G (app (pair2 b0 a0) 1 p) (1 + ℓ + 2) := by
    refine hole_of_append hr hp (fun i j hi hj => ?_) (fun i j hi hj => ?_) (by omega)
    · interval_cases i
      · simpa using (hpa j hj).2.symm
      · simpa using (hpa j hj).1.symm
    · interval_cases i
      · simp only [pair2_zero]
        rw [hb0 j hj]
        simp
      · simp only [pair2_one]
        rw [ha0 j hj]
        simp
  have hev : Even (1 + ℓ + 2) := hH.even hB.1
  have hpc : ∀ s, s ≤ ℓ → cons a0 p (s + 1) = p s := fun s _ => cons_succ _ _ _
  have hP1 : IP G (cons a0 p) (t1 + 1) :=
    (hp.cons' a0 (fun s hs h => (hpa s hs).1 h.symm) ha0).mono_len (by omega)
  have e1 : Even (t1 + 1) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨s, hs0, hs1, hsa⟩ := corollary_2_1 hB hX hP1 hodd
      (fun i hi => by
        rcases i with _ | i
        · simpa using hc0.1
        · simpa using hpX i (by omega))
      (by simpa using hc0) (by simpa using ht1a)
      (by
        rintro ⟨i, hi, hi1, hi2⟩
        rw [cons_succ] at hi2
        by_cases hit : i < t1
        · exact ht1m i (by omega) hit hi2
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [cons_succ] at hi1
          exact ht1m j (by omega) (by omega) hi1) hc1
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [cons_succ, hb0 s' (by omega)] at hsa
    omega
  have hP2 : IP G (cons b0 (fun s => p (ℓ - s))) (ℓ - t2 + 1) :=
    ((hp.revsub (j := ℓ) le_rfl).cons' b0 (fun s hs h => (hpa (ℓ - s) (by omega)).2 h.symm)
      (fun s hs => by
        show G.Adj b0 (p (ℓ - s)) ↔ s = 0
        rw [hb0 _ (by omega)]; omega)).mono_len (by omega)
  have e2 : Even (ℓ - t2 + 1) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨s, hs0, hs1, hsa⟩ := corollary_2_1 hB hX hP2 hodd
      (fun i hi => by
        rcases i with _ | i
        · simpa using hc1.1
        · simpa using hpX (ℓ - i) (by omega))
      (by simpa using hc1)
      (by
        rw [cons_succ]
        show XC G X (p (ℓ - (ℓ - t2)))
        rw [show ℓ - (ℓ - t2) = t2 by omega]; exact ht2a)
      (by
        rintro ⟨i, hi, hi1, hi2⟩
        rw [cons_succ] at hi2
        by_cases hit : i + 1 < ℓ - t2 + 1
        · exact ht2m (ℓ - i) (by omega) (by omega) hi2
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [cons_succ] at hi1
          exact ht2m (ℓ - j) (by omega) (by omega) hi1) hc0
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [cons_succ] at hsa
    change G.Adj a0 (p (ℓ - s')) at hsa
    rw [ha0 _ (by omega)] at hsa
    omega
  have hodd : Odd (t2 - t1) := by
    rw [Nat.odd_iff]; rw [Nat.even_iff] at hev e1 e2; omega
  have hedge : ∃ s, s < t2 - t1 ∧ XC G X (p (t1 + s)) ∧ XC G X (p (t1 + (s + 1))) := by
    by_contra hno
    obtain ⟨s, hs0, hs1, hsa⟩ := corollary_2_1 hB hX (hp.sub t1 t2 (by omega) (by omega)) hodd
      (fun i hi => hpX _ (by omega)) (by simpa using ht1a)
      (by show XC G X (p (t1 + (t2 - t1))); rw [show t1 + (t2 - t1) = t2 by omega]; exact ht2a)
      hno hc1
    change G.Adj b0 (p (t1 + s)) at hsa
    rw [hb0 _ (by omega)] at hsa
    omega
  obtain ⟨s0, hs0, hs0a, hs0b⟩ := hedge
  set s := t1 + s0 with hsdef
  have hs3 : XC G X (p s) := hs0a
  have hs4 : XC G X (p (s + 1)) := by rw [hsdef, Nat.add_assoc]; exact hs0b
  have hℓ3 : 3 ≤ ℓ := by rw [Nat.even_iff] at hev; omega
  set c := app (pair2 b0 a0) 1 p with hc
  have c0 : c 0 = b0 := by rw [hc, app_le (by omega)]; simp
  have c1 : c 1 = a0 := by rw [hc, app_le (by omega)]; simp
  have c2 : ∀ u, c (u + 2) = p u := by
    intro u; rw [hc, app_gt (by omega)]; congr 1
  apply hOW
  refine ⟨(List.range (1 + ℓ + 2)).map c, (X : Set V), ?_⟩
  have hlen : ((List.range (1 + ℓ + 2)).map c).length = 1 + ℓ + 2 := by simp
  have hcyc : ∀ i u v, cyc ((List.range (1 + ℓ + 2)).map c) i u = some v →
      v = c ((i + u) % (1 + ℓ + 2)) := by
    intro i u v h
    rw [cyc_range_map c _ _ _ (by omega)] at h
    exact (Option.some.inj h).symm
  have hC : ∀ v, IsCompleteTo G v (X : Set V) ↔ ∀ x ∈ X, G.Adj v x := by
    intro v; simp [IsCompleteTo]
  have hCn : ∀ u, u ≤ ℓ → ¬ XC G X (p u) → ¬ IsCompleteTo G (p u) (X : Set V) := by
    intro u hu h h'
    exact h ⟨hpX u hu, (hC _).mp h'⟩
  have hedge0 : ∀ u, u ≤ 1 → ∀ v, cyc ((List.range (1 + ℓ + 2)).map c) 0 u = some v →
      IsCompleteTo G v (X : Set V) := by
    intro u hu v hv
    rw [hcyc _ _ _ hv, hC, Nat.mod_eq_of_lt (by omega)]
    interval_cases u
    · simpa [c0] using hc1.2
    · simpa [c1] using hc0.2
  refine ⟨isHole_of_IHole hH, by rw [hlen]; omega, ⟨hX.1.choose, hX.1.choose_spec⟩,
    isConn_of_AC hX, ?_, ?_, ?_⟩
  · intro v hv hvX
    obtain ⟨u, hu, rfl⟩ := mem_range_map.mp hv
    have hvX' : c u ∈ X := hvX
    rcases u with _ | _ | u
    · rw [c0] at hvX'; exact hc1.1 hvX'
    · rw [c1] at hvX'; exact hc0.1 hvX'
    · rw [c2] at hvX'; exact hpX u (by omega) hvX'
  · rw [hlen]
    have m1 : (0 + 1) % (1 + ℓ + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    have m2 : (s + 2 + 1) % (1 + ℓ + 2) = s + 3 := Nat.mod_eq_of_lt (by omega)
    refine ⟨0, s + 2, by omega, by omega, by omega, by rw [m1]; omega, by rw [m2]; omega,
      by rw [m1, m2]; omega, hedge0, ?_⟩
    intro u hu v hv
    rw [hcyc _ _ _ hv, hC, Nat.mod_eq_of_lt (by omega)]
    interval_cases u
    · rw [show s + 2 + 0 = s + 2 by rfl, c2]; exact hs3.2
    · rw [show s + 2 + 1 = (s + 1) + 2 by omega, c2]; exact hs4.2
  · rw [hlen]
    refine ⟨0, 1, by omega, odd_one, by omega, hedge0, ?_, ?_⟩
    · intro v hv
      rw [hcyc _ _ _ hv, Nat.mod_eq_of_lt (by omega),
        show 0 + (1 + ℓ + 2 - 1) = ℓ + 2 by omega, c2]
      exact hCn ℓ le_rfl hnl
    · intro v hv
      rw [hcyc _ _ _ hv, Nat.mod_eq_of_lt (by omega), show 0 + (1 + 1) = 0 + 2 by rfl, c2]
      exact hCn 0 (by omega) hn0
theorem endQ {G : SimpleGraph V} (hB : IsBerge G) {q : ℕ → V} {L : ℕ} (hq : IP G q L)
    (hL : 1 ≤ L) {yA yB c0 d0 : V}
    (hA0 : G.Adj yA (q 0)) (hAm : ∀ t, 0 < t → t ≤ L → ¬ G.Adj yA (q t))
    (hBL : G.Adj yB (q L)) (hBm : ∀ t, 0 < t → t < L → ¬ G.Adj yB (q t))
    (hAB : ¬ G.Adj yA yB) (hAB' : yA ≠ yB) (hc0A : G.Adj c0 yA)
    (hc0L : ∀ t, t ≤ L → (G.Adj c0 (q t) ↔ t = L))
    (hd0A : G.Adj d0 yA) (hd0B : G.Adj d0 yB) (hd0q : ∀ t, t ≤ L → ¬ G.Adj d0 (q t))
    (hqA : ∀ t, t ≤ L → q t ≠ yA) (hqB : ∀ t, t ≤ L → q t ≠ yB) (hqc : ∀ t, t ≤ L → q t ≠ c0)
    (hqd : ∀ t, t ≤ L → q t ≠ d0) (hdA : d0 ≠ yA) (hdB : d0 ≠ yB) :
    G.Adj yB (q 0) ∧ L = 1 := by
  have e1 : Even (L + 3) := close_even hB.1 hq hL (x := c0) (y := yA) hc0A hqc hqA hA0.symm
    ((hc0L L le_rfl).mpr rfl).symm (fun t ht h => by rw [SimpleGraph.adj_comm, hc0L t (by omega)] at h; omega)
    (fun t h1 h2 h => hAm t h1 h2 h.symm)
  have hB0 : G.Adj yB (q 0) := by
    by_contra hn
    have hw1 : IP G (cons yA q) (L + 1) := hq.cons' yA (fun t ht h => hqA t ht h.symm)
      (fun t ht => by
        constructor
        · intro h; by_contra h'; exact hAm t (by omega) ht h
        · rintro rfl; exact hA0)
    have hw := IP.append hw1 (IP.single G yB)
      (fun i j hi hj => by
        rcases i with _ | i
        · simpa using hAB'
        · simpa using hqB i (by omega))
      (fun i j hi hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        rcases i with _ | i
        · simp only [cons_zero]; simp [hAB]
        · simp only [cons_succ]
          constructor
          · intro h
            rcases Nat.lt_or_ge i L with h' | h'
            · rcases Nat.eq_zero_or_pos i with h'' | h''
              · subst h''; exact absurd h.symm hn
              · exact absurd h.symm (hBm i h'' h')
            · exact ⟨by omega, trivial⟩
          · rintro ⟨h1, -⟩
            have : i = L := by omega
            subst this; exact hBL.symm)
    have e2 := apex_even hB.1 hw (by omega) d0
      (fun t ht => by
        by_cases h1 : t ≤ L + 1
        · rw [app_le h1]
          rcases t with _ | t
          · simpa using hdA
          · simpa using (hqd t (by omega)).symm
        · rw [app_gt (by omega)]; exact hdB)
      (by rw [app_le (by omega)]; simpa using hd0A)
      (by rw [app_gt (by omega)]; exact hd0B)
      (fun t h1 h2 => by
        rw [app_le (by omega)]
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        rw [cons_succ]; exact hd0q t' (by omega))
    rw [Nat.even_iff] at e1 e2
    omega
  refine ⟨hB0, ?_⟩
  by_contra hL1
  have e3 := apex_even hB.1 hq (by rw [Nat.even_iff] at e1; omega) yB
    (fun t ht h => hqB t ht h.symm) hB0 hBL (fun t h1 h2 => hBm t h1 h2)
  rw [Nat.even_iff] at e1 e3
  omega
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem apply210 [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hB : IsBerge G) {X : Set V}
    (hXc : IsConnectedSet Gᶜ X) {a0 b0 : V} {p : ℕ → V} {ℓ : ℕ} (hp : IP G p ℓ) (hℓ : 2 ≤ ℓ)
    (hab : G.Adj a0 b0) (ha0 : ∀ t, t ≤ ℓ → (G.Adj a0 (p t) ↔ t = 0))
    (hb0 : ∀ t, t ≤ ℓ → (G.Adj b0 (p t) ↔ t = ℓ)) (hpa : ∀ t, t ≤ ℓ → p t ≠ a0 ∧ p t ≠ b0)
    (hpX : ∀ t, t ≤ ℓ → p t ∉ X) (ha0X : a0 ∉ X) (hb0X : b0 ∉ X)
    (hc0 : IsCompleteTo G a0 X) (hc1 : IsCompleteTo G b0 X)
    (hnc : ∀ t, t ≤ ℓ → ¬ IsCompleteTo G (p t) X) :
    (∃ x ∈ X, ∀ t, t ≤ ℓ → ¬ G.Adj x (p t)) ∨
      (∃ u ∈ X, ∃ w ∈ X, ¬ G.Adj u w ∧ (∀ t, t ≤ ℓ → (G.Adj u (p t) ↔ t = 0)) ∧
        (∀ t, t ≤ ℓ → (G.Adj w (p t) ↔ t = ℓ))) := by
  have hH := ihole172 hp (by omega) hab ha0 hb0 hpa
  have hlen : ((List.range (ℓ + 3)).map (hc172 a0 b0 p ℓ)).length = ℓ + 3 := by simp
  have hCi : ∀ t, t ≤ ℓ → ((List.range (ℓ + 3)).map (hc172 a0 b0 p ℓ))[t + 1]? = some (p t) :=
    fun t ht => get_rm.mpr ⟨by omega, hc172_succ a0 b0 p ht⟩
  rcases SPGT.Tools.lemma_2_10 G hB X hXc _ (isHole_of_IHole hH) (by rw [hlen]; omega)
    (fun v hv hvX => by
      obtain ⟨u, hu, rfl⟩ := mem_range_map.mp hv
      rcases u with _ | u
      · rw [hc172_zero] at hvX; exact ha0X hvX
      · by_cases hu' : u ≤ ℓ
        · rw [hc172_succ _ _ _ hu'] at hvX; exact hpX u hu' hvX
        · have : u = ℓ + 1 := by omega
          subst this
          rw [show ℓ + 1 + 1 = ℓ + 2 from rfl, hc172_last] at hvX; exact hb0X hvX)
    (fun i v hv => by
      obtain ⟨hi, rfl⟩ := get_rm.mp hv
      rw [hlen]
      rcases i with _ | u
      · rw [hc172_zero]; simp [hc0]
      · by_cases hu' : u ≤ ℓ
        · rw [hc172_succ _ _ _ hu']; simp only [hnc u hu', false_iff]; omega
        · have : u = ℓ + 1 := by omega
          subst this
          rw [show ℓ + 1 + 1 = ℓ + 2 from rfl, hc172_last]; simp [hc1]) with
    ⟨x, hx, hxC⟩ | ⟨u, hu, w, hw, hn, h1, h2⟩
  · left
    refine ⟨x, hx, fun t ht h => ?_⟩
    have := (hxC (t + 1) (p t) (hCi t ht)).mp h
    rw [hlen] at this; omega
  · right
    refine ⟨u, hu, w, hw, hn, fun t ht => ?_, fun t ht => ?_⟩
    · rw [h1 (t + 1) (p t) (hCi t ht), hlen]; omega
    · rw [h2 (t + 1) (p t) (hCi t ht), hlen]; omega
end SPGT.S17
set_option autoImplicit false
open StrongPerfectGraph.Main SPGT SPGT.RR SPGT.S17
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F7 G) (F Y : Set V) (hFY : Disjoint F Y) (hFc : IsConnectedSet G F)
    (hYc : IsConnectedSet Gᶜ Y) (a0 b0 a b : V) (ha0 : a0 ∉ F ∧ a0 ∉ Y)
    (hb0 : b0 ∉ F ∧ b0 ∉ Y) (haF : a ∈ F) (hbF : b ∈ F) (hpath : IsInducedPath G [a, a0, b0, b])
    (ha0Y : IsCompleteTo G a0 Y) (hb0Y : IsCompleteTo G b0 Y) (haY : ¬ IsCompleteTo G a Y)
    (hbY : ¬ IsCompleteTo G b Y) (ha0F : ∀ f ∈ F, G.Adj a0 f ↔ f = a)
    (hb0F : ∀ f ∈ F, G.Adj b0 f ↔ f = b) (hFa : IsConnectedSet G (F \ {a}))
    (hFb : IsConnectedSet G (F \ {b})) :
    (∃ y ∈ Y, ∀ f ∈ F, ¬ G.Adj y f) ∨
      ∃ y1 ∈ Y, ∃ y2 ∈ Y, ¬ G.Adj y1 y2 ∧ (∀ f ∈ F, G.Adj y1 f ↔ f = a) ∧
        (∀ f ∈ F, G.Adj y2 f ↔ f = b) := by
  classical
  have hB : IsBerge G := hG.1.1.1.1
  have hOW : ¬ ContainsOddWheel G := hG.2.1
  have e3 : IP G (fun t => [a, a0, b0, b].getD t a) 3 := IP_of_isInducedPath hpath a
  have aa0 : G.Adj a a0 := by simpa using (e3.adj 0 1 (by norm_num) (by norm_num)).mpr (by omega)
  have a0b0 : G.Adj a0 b0 := by
    simpa using (e3.adj 1 2 (by norm_num) (by norm_num)).mpr (by omega)
  have b0b : G.Adj b0 b := by simpa using (e3.adj 2 3 (by norm_num) (by norm_num)).mpr (by omega)
  have hnab : ¬ G.Adj a b := by
    intro h; have := (e3.adj 0 3 (by norm_num) (by norm_num)).mp (by simpa using h); omega
  have hab : a ≠ b := by
    intro h; have := e3.inj 0 3 (by norm_num) (by norm_num) (by simpa using h); omega
  have hFY' : ∀ v, v ∈ F → v ∉ Y := fun v hv hvY => Set.disjoint_left.mp hFY hv hvY
  let Fs : Finset V := Finset.univ.filter (· ∈ F)
  let Ys : Finset V := Finset.univ.filter (· ∈ Y)
  have hFs : ∀ v, v ∈ Fs ↔ v ∈ F := by simp [Fs]
  have hYs : ∀ v, v ∈ Ys ↔ v ∈ Y := by simp [Ys]
  have hFr := reach_of_isConn hFs hFc
  have hYne : Y.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact haY (by rw [h]; intro x hx; exact absurd hx (Set.notMem_empty x))
  have hYac : AC G Ys := ⟨⟨hYne.some, (hYs _).mpr hYne.some_mem⟩, reach_of_isConn hYs hYc⟩
  have hXC : ∀ v, v ∉ Y → IsCompleteTo G v Y → XC G Ys v := fun v hv hc =>
    ⟨fun h => hv ((hYs v).mp h), fun x hx => hc x ((hYs x).mp hx)⟩
  by_cases h0 : ∃ y ∈ Y, ∀ f ∈ F, ¬ G.Adj y f
  · exact Or.inl h0
  push Not at h0
  have pathfacts : ∀ ℓ p, IP G p ℓ → p 0 = a → p ℓ = b → (∀ t, t ≤ ℓ → p t ∈ F) →
      2 ≤ ℓ ∧ (∀ t, t ≤ ℓ → (G.Adj a0 (p t) ↔ t = 0)) ∧
      (∀ t, t ≤ ℓ → (G.Adj b0 (p t) ↔ t = ℓ)) ∧ (∀ t, t ≤ ℓ → p t ≠ a0 ∧ p t ≠ b0) := by
    intro ℓ p hp hp0 hpl hpF
    refine ⟨?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ⟨?_, ?_⟩⟩
    · by_contra h
      rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
      · exact hab (hp0.symm.trans hpl)
      · have := (hp.adj 0 1 (by omega) (by omega)).mpr (by omega)
        rw [hp0, hpl] at this; exact hnab this
    · rw [ha0F _ (hpF t ht), ← hp0]
      exact ⟨fun h => hp.inj _ _ ht (Nat.zero_le _) h, fun h => h ▸ rfl⟩
    · rw [hb0F _ (hpF t ht), ← hpl]
      exact ⟨fun h => hp.inj _ _ ht le_rfl h, fun h => h ▸ rfl⟩
    · exact fun h => ha0.1 (h ▸ hpF t ht)
    · exact fun h => hb0.1 (h ▸ hpF t ht)
  obtain ⟨ℓ, p, hp, hp0, hpl, hpF⟩ := exists_induced_path G Fs ((hFs a).mpr haF)
    ((hFs b).mpr hbF) (hFr _ ((hFs a).mpr haF) _ ((hFs b).mpr hbF))
  have hpF' : ∀ t, t ≤ ℓ → p t ∈ F := fun t ht => (hFs _).mp (hpF t ht)
  obtain ⟨hℓ, hpa0, hpb0, hpne⟩ := pathfacts ℓ p hp hp0 hpl hpF'
  have hnc : ∀ t, t ≤ ℓ → ¬ IsCompleteTo G (p t) Y := by
    intro t ht hc
    refine lemW hB hOW hYac hp (by omega) a0b0 hpa0 hpb0 hpne
      (fun t ht h => hFY' _ (hpF' t ht) ((hYs _).mp h)) (hXC a0 ha0.2 ha0Y) (hXC b0 hb0.2 hb0Y)
      (fun h => haY ?_) (fun h => hbY ?_) ⟨t, ht, hXC _ (hFY' _ (hpF' t ht)) hc⟩
    · rw [← hp0]; exact fun x hx => h.2 x ((hYs x).mpr hx)
    · rw [← hpl]; exact fun x hx => h.2 x ((hYs x).mpr hx)
  rcases apply210 hB hYc hp hℓ a0b0 hpa0 hpb0 hpne (fun t ht => hFY' _ (hpF' t ht)) ha0.2 hb0.2
    ha0Y hb0Y hnc with ⟨x, hxY, hxp⟩ | ⟨y1, hy1, y2, hy2, hy12, hy1p, hy2p⟩
  · 
    exfalso
    obtain ⟨f, hfF, hfx⟩ := h0 x hxY
    have hxa : ¬ G.Adj x a := by rw [← hp0]; exact hxp 0 (Nat.zero_le _)
    have hxb : ¬ G.Adj x b := by rw [← hpl]; exact hxp ℓ le_rfl
    have hxa0 : G.Adj a0 x := ha0Y x hxY
    have hxb0 : G.Adj b0 x := hb0Y x hxY
    have hxF : x ∉ F := fun h => hFY' x h hxY
    have two : ∀ g ∈ F, ¬ ((G.Adj g a0 ∧ G.Adj g b0) ∨ (G.Adj g a0 ∧ G.Adj g x) ∨
        (G.Adj g b0 ∧ G.Adj g x)) := by
      intro g hg h
      have ea : G.Adj g a0 → g = a := fun h' => (ha0F g hg).mp h'.symm
      have eb : G.Adj g b0 → g = b := fun h' => (hb0F g hg).mp h'.symm
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab ((ea h1).symm.trans (eb h2))
      · rw [ea h1] at h2; exact hxa h2.symm
      · rw [eb h1] at h2; exact hxb h2.symm
    rcases SPGT.crst_17_1 G hG ![a0, b0, x]
      (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        · exact a0b0
        · exact hxa0
        · exact a0b0.symm
        · exact hxb0
        · exact hxa0.symm
        · exact hxb0.symm) F hFc
      (fun i => by fin_cases i <;> simp [ha0.1, hb0.1, hxF])
      (fun i => by
        fin_cases i
        · exact ⟨a, haF, aa0.symm⟩
        · exact ⟨b, hbF, b0b⟩
        · exact ⟨f, hfF, hfx⟩) with ⟨c, hcF, hctri, hcadj⟩ | ⟨g, hgF, i, j, hij, hgi, hgj⟩
    · have h0' : c 0 = a := (ha0F _ (hcF 0)).mp (by simpa using (hcadj 0 0).mpr rfl)
      have h1' : c 1 = b := (hb0F _ (hcF 1)).mp (by simpa using (hcadj 1 1).mpr rfl)
      have := hctri 0 1 (by decide)
      rw [h0', h1'] at this
      exact hnab this
    · apply two g hgF
      fin_cases i <;> fin_cases j <;> simp at hij hgi hgj <;> tauto
  have hy1a : G.Adj y1 a := by rw [← hp0]; exact (hy1p 0 (Nat.zero_le _)).mpr rfl
  have hy1b : ¬ G.Adj y1 b := by
    rw [← hpl]; intro h; have := (hy1p ℓ le_rfl).mp h; omega
  have hy2b : G.Adj y2 b := by rw [← hpl]; exact (hy2p ℓ le_rfl).mpr rfl
  have hy2a : ¬ G.Adj y2 a := by
    rw [← hp0]; intro h; have := (hy2p 0 (Nat.zero_le _)).mp h; omega
  have hy12ne : y1 ≠ y2 := fun h => hy2a (h ▸ hy1a)
  have hy1F : y1 ∉ F := fun h => hFY' y1 h hy1
  have hy2F : y2 ∉ F := fun h => hFY' y2 h hy2
  have claim2 : ∀ ℓ' p', IP G p' ℓ' → p' 0 = a → p' ℓ' = b → (∀ t, t ≤ ℓ' → p' t ∈ F) →
      ∀ t, 0 < t → t < ℓ' → ¬ G.Adj y1 (p' t) ∧ ¬ G.Adj y2 (p' t) := by
    intro ℓ' p' hp' h0' hl' hF' t ht0 htl
    obtain ⟨hℓ', ha0', hb0', hne'⟩ := pathfacts ℓ' p' hp' h0' hl' hF'
    have hX2 : AC G ({y1, y2} : Finset V) := AC_pair hy12ne hy12
    have hmem2 : ∀ v, v ∈ ({y1, y2} : Finset V) ↔ v = y1 ∨ v = y2 := by simp
    have hpX2 : ∀ t, t ≤ ℓ' → p' t ∉ ({y1, y2} : Finset V) := by
      intro t ht h
      rcases (hmem2 _).mp h with h | h
      · exact hy1F (h ▸ hF' t ht)
      · exact hy2F (h ▸ hF' t ht)
    have hcpl : ∀ v, IsCompleteTo G v (({y1, y2} : Finset V) : Set V) ↔
        G.Adj v y1 ∧ G.Adj v y2 := by
      intro v; simp [IsCompleteTo]
    have ha0X : XC G {y1, y2} a0 := ⟨fun h => by
      rcases (hmem2 _).mp h with h | h
      · exact ha0.2 (h ▸ hy1)
      · exact ha0.2 (h ▸ hy2), fun x hx => by
      rcases (hmem2 _).mp hx with h | h <;> rw [h]
      · exact ha0Y y1 hy1
      · exact ha0Y y2 hy2⟩
    have hb0X : XC G {y1, y2} b0 := ⟨fun h => by
      rcases (hmem2 _).mp h with h | h
      · exact hb0.2 (h ▸ hy1)
      · exact hb0.2 (h ▸ hy2), fun x hx => by
      rcases (hmem2 _).mp hx with h | h <;> rw [h]
      · exact hb0Y y1 hy1
      · exact hb0Y y2 hy2⟩
    by_cases hcx : ∃ t, t ≤ ℓ' ∧ XC G {y1, y2} (p' t)
    · exfalso
      refine lemW hB hOW hX2 hp' (by omega) a0b0 ha0' hb0' hne' hpX2 ha0X hb0X
        (fun h => hy2a ?_) (fun h => hy1b ?_) hcx
      · rw [← h0']; exact (h.2 y2 (by simp)).symm
      · rw [← hl']; exact (h.2 y1 (by simp)).symm
    · have hnc' : ∀ t, t ≤ ℓ' → ¬ IsCompleteTo G (p' t) (({y1, y2} : Finset V) : Set V) := by
        intro t ht h
        rw [hcpl] at h
        refine hcx ⟨t, ht, hpX2 t ht, fun x hx => ?_⟩
        rcases (hmem2 _).mp hx with hx | hx <;> rw [hx]
        · exact h.1
        · exact h.2
      rcases apply210 hB (isConn_of_AC hX2) hp' hℓ' a0b0 ha0' hb0' hne'
        (fun t ht h => hpX2 t ht (Finset.mem_coe.mp h)) (fun h => ha0X.1 (Finset.mem_coe.mp h))
        (fun h => hb0X.1 (Finset.mem_coe.mp h)) (fun x hx => ha0X.2 x (Finset.mem_coe.mp hx))
        (fun x hx => hb0X.2 x (Finset.mem_coe.mp hx)) hnc' with
        ⟨x, hx, hxp⟩ | ⟨u, hu, w, hw, -, hup, hwp⟩
      · exfalso
        rcases (hmem2 _).mp (Finset.mem_coe.mp hx) with rfl | rfl
        · exact hxp 0 (Nat.zero_le _) (by rw [h0']; exact hy1a)
        · exact hxp ℓ' le_rfl (by rw [hl']; exact hy2b)
      · have hu1 : u = y1 := by
          rcases (hmem2 _).mp (Finset.mem_coe.mp hu) with h | h
          · exact h
          · exfalso; have := (hup ℓ' le_rfl).mp (by rw [hl', h]; exact hy2b); omega
        have hw2 : w = y2 := by
          rcases (hmem2 _).mp (Finset.mem_coe.mp hw) with h | h
          · exfalso; have := (hwp 0 (Nat.zero_le _)).mp (by rw [h0', h]; exact hy1a); omega
          · exact h
        subst hu1 hw2
        exact ⟨fun h => by have := (hup t (by omega)).mp h; omega,
          fun h => by have := (hwp t (by omega)).mp h; omega⟩
  by_cases hst : (∀ f ∈ F, G.Adj y1 f ↔ f = a) ∧ (∀ f ∈ F, G.Adj y2 f ↔ f = b)
  · exact Or.inr ⟨y1, hy1, y2, hy2, hy12, hst.1, hst.2⟩
  exfalso
  obtain ⟨f, hfF, hfa, hfb, hfy⟩ : ∃ f ∈ F, f ≠ a ∧ f ≠ b ∧ (G.Adj y1 f ∨ G.Adj y2 f) := by
    rcases not_and_or.mp hst with h | h
    · obtain ⟨f, hf, hfi⟩ : ∃ f ∈ F, ¬ (G.Adj y1 f ↔ f = a) := by
        by_contra hc
        exact h (fun f hf => by by_contra hn; exact hc ⟨f, hf, hn⟩)
      by_cases hfa : f = a
      · exact absurd (iff_of_true (hfa ▸ hy1a) hfa) hfi
      · have hy : G.Adj y1 f := by by_contra hn; exact hfi (iff_of_false hn hfa)
        exact ⟨f, hf, hfa, fun h => hy1b (h ▸ hy), Or.inl hy⟩
    · obtain ⟨f, hf, hfi⟩ : ∃ f ∈ F, ¬ (G.Adj y2 f ↔ f = b) := by
        by_contra hc
        exact h (fun f hf => by by_contra hn; exact hc ⟨f, hf, hn⟩)
      by_cases hfb : f = b
      · exact absurd (iff_of_true (hfb ▸ hy2b) hfb) hfi
      · have hy : G.Adj y2 f := by by_contra hn; exact hfi (iff_of_false hn hfb)
        exact ⟨f, hf, fun h => hy2a (h ▸ hy), hfb, Or.inr hy⟩
  let Good : Finset V → Prop := fun S => S ⊆ Fs ∧ a ∉ S ∧ b ∉ S ∧ AC Gᶜ S ∧
    (∃ g ∈ S, G.Adj a g) ∧ (∃ g ∈ S, G.Adj b g) ∧ (∃ g ∈ S, G.Adj y1 g ∨ G.Adj y2 g)
  have hS0 : ∃ S, Good S := by
    have hea : ∀ v, v ∈ Fs.erase a ↔ v ∈ F \ {a} := by
      intro v; simp [hFs, and_comm]
    have heb : ∀ v, v ∈ Fs.erase b ↔ v ∈ F \ {b} := by
      intro v; simp [hFs, and_comm]
    have hra := reach_of_isConn hea hFa
    have hrb := reach_of_isConn heb hFb
    have hfa' : f ∈ Fs.erase a := Finset.mem_erase.mpr ⟨hfa, (hFs f).mpr hfF⟩
    have hfb' : f ∈ Fs.erase b := Finset.mem_erase.mpr ⟨hfb, (hFs f).mpr hfF⟩
    have haB : a ∈ Fs.erase b := Finset.mem_erase.mpr ⟨hab, (hFs a).mpr haF⟩
    have hbA : b ∈ Fs.erase a := Finset.mem_erase.mpr ⟨hab.symm, (hFs b).mpr hbF⟩
    obtain ⟨ℓr, r, hr, hr0, hrl, hrF⟩ := exists_induced_path G (Fs.erase b) hfb' haB
      (hrb _ hfb' _ haB)
    obtain ⟨ℓs, s, hs, hs0, hsl, hsF⟩ := exists_induced_path G (Fs.erase a) hfa' hbA
      (hra _ hfa' _ hbA)
    have hℓr : 1 ≤ ℓr := by
      rcases Nat.eq_zero_or_pos ℓr with h | h
      · subst h; exact absurd (hr0.symm.trans hrl) hfa
      · exact h
    have hℓs : 1 ≤ ℓs := by
      rcases Nat.eq_zero_or_pos ℓs with h | h
      · subst h; exact absurd (hs0.symm.trans hsl) hfb
      · exact h
    let S0 := (Finset.range ℓr).image r ∪ (Finset.range ℓs).image s
    have hmS : ∀ v, v ∈ S0 ↔ (∃ t, t < ℓr ∧ r t = v) ∨ (∃ t, t < ℓs ∧ s t = v) := by
      intro v; simp [S0]
    have hrS : ∀ t, t < ℓr → r t ∈ S0 := fun t ht => (hmS _).mpr (Or.inl ⟨t, ht, rfl⟩)
    have hsS : ∀ t, t < ℓs → s t ∈ S0 := fun t ht => (hmS _).mpr (Or.inr ⟨t, ht, rfl⟩)
    have hreach : ∀ v ∈ S0, (Hgraph G S0).Reachable f v := by
      intro v hv
      rcases (hmS v).mp hv with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [← hr0]; exact reach_seg' hr S0 (Nat.zero_le _) (by omega) (fun t' _ h2 => hrS t' (by omega))
      · rw [← hs0]; exact reach_seg' hs S0 (Nat.zero_le _) (by omega) (fun t' _ h2 => hsS t' (by omega))
    refine ⟨S0, fun v hv => ?_, fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_⟩
    · rcases (hmS v).mp hv with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact Finset.mem_of_mem_erase (hrF t (by omega))
      · exact Finset.mem_of_mem_erase (hsF t (by omega))
    · rcases (hmS a).mp h with ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
      · have := hr.inj t ℓr (by omega) le_rfl (h'.trans hrl.symm); omega
      · exact (Finset.mem_erase.mp (hsF t (by omega))).1 h'
    · rcases (hmS b).mp h with ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
      · exact (Finset.mem_erase.mp (hrF t (by omega))).1 h'
      · have := hs.inj t ℓs (by omega) le_rfl (h'.trans hsl.symm); omega
    · rw [AC_compl_iff]
      exact ⟨⟨f, hr0 ▸ hrS 0 (by omega)⟩, fun u hu v hv => (hreach u hu).symm.trans (hreach v hv)⟩
    · refine ⟨r (ℓr - 1), hrS _ (by omega), ?_⟩
      rw [← hrl, SimpleGraph.adj_comm, hr.adj _ _ (by omega) le_rfl]; omega
    · refine ⟨s (ℓs - 1), hsS _ (by omega), ?_⟩
      rw [← hsl, SimpleGraph.adj_comm, hs.adj _ _ (by omega) le_rfl]; omega
    · exact ⟨f, hr0 ▸ hrS 0 (by omega), hfy⟩
  obtain ⟨S0, hS0⟩ := hS0
  obtain ⟨F', hF'G, hF'min⟩ := Finset.exists_min_image
    ((Finset.univ : Finset (Finset V)).filter Good) Finset.card
    ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0⟩⟩
  have hmin' : ∀ S, Good S → F'.card ≤ S.card := fun S hS =>
    hF'min S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
  obtain ⟨hF's, haF', hbF', hF'ac, ⟨ga, hga, haga⟩, ⟨gb, hgb, hbgb⟩, ⟨x, hx, hxy⟩⟩ :=
    (Finset.mem_filter.mp hF'G).2
  have hF'r := (AC_compl_iff.mp hF'ac).2
  have F'F : ∀ v ∈ F', v ∈ F := fun v hv => (hFs v).mp (hF's hv)
  let T' := insert a (insert b F')
  have haT : a ∈ T' := by simp [T']
  have hbT : b ∈ T' := by simp [T']
  have hF'T : F' ⊆ T' := fun v hv => by simp [T', hv]
  have hTF : ∀ v ∈ T', v ∈ F := by
    intro v hv
    simp only [T', Finset.mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · exact haF
    · exact hbF
    · exact F'F v hv
  obtain ⟨ℓπ, π, hπ, hπ0, hπl, hπT⟩ := exists_induced_path G T' haT hbT
    ((show (Hgraph G T').Adj a ga from ⟨haga, haT, hF'T hga⟩).reachable.trans
      ((reach_mono G hF'T (hF'r ga hga gb hgb)).trans
        (show (Hgraph G T').Adj gb b from ⟨hbgb.symm, hF'T hgb, hbT⟩).reachable))
  have hπF : ∀ t, t ≤ ℓπ → π t ∈ F := fun t ht => hTF _ (hπT t ht)
  obtain ⟨hℓπ, -, -, -⟩ := pathfacts ℓπ π hπ hπ0 hπl hπF
  have hπint : ∀ t, 0 < t → t < ℓπ → π t ∈ F' := by
    intro t h1 h2
    have h := hπT t (by omega)
    simp only [T', Finset.mem_insert] at h
    rcases h with h | h | h
    · have := hπ.inj t 0 (by omega) (by omega) (h.trans hπ0.symm); omega
    · have := hπ.inj t ℓπ (by omega) le_rfl (h.trans hπl.symm); omega
    · exact h
  have hπy := claim2 ℓπ π hπ hπ0 hπl hπF
  have hxπ : ∀ t, 0 < t → t < ℓπ → π t ≠ x := by
    intro t h1 h2 h
    rcases hxy with h' | h'
    · exact (hπy t h1 h2).1 (h ▸ h')
    · exact (hπy t h1 h2).2 (h ▸ h')
  have hπE : ∀ t, 0 < t → t < ℓπ → π t ∈ F'.erase x := fun t h1 h2 =>
    Finset.mem_erase.mpr ⟨hxπ t h1 h2, hπint t h1 h2⟩
  obtain ⟨K, hKs, hπ1K, hKac, hKcl, hKr⟩ := comp_exists' G (F'.erase x) (hπE 1 (by omega) (by omega))
  have hπK : ∀ t, 0 < t → t < ℓπ → π t ∈ K := fun t h1 h2 =>
    hKcl _ (hπE t h1 h2) (reach_seg' hπ (F'.erase x) h1 (by omega)
      (fun t' h1' h2' => hπE t' (by omega) (by omega)))
  have hKF' : K ⊆ F' := hKs.trans (Finset.erase_subset _ _)
  have haK : ∃ g ∈ K, G.Adj a g := ⟨π 1, hπ1K, by
    rw [← hπ0, hπ.adj 0 1 (by omega) (by omega)]; omega⟩
  have hbK : ∃ g ∈ K, G.Adj b g := ⟨π (ℓπ - 1), hπK _ (by omega) (by omega), by
    rw [← hπl, hπ.adj _ _ le_rfl (by omega)]; omega⟩
  obtain ⟨ℓσ, σ, hσ, hσ0, hσl, hσF⟩ := exists_induced_path G F' hx (hKF' hπ1K)
    (hF'r x hx _ (hKF' hπ1K))
  obtain ⟨j, -, hjl, hjK, hjm⟩ := exists_min (P := fun t => σ t ∈ K) (i := 0) (j := ℓσ)
    ⟨ℓσ, Nat.zero_le _, le_rfl, by rw [hσl]; exact hπ1K⟩
  have hxK : x ∉ K := fun h => (Finset.mem_erase.mp (hKs h)).1 rfl
  have hj1 : 1 ≤ j := by
    by_contra h
    have : j = 0 := by omega
    subst this
    exact hxK (hσ0 ▸ hjK)
  have hjx : σ (j - 1) = x := by
    by_contra hne
    have hmem : σ (j - 1) ∈ F'.erase x := Finset.mem_erase.mpr ⟨hne, hσF _ (by omega)⟩
    have hadj : G.Adj (σ j) (σ (j - 1)) := by rw [hσ.adj _ _ (by omega) (by omega)]; omega
    have := hKcl _ hmem ((hKr _ hjK).trans (SimpleGraph.Adj.reachable ⟨hadj, hKs hjK, hmem⟩))
    exact hjm (j - 1) (Nat.zero_le _) (by omega) this
  have hxadjK : G.Adj x (σ j) := by
    rw [← hjx, hσ.adj _ _ (by omega) (by omega)]; omega
  have hgood : Good (insert x K) := by
    have hKr' := (AC_compl_iff.mp hKac).2
    have hsub : K ⊆ insert x K := Finset.subset_insert _ _
    have hreach : ∀ v ∈ insert x K, (Hgraph G (insert x K)).Reachable (π 1) v := by
      intro v hv
      rcases Finset.mem_insert.mp hv with h | hv
      · rw [h]
        exact (reach_mono G hsub (hKr' _ hπ1K _ hjK)).trans
          (show (Hgraph G (insert x K)).Adj (σ j) x from
            ⟨hxadjK.symm, hsub hjK, Finset.mem_insert_self _ _⟩).reachable
      · exact reach_mono G hsub (hKr' _ hπ1K _ hv)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hF's hx
      · exact hF's (hKF' hv)
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact haF' (h ▸ hx)
      · exact haF' (hKF' h)
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hbF' (h ▸ hx)
      · exact hbF' (hKF' h)
    · rw [AC_compl_iff]
      exact ⟨⟨x, Finset.mem_insert_self _ _⟩, fun u hu v hv =>
        (hreach u hu).symm.trans (hreach v hv)⟩
    · obtain ⟨g, hg, h⟩ := haK; exact ⟨g, hsub hg, h⟩
    · obtain ⟨g, hg, h⟩ := hbK; exact ⟨g, hsub hg, h⟩
    · exact ⟨x, Finset.mem_insert_self _ _, hxy⟩
  have hcard := hmin' _ hgood
  have hcK : (insert x K).card ≤ K.card + 1 := Finset.card_insert_le _ _
  have hce : (F'.erase x).card + 1 = F'.card := Finset.card_erase_add_one hx
  have hKe : K = F'.erase x := Finset.eq_of_subset_of_card_le hKs (by omega)
  have hKy : ∀ g ∈ K, ¬ G.Adj y1 g ∧ ¬ G.Adj y2 g := by
    intro g hg
    by_contra hc
    have hc' : G.Adj y1 g ∨ G.Adj y2 g := by
      by_contra hn
      exact hc ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩
    have hgK : Good K := ⟨hKF'.trans hF's, fun h => haF' (hKF' h), fun h => hbF' (hKF' h),
      hKac, haK, hbK, ⟨g, hg, hc'⟩⟩
    have := hmin' K hgK
    rw [hKe] at this
    omega
  have hF'y : ∀ g ∈ F', g ≠ x → ¬ G.Adj y1 g ∧ ¬ G.Adj y2 g := fun g hg hgx =>
    hKy g (hKe ▸ Finset.mem_erase.mpr ⟨hgx, hg⟩)
  have side : ∀ e e0 e' d0 yA yB : V, e ∈ F → e ∉ F' → (∃ g ∈ F', G.Adj e g) →
      (∀ g ∈ F, G.Adj e0 g ↔ g = e) → (∀ g ∈ F, G.Adj d0 g ↔ g = e') → e' ∉ F' → e' ≠ e →
      yA ∈ Y → yB ∈ Y → ¬ G.Adj yA yB → yA ≠ yB → G.Adj yA x → ¬ G.Adj yA e →
      G.Adj yB e → G.Adj e0 yA → G.Adj d0 yA → G.Adj d0 yB → e0 ∉ F → d0 ∉ F → d0 ∉ Y →
      (∀ g ∈ F', g ≠ x → ¬ G.Adj yA g ∧ ¬ G.Adj yB g) → G.Adj yB x ∧ G.Adj x e := by
    intro e e0 e' d0 yA yB heF heF' hge he0F hd0F he'F' he'e hyA hyB hAB hAB' hAx hAe hBe
      he0A hd0A hd0B he0 hd0 hd0Y hyF'
    obtain ⟨g, hg, heg⟩ := hge
    let T := insert e F'
    have hF'T : F' ⊆ T := Finset.subset_insert _ _
    have heT : e ∈ T := Finset.mem_insert_self _ _
    obtain ⟨L, q, hq, hq0, hqL, hqT⟩ := exists_induced_path G T (hF'T hx) heT
      ((reach_mono G hF'T (hF'r x hx g hg)).trans
        (SimpleGraph.Adj.reachable ⟨heg.symm, hF'T hg, heT⟩))
    have hxe : x ≠ e := fun h => heF' (h ▸ hx)
    have hL : 1 ≤ L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · subst h; exact absurd (hq0.symm.trans hqL) hxe
      · exact h
    have hqF : ∀ t, t ≤ L → q t ∈ F := by
      intro t ht
      rcases Finset.mem_insert.mp (hqT t ht) with h | h
      · exact h ▸ heF
      · exact F'F _ h
    have hqF' : ∀ t, t < L → q t ∈ F' := by
      intro t ht
      rcases Finset.mem_insert.mp (hqT t (by omega)) with h | h
      · have := hq.inj t L (by omega) le_rfl (h.trans hqL.symm); omega
      · exact h
    have hqx : ∀ t, 0 < t → t ≤ L → q t ≠ x := by
      intro t h1 h2 h
      have := hq.inj t 0 h2 (Nat.zero_le _) (h.trans hq0.symm); omega
    have hqY : ∀ t, t ≤ L → q t ∉ Y := fun t ht => hFY' _ (hqF t ht)
    obtain ⟨h1, h2⟩ := endQ hB hq hL (yA := yA) (yB := yB) (c0 := e0) (d0 := d0)
      (by rw [hq0]; exact hAx)
      (fun t h1 h2 => by
        rcases Nat.lt_or_ge t L with h | h
        · exact (hyF' _ (hqF' t h) (hqx t h1 h2)).1
        · have : t = L := by omega
          subst this; rw [hqL]; exact hAe)
      (by rw [hqL]; exact hBe)
      (fun t h1 h2 => (hyF' _ (hqF' t h2) (hqx t h1 (by omega))).2)
      hAB hAB' he0A
      (fun t ht => by
        rw [he0F _ (hqF t ht), ← hqL]
        exact ⟨fun h => hq.inj _ _ ht le_rfl h, fun h => h ▸ rfl⟩)
      hd0A hd0B
      (fun t ht h => by
        have := (hd0F _ (hqF t ht)).mp h
        rcases Nat.lt_or_ge t L with h' | h'
        · exact he'F' (this ▸ hqF' t h')
        · have : t = L := by omega
          subst this; rw [hqL] at this; exact he'e this.symm)
      (fun t ht h => hqY t ht (h ▸ hyA)) (fun t ht h => hqY t ht (h ▸ hyB))
      (fun t ht h => he0 (h ▸ hqF t ht)) (fun t ht h => hd0 (h ▸ hqF t ht))
      (fun h => hd0Y (h ▸ hyA)) (fun h => hd0Y (h ▸ hyB))
    subst h2
    refine ⟨by rw [← hq0]; exact h1, ?_⟩
    rw [← hq0, ← hqL, hq.adj 0 1 (by omega) le_rfl]; omega
  have sideB : G.Adj y1 x → G.Adj y2 x ∧ G.Adj x b := fun h =>
    side b b0 a a0 y1 y2 hbF hbF' ⟨gb, hgb, hbgb⟩ hb0F ha0F haF' hab hy1 hy2 hy12 hy12ne h hy1b
      hy2b (hb0Y y1 hy1) (ha0Y y1 hy1) (ha0Y y2 hy2) hb0.1 ha0.1 ha0.2 hF'y
  have sideA : G.Adj y2 x → G.Adj y1 x ∧ G.Adj x a := fun h =>
    side a a0 b b0 y2 y1 haF haF' ⟨ga, hga, haga⟩ ha0F hb0F hbF' hab.symm hy2 hy1
      (fun h' => hy12 h'.symm) hy12ne.symm h hy2a hy1a (ha0Y y2 hy2) (hb0Y y2 hy2)
      (hb0Y y1 hy1) ha0.1 hb0.1 hb0.2 (fun g hg hgx => (hF'y g hg hgx).symm)
  have hyx : G.Adj y1 x ∧ G.Adj y2 x := by
    rcases hxy with h | h
    · exact ⟨h, (sideB h).1⟩
    · exact ⟨(sideA h).1, h⟩
  have hxb := (sideB hyx.1).2
  have hxa := (sideA hyx.2).2
  have hxF : x ∈ F := F'F x hx
  have hxa' : x ≠ a := fun h => haF' (h ▸ hx)
  have hxb' : x ≠ b := fun h => hbF' (h ▸ hx)
  have hH := hole_of_append e3 (IP.single G x)
    (fun i j hi hj => by
      interval_cases i <;> simp
      · exact hxa'.symm
      · exact fun h => ha0.1 (h ▸ hxF)
      · exact fun h => hb0.1 (h ▸ hxF)
      · exact hxb'.symm)
    (fun i j hi hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      interval_cases i <;> simp
      · exact hxa.symm
      · intro h; exact hxa' ((ha0F x hxF).mp h)
      · intro h; exact hxb' ((hb0F x hxF).mp h)
      · exact hxb.symm)
    (by norm_num)
  have := hH.even hB.1
  exact absurd this (by decide)
