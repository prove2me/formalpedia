-- Prove2me | solution 1 for SPGT.S16.crst_15_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:56:27.549943+00:00
-- url     : https://prove2.me/submissions/3c7a338c-8c8c-4940-886c-01015ccc31d2

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Theorems.hex_13.hex_97.Thm_SPGT_S10_appears_of_appearance
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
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
def cadj (m i j : ℕ) : Prop := i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = m) ∨ (j = 0 ∧ i + 1 = m)
theorem IHole_of_isHole {H : SimpleGraph V} {L : List V} (h : IsHole H L) (d : V) :
    IHole H (fun t => L.getD t d) L.length := by
  obtain ⟨h4, hnd, hadj⟩ := h
  refine ⟨h4, fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · rw [getD_eq_getElem' d hi, getD_eq_getElem' d hj] at hij
    exact hnd.getElem_inj_iff.mp hij
  · rw [getD_eq_getElem' d hi, getD_eq_getElem' d hj]
    have := hadj ⟨i, hi⟩ ⟨j, hj⟩
    simp only [List.get_eq_getElem] at this
    rw [this, succ_mod_eq' hi, succ_mod_eq' hj]
    split_ifs <;> omega
theorem _root_.SPGT.RR.IHole.adj' {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) {i j : ℕ}
    (hi : i < m) (hj : j < m) : H.Adj (c i) (c j) ↔ cadj m i j := h.adj i j hi hj
theorem _root_.SPGT.RR.IHole.comp {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) (σ : ℕ → ℕ)
    (hσ : ∀ t, t < m → σ t < m) (hinj : ∀ s t, s < m → t < m → σ s = σ t → s = t)
    (hadj : ∀ s t, s < m → t < m → (cadj m (σ s) (σ t) ↔ cadj m s t)) :
    IHole H (fun t => c (σ t)) m :=
  ⟨h.four, fun i j hi hj hij => hinj i j hi hj (h.inj _ _ (hσ i hi) (hσ j hj) hij),
   fun i j hi hj => by rw [h.adj _ _ (hσ i hi) (hσ j hj)]; exact hadj i j hi hj⟩
def rotI (m i t : ℕ) : ℕ := if i + t < m then i + t else i + t - m
def refI (m i t : ℕ) : ℕ := if t ≤ i then i - t else i + m - t
theorem hole_start {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) {i j : ℕ}
    (hi : i < m) (hj : j < m) (hadj : H.Adj (c i) (c j)) :
    ∃ c' : ℕ → V, IHole H c' m ∧ c' 0 = c i ∧ c' 1 = c j ∧
      (∀ t, t < m → ∃ s, s < m ∧ c' t = c s) ∧ (∀ s, s < m → ∃ t, t < m ∧ c' t = c s) := by
  have h4 := h.four
  have ha := (h.adj' hi hj).mp hadj
  unfold cadj at ha
  by_cases hdir : j = i + 1 ∨ (i + 1 = m ∧ j = 0)
  · refine ⟨fun t => c (rotI m i t), h.comp _ (fun t ht => ?_) (fun s t hs ht hst => ?_)
      (fun s t hs ht => ?_), ?_, ?_, fun t ht => ⟨rotI m i t, ?_, rfl⟩, fun s hs => ?_⟩
    · unfold rotI; split_ifs <;> omega
    · unfold rotI at hst; split_ifs at hst <;> omega
    · unfold rotI cadj; split_ifs <;> omega
    · simp only [rotI]; split_ifs <;> first | rfl | omega
    · simp only [rotI]; congr 1; split_ifs <;> omega
    · unfold rotI; split_ifs <;> omega
    · refine ⟨if i ≤ s then s - i else s + m - i, by split_ifs <;> omega, ?_⟩
      simp only [rotI]; congr 1; split_ifs <;> omega
  · refine ⟨fun t => c (refI m i t), h.comp _ (fun t ht => ?_) (fun s t hs ht hst => ?_)
      (fun s t hs ht => ?_), ?_, ?_, fun t ht => ⟨refI m i t, ?_, rfl⟩, fun s hs => ?_⟩
    · unfold refI; split_ifs <;> omega
    · unfold refI at hst; split_ifs at hst <;> omega
    · unfold refI cadj; split_ifs <;> omega
    · simp [refI]
    · simp only [refI]; congr 1; split_ifs <;> omega
    · unfold refI; split_ifs <;> omega
    · refine ⟨if s ≤ i then i - s else i + m - s, by split_ifs <;> omega, ?_⟩
      simp only [refI]; congr 1; split_ifs <;> omega
theorem no_triangle {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) {a b d : ℕ}
    (ha : a < m) (hb : b < m) (hd : d < m) (h1 : H.Adj (c a) (c b)) (h2 : H.Adj (c a) (c d))
    (h3 : H.Adj (c b) (c d)) : False := by
  have h4 := h.four
  rw [h.adj' ha hb] at h1
  rw [h.adj' ha hd] at h2
  rw [h.adj' hb hd] at h3
  unfold cadj at h1 h2 h3
  omega
theorem mem_index {L : List V} {v : V} (hv : v ∈ L) (d : V) : ∃ t, t < L.length ∧ L.getD t d = v := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  exact ⟨t, ht, getD_eq_getElem' d ht⟩
def ρDD : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4
  | Sum.inl 0 => Sum.inl 2
  | Sum.inl 1 => Sum.inl 3
  | Sum.inl 2 => Sum.inr 0
  | Sum.inl 3 => Sum.inr 1
  | Sum.inr 0 => Sum.inr 3
  | Sum.inr 1 => Sum.inr 2
  | Sum.inr 2 => Sum.inl 1
  | Sum.inr 3 => Sum.inl 0
theorem ρDD_inj : Function.Injective ρDD := by
  intro x y h
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp_all [ρDD]
theorem ρDD_adj : ∀ x y, (ρDD x ≠ ρDD y ∧ ¬ DDAdj (ρDD x) (ρDD y)) ↔ DDAdj x y := by
  intro x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [ρDD, DDAdj]
theorem noDD_compl {G : SimpleGraph V} (h : ¬ ContainsDoubleDiamond G) :
    ¬ ContainsDoubleDiamond Gᶜ := by
  rintro ⟨f, hf, hadj⟩
  apply h
  refine ⟨f ∘ ρDD, hf.comp ρDD_inj, fun x y => ?_⟩
  simp only [Function.comp]
  rw [← ρDD_adj x y]
  constructor
  · intro hxy
    refine ⟨fun he => G.loopless.irrefl _ (by rw [he] at hxy; exact hxy), fun hd => ?_⟩
    have := (hadj _ _).mpr hd
    exact this.2 hxy
  · rintro ⟨hne, hnd⟩
    by_contra hn
    exact hnd ((hadj _ _).mp ⟨fun he => hne (hf he), hn⟩)
theorem F6_compl {G : SimpleGraph V} (h : F6 G) : F6 Gᶜ := by
  obtain ⟨⟨⟨hB, hK1, hK2⟩, hL1, hL2⟩, hDD⟩ := h
  refine ⟨⟨⟨⟨hB.2, by rw [compl_compl]; exact hB.1⟩, hK2, by rw [compl_compl]; exact hK1⟩, hL2,
    by rw [compl_compl]; exact hL1⟩, noDD_compl hDD⟩
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem modc {a t m : ℕ} (h : a + t < 2 * m) :
    (a + t) % m = if a + t < m then a + t else a + t - m := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
theorem holeSeg {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (hc : IHole H c m) {a L : ℕ} (ha : a < m)
    (hL : L + 2 ≤ m) : IP H (fun t => c ((a + t) % m)) L := by
  refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · have := hc.inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hij
    rw [modc (by omega), modc (by omega)] at this
    split_ifs at this <;> omega
  · rw [hc.adj' (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), modc (a := a) (t := i) (by omega),
      modc (a := a) (t := j) (by omega)]
    unfold cadj
    split_ifs <;> omega
theorem segConn [DecidableEq V] {H : SimpleGraph V} {q : ℕ → V} {L : ℕ} (hq : IP H q L) (a b : ℕ)
    (hb : b ≤ L) : IsConnectedSet H (((Finset.Icc a b).image q : Finset V) : Set V) := by
  refine isConn_of_reach (fun u hu v hv => ?_)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.mem_Icc] at hi hj
  rcases le_total i j with h | h
  · exact reach_seg' hq _ h (by omega)
      (fun t h1 h2 => Finset.mem_image_of_mem q (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · exact (reach_seg' hq _ h (by omega)
      (fun t h1 h2 => Finset.mem_image_of_mem q (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).symm
theorem cpl_iff [DecidableEq V] {G : SimpleGraph V} {q : ℕ → V} {a b : ℕ} {v : V} :
    IsCompleteTo G v (((Finset.Icc a b).image q : Finset V) : Set V) ↔
      ∀ t, a ≤ t → t ≤ b → G.Adj v (q t) := by
  unfold IsCompleteTo
  constructor
  · intro h t h1 h2
    exact h _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_Icc.mpr ⟨h1, h2⟩)))
  · intro h x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [Finset.mem_Icc] at ht
    exact h t ht.1 ht.2
theorem notin_img [DecidableEq V] {q : ℕ → V} {a b : ℕ} {v : V}
    (h : ∀ t, a ≤ t → t ≤ b → q t ≠ v) : v ∉ (((Finset.Icc a b).image q : Finset V) : Set V) := by
  intro hv
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  rw [Finset.mem_Icc] at ht
  exact h t ht.1 ht.2 he
theorem gadj_iff {G : SimpleGraph V} {u v : V} (huv : u ≠ v) : Gᶜ.Adj u v ↔ ¬ G.Adj u v := by
  simp [SimpleGraph.compl_adj, huv]
theorem apexC {G : SimpleGraph V} (hB : IsBerge G) {r : ℕ → V} {L : ℕ} (hr : IP Gᶜ r L)
    (hL : 2 ≤ L) (hodd : Odd L) (z : V) (hz : ∀ t, t ≤ L → z ≠ r t) (h0 : ¬ G.Adj z (r 0))
    (hL' : ¬ G.Adj z (r L)) (hm : ∀ t, 0 < t → t < L → G.Adj z (r t)) : False := by
  have := apex_even hB.2 hr hL z hz ((gadj_iff (hz 0 (by omega))).mpr h0)
    ((gadj_iff (hz L le_rfl)).mpr hL')
    (fun t h1 h2 h => ((gadj_iff (hz t (by omega))).mp h) (hm t h1 h2))
  exact (Nat.not_even_iff_odd.mpr hodd) this
theorem closeC {G : SimpleGraph V} (hB : IsBerge G) {r : ℕ → V} {L : ℕ} (hr : IP Gᶜ r L)
    (hL : 1 ≤ L) {x y : V} (hxy0 : x ≠ y) (hxy : ¬ G.Adj x y) (hdx : ∀ t, t ≤ L → r t ≠ x)
    (hdy : ∀ t, t ≤ L → r t ≠ y) (h0y : ¬ G.Adj (r 0) y) (hLx : ¬ G.Adj (r L) x)
    (hmx : ∀ t, t < L → G.Adj (r t) x) (hmy : ∀ t, 0 < t → t ≤ L → G.Adj (r t) y) :
    Even (L + 3) :=
  close_even hB.2 hr hL ((gadj_iff hxy0).mpr hxy) hdx hdy ((gadj_iff (hdy 0 (by omega))).mpr h0y)
    ((gadj_iff (hdx L le_rfl)).mpr hLx)
    (fun t ht h => ((gadj_iff (hdx t (by omega))).mp h) (hmx t ht))
    (fun t h1 h2 h => ((gadj_iff (hdy t h2)).mp h) (hmy t h1 h2))
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT
def lkE : List (ℕ × ℕ) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(6,0),(6,2),(6,3),(6,5),(7,0),(7,1),(7,3),(7,4)]
def ddE : List (ℕ × ℕ) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(6,0),(6,2),(6,3),(6,4),(7,0),(7,1),(7,3),(7,5)]
def eB (E : List (ℕ × ℕ)) (i j : Fin 8) : Bool :=
  E.any (fun e => (e.1 == i.val && e.2 == j.val) || (e.2 == i.val && e.1 == j.val))
def MLK : SimpleGraph (Fin 8) where
  Adj i j := eB lkE i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
def MDD : SimpleGraph (Fin 8) where
  Adj i j := eB ddE i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel MLK.Adj := fun i j => inferInstanceAs (Decidable (eB lkE i j = true))
instance : DecidableRel MDD.Adj := fun i j => inferInstanceAs (Decidable (eB ddE i j = true))
def Rlk : Fin 4 → Fin 4 → List (Fin 8)
  | 0, 1 => [5, 4] | 1, 0 => [4, 5]
  | 0, 2 => [0] | 2, 0 => [0]
  | 0, 3 => [6] | 3, 0 => [6]
  | 1, 2 => [7] | 2, 1 => [7]
  | 1, 3 => [3] | 3, 1 => [3]
  | 2, 3 => [1, 2] | 3, 2 => [2, 1]
  | _, _ => []
def colLK : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
theorem isApp_LK : IsAppearance (⊤ : SimpleGraph (Fin 4)) MLK Rlk := by
  refine ⟨?_, ?_, ?_, ?_, ⟨colLK, ?_⟩⟩
  · unfold IsInducedPath; decide
  · decide
  · decide
  · decide
  · decide
theorem appears_MLK : AppearsK4 MLK := (SPGT.S10.appears_of_appearance MLK Rlk isApp_LK).1
def fDD : Fin 4 ⊕ Fin 4 → Fin 8
  | Sum.inl 0 => 0 | Sum.inl 1 => 7 | Sum.inl 2 => 1 | Sum.inl 3 => 5
  | Sum.inr 0 => 6 | Sum.inr 1 => 3 | Sum.inr 2 => 2 | Sum.inr 3 => 4
theorem dd_MDD : ContainsDoubleDiamond MDD := by
  refine ⟨fDD, ?_, ?_⟩
  · decide
  · intro x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp only [DDAdj, fDD] <;> decide
theorem inj_of_tbl {V : Type*} {G : SimpleGraph V} {M : SimpleGraph (Fin 8)} (g : Fin 8 → V)
    (h : ∀ i j, G.Adj (g i) (g j) ↔ M.Adj i j)
    (hnt : ∀ i j : Fin 8, i ≠ j → M.Adj i j ∨ ∃ k, ¬ (M.Adj i k ↔ M.Adj j k)) :
    Function.Injective g := by
  intro i j hij
  by_contra hne
  rcases hnt i j hne with h1 | ⟨k, hk⟩
  · rw [← h, hij] at h1; exact G.loopless.irrefl _ h1
  · apply hk; rw [← h, ← h, hij]
theorem appearsK4_of_LK {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (g : Fin 8 → V)
    (h : ∀ i j, G.Adj (g i) (g j) ↔ MLK.Adj i j) : AppearsK4 G := by
  have hg := inj_of_tbl g h (by decide)
  obtain ⟨n, H, br, R, h1, h2, ⟨e⟩⟩ := appears_MLK
  exact ⟨n, H, br, R, h1, h2, ⟨e.trans ⟨⟨g, hg⟩, fun {a b} => h a b⟩⟩⟩
theorem dd_of_DD {V : Type*} {G : SimpleGraph V} (g : Fin 8 → V)
    (h : ∀ i j, G.Adj (g i) (g j) ↔ MDD.Adj i j) : ContainsDoubleDiamond G := by
  have hg := inj_of_tbl g h (by decide)
  obtain ⟨f, hf, hadj⟩ := dd_MDD
  exact ⟨g ∘ f, hg.comp hf, fun x y => (h _ _).trans (hadj x y)⟩
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem ip_pair {H : SimpleGraph V} {x y : V} (hxy : x ≠ y) (h : H.Adj x y) : IP H (pair2 x y) 1 := by
  refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · interval_cases i <;> interval_cases j <;> simp_all
  · interval_cases i <;> interval_cases j <;> simp [h, h.symm]
theorem rotH {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) {i : ℕ} (hi : i < m) :
    IHole H (fun t => c (rotI m i t)) m := by
  have h4 := h.four
  exact h.comp _ (fun t ht => by unfold rotI; split_ifs <;> omega)
    (fun s t hs ht hst => by unfold rotI at hst; split_ifs at hst <;> omega)
    (fun s t hs ht => by unfold rotI cadj; split_ifs <;> omega)
theorem holeSeg0 {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (hc : IHole H c m) {L : ℕ}
    (hL : L + 2 ≤ m) : IP H c L := by
  refine ⟨fun i j hi hj hij => hc.inj _ _ (by omega) (by omega) hij, fun i j hi hj => ?_⟩
  rw [hc.adj' (by omega) (by omega)]
  unfold cadj
  omega
theorem l136 {G : SimpleGraph V} (hB : IsBerge G) (hLP : ¬ ContainsLongPrism G) {X : Finset V}
    (hX : AC G X) {p : ℕ → V} {k : ℕ} (hp : IP G p k) (hk : Odd k) (hk5 : 5 ≤ k)
    (hpX : ∀ i, i ≤ k → p i ∉ X) (h0 : XC G X (p 0)) (hkX : XC G X (p k))
    (hno : ¬ ∃ i, i < k ∧ XC G X (p i) ∧ XC G X (p (i + 1))) : False := by
  rcases wonderful hB hX k p hp hk hpX h0 hkX with h | ⟨-, a, b, ha, hb, hab, hnab, hA, hBb⟩ | ⟨hk3, -⟩
  · exact hno h
  · have pa : ∀ t, t ≤ k → a ≠ p t := fun t ht h => hpX t ht (h ▸ ha)
    have pb : ∀ t, t ≤ k → b ≠ p t := fun t ht h => hpX t ht (h ▸ hb)
    have hpi : ∀ s t, s ≤ k → t ≤ k → p s = p t → s = t := hp.inj
    have i0 : IP G (pair2 (p 0) b) 1 :=
      ip_pair (fun h => pb 0 (by omega) h.symm) ((hBb 0 (by omega)).mpr (Or.inl rfl)).symm
    have i1 : IP G (pair2 a (p k)) 1 := ip_pair (pa k le_rfl) ((hA k le_rfl).mpr (Or.inr (Or.inr rfl)))
    have i2 : IP G (fun t => p (1 + t)) (k - 2) := by
      have h := hp.sub 1 (k - 1) (by omega) (by omega)
      rw [show k - 1 - 1 = k - 2 by omega] at h; exact h
    have d01 : ∀ s t, s ≤ 1 → t ≤ 1 → pair2 (p 0) b s ≠ pair2 a (p k) t := by
      intro s t hs ht
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
      · exact fun h => pa 0 (by omega) h.symm
      · exact fun h => by have := hpi _ _ (by omega) le_rfl h; omega
      · exact hab.symm
      · exact pb k le_rfl
    have d02 : ∀ s t, s ≤ 1 → t ≤ k - 2 → pair2 (p 0) b s ≠ p (1 + t) := by
      intro s t hs ht
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
      · exact fun h => by have := hpi _ _ (by omega) (by omega) h; omega
      · exact pb _ (by omega)
    have d12 : ∀ s t, s ≤ 1 → t ≤ k - 2 → pair2 a (p k) s ≠ p (1 + t) := by
      intro s t hs ht
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
      · exact pa _ (by omega)
      · exact fun h => by have := hpi _ _ le_rfl (by omega) h; omega
    have e01 : ∀ s t, s ≤ 1 → t ≤ 1 → (G.Adj (pair2 (p 0) b s) (pair2 a (p k) t) ↔
        (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) := by
      intro s t hs ht
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
      · exact iff_of_true ((hA 0 (by omega)).mpr (Or.inl rfl)).symm (by simp)
      · refine iff_of_false ?_ (by simp)
        rw [hp.adj _ _ (by omega) le_rfl]; omega
      · exact iff_of_false (fun h => hnab h.symm) (by simp)
      · exact iff_of_true ((hBb k le_rfl).mpr (Or.inr (Or.inr rfl))) (by simp)
    have e02 : ∀ s t, s ≤ 1 → t ≤ k - 2 → (G.Adj (pair2 (p 0) b s) (p (1 + t)) ↔
        (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = k - 2)) := by
      intro s t hs ht
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
      · rw [hp.adj _ _ (by omega) (by omega)]
        try simp only [true_and, false_and, or_false, false_or]
        omega
      · rw [hBb _ (by omega)]
        try simp only [true_and, false_and, or_false, false_or]
        omega
    have e12 : ∀ s t, s ≤ 1 → t ≤ k - 2 → (G.Adj (pair2 a (p k) s) (p (1 + t)) ↔
        (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = k - 2)) := by
      intro s t hs ht
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
      · rw [hA _ (by omega)]
        try simp only [true_and, false_and, or_false, false_or]
        omega
      · rw [hp.adj _ _ le_rfl (by omega)]
        try simp only [true_and, false_and, or_false, false_or]
        omega
    have := prism3 hLP i0 i1 i2 le_rfl le_rfl (by omega) d01 d02 d12 e01 e02 e12
    omega
  · omega
theorem shortcut {H : SimpleGraph V} {r : ℕ → V} {ℓ : ℕ} (hr : IP H r ℓ) {x y : V}
    (hx : ∀ t, t ≤ ℓ → x ≠ r t) (hy : ∀ t, t ≤ ℓ → y ≠ r t) (hxy : x ≠ y) (hnxy : ¬ H.Adj x y)
    {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ ℓ) (hxi : H.Adj x (r i)) (hxo : ∀ t, i < t → t ≤ j → ¬ H.Adj x (r t))
    (hyj : H.Adj y (r j)) (hyo : ∀ t, i ≤ t → t < j → ¬ H.Adj y (r t)) :
    IP H (cons x (app (fun t => r (i + t)) (j - i) (fun _ => y))) (j - i + 0 + 1 + 1) := by
  have hb : IP H (app (fun t => r (i + t)) (j - i) (fun _ => y)) (j - i + 0 + 1) :=
    IP.append (hr.sub i j hij hj) (IP.single H y) (fun a b ha hb h => hy (i + a) (by omega) h.symm)
      (fun a b ha hb => by
        have hb0 : b = 0 := by omega
        subst hb0
        rw [SimpleGraph.adj_comm]
        constructor
        · intro h
          by_contra hne
          exact hyo (i + a) (by omega) (by omega) h
        · rintro ⟨rfl, -⟩
          rwa [show i + (j - i) = j by omega])
  refine hb.cons' x (fun t ht => ?_) (fun t ht => ?_)
  · by_cases h : t ≤ j - i
    · rw [app_le h]; exact hx _ (by omega)
    · rw [app_gt (by omega)]
      exact hxy
  · by_cases h : t ≤ j - i
    · rw [app_le h]
      constructor
      · intro hh
        by_contra hne
        exact hxo (i + t) (by omega) (by omega) hh
      · rintro rfl; simpa using hxi
    · rw [app_gt (by omega)]
      exact iff_of_false hnxy (by omega)
end SPGT.S17
open StrongPerfectGraph.Main SPGT SPGT.RR
namespace TOOLSAux
section L
variable {V : Type*}
structure RimHole (G : SimpleGraph V) (c : ℕ → V) (n : ℕ) : Prop where
  four : 4 ≤ n
  per : ∀ t, c (t + n) = c t
  inj : ∀ a b, c a = c b → a % n = b % n
  adj : ∀ a b, G.Adj (c a) (c b) ↔ ((a + 1) % n = b % n ∨ (b + 1) % n = a % n)
theorem RimHole.mod {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (t : ℕ) :
    c (t % n) = c t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h.per, ih]
theorem RimHole.shift {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ) :
    RimHole G (fun t => c (s + t)) n := by
  refine ⟨h.four, fun t => by simp only [← Nat.add_assoc, h.per], fun a b hab => ?_, fun a b => ?_⟩
  · have := h.inj _ _ hab
    exact Nat.ModEq.add_left_cancel' s this
  · rw [h.adj]
    have e1 : ((s + a + 1) % n = (s + b) % n) ↔ ((a + 1) % n = b % n) := by
      rw [Nat.add_assoc]
      exact ⟨fun h => Nat.ModEq.add_left_cancel' s h, fun h => Nat.ModEq.add_left s h⟩
    have e2 : ((s + b + 1) % n = (s + a) % n) ↔ ((b + 1) % n = a % n) := by
      rw [Nat.add_assoc]
      exact ⟨fun h => Nat.ModEq.add_left_cancel' s h, fun h => Nat.ModEq.add_left s h⟩
    rw [e1, e2]
theorem mod_succ_eq_iff {n x y : ℕ} (hx : x < n) (hy : y < n) :
    (x + 1) % n = y % n ↔ (x + 1 = y ∨ (x + 1 = n ∧ y = 0)) := by
  rw [Nat.mod_eq_of_lt hy]
  by_cases h : x + 1 = n
  · rw [h, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem RimHole.adj_lt {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {x y : ℕ}
    (hx : x < n) (hy : y < n) :
    G.Adj (c x) (c y) ↔ (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = n ∧ y = 0) ∨ (y + 1 = n ∧ x = 0)) := by
  rw [h.adj, mod_succ_eq_iff hx hy, mod_succ_eq_iff hy hx]; omega
theorem RimHole.inj_lt {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {x y : ℕ}
    (hx : x < n) (hy : y < n) (he : c x = c y) : x = y := by
  have := h.inj _ _ he
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
theorem RimHole.ihole {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) :
    IHole G c n := by
  refine ⟨h.four, fun i j hi hj he => h.inj_lt hi hj he, fun i j hi hj => ?_⟩
  rw [h.adj_lt hi hj]; omega
theorem RimHole.ip {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) {k : ℕ}
    (hk : k + 2 ≤ n) : IP G c k := by
  refine ⟨fun i j hi hj he => h.inj_lt (by omega) (by omega) he, fun i j hi hj => ?_⟩
  rw [h.adj_lt (by omega) (by omega)]; omega
theorem RimHole.adj_win {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ)
    {x y : ℕ} (hx : x < n) (hy : y < n) :
    G.Adj (c (s + x)) (c (s + y)) ↔
      (x + 1 = y ∨ y + 1 = x ∨ (x + 1 = n ∧ y = 0) ∨ (y + 1 = n ∧ x = 0)) :=
  (h.shift s).adj_lt hx hy
theorem RimHole.inj_win {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ)
    {x y : ℕ} (hx : x < n) (hy : y < n) (he : c (s + x) = c (s + y)) : x = y :=
  (h.shift s).inj_lt hx hy he
theorem modeq_iff_zmod {n a b : ℕ} : a % n = b % n ↔ ((a : ZMod n) = (b : ZMod n)) :=
  (ZMod.natCast_eq_natCast_iff' a b n).symm
theorem refl_cast {n : ℕ} (hn : 0 < n) (s a : ℕ) :
    (((s + (n - a % n) : ℕ)) : ZMod n) = (s : ZMod n) - (a : ZMod n) := by
  have hle : a % n ≤ n := (Nat.mod_lt a hn).le
  push_cast [Nat.cast_add, Nat.cast_sub hle]
  rw [ZMod.natCast_self, ZMod.natCast_mod]; ring
theorem RimHole.refl {G : SimpleGraph V} {c : ℕ → V} {n : ℕ} (h : RimHole G c n) (s : ℕ) :
    RimHole G (fun t => c (s + (n - t % n))) n := by
  have hn : 0 < n := by have := h.four; omega
  refine ⟨h.four, fun t => by simp, fun a b hab => ?_, fun a b => ?_⟩
  · have := h.inj _ _ hab
    rw [modeq_iff_zmod, refl_cast hn, refl_cast hn] at this
    rw [modeq_iff_zmod]
    exact (sub_right_inj.mp this)
  · rw [h.adj]
    rw [modeq_iff_zmod, modeq_iff_zmod, modeq_iff_zmod, modeq_iff_zmod, Nat.cast_succ,
      Nat.cast_succ, Nat.cast_succ, Nat.cast_succ, refl_cast hn, refl_cast hn]
    constructor <;> rintro (h1 | h1)
    · right; linear_combination h1
    · left; linear_combination h1
    · right; linear_combination h1
    · left; linear_combination h1
def rim (cl : List V) (d : V) (t : ℕ) : V := cl.getD (t % cl.length) d
theorem cyc_eq_rim {cl : List V} (hne : cl ≠ []) (d : V) (i t : ℕ) :
    cyc cl i t = some (rim cl d (i + t)) := by
  have hpos : 0 < cl.length := List.length_pos_iff.mpr hne
  unfold cyc rim
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getElem?_eq_getElem (Nat.mod_lt _ hpos)]
theorem rim_lt {cl : List V} (d : V) {t : ℕ} (ht : t < cl.length) :
    rim cl d t = cl[t]'ht := by
  unfold rim; rw [Nat.mod_eq_of_lt ht, List.getD_eq_getElem]
theorem rimHole_of_isHole {G : SimpleGraph V} {cl : List V} (h : IsHole G cl) (d : V) :
    RimHole G (rim cl d) cl.length := by
  obtain ⟨h4, hnd, hadj⟩ := h
  have hpos : 0 < cl.length := by omega
  refine ⟨h4, fun t => by simp [rim], fun a b hab => ?_, fun a b => ?_⟩
  · unfold rim at hab
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
      at hab
    exact (List.Nodup.getElem_inj_iff hnd).mp hab
  · have := hadj ⟨a % cl.length, Nat.mod_lt _ hpos⟩ ⟨b % cl.length, Nat.mod_lt _ hpos⟩
    simp only [List.get_eq_getElem] at this
    unfold rim
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos), List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos),
      this, Nat.mod_add_mod, Nat.mod_add_mod]
theorem mem_iff_rim {cl : List V} (d : V) {v : V} :
    v ∈ cl ↔ ∃ t, t < cl.length ∧ rim cl d t = v := by
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ⟨i, hi, rim_lt d hi⟩
  · rintro ⟨t, ht, rfl⟩
    rw [rim_lt d ht]; exact List.getElem_mem ht
theorem rim_mem {cl : List V} (hne : cl ≠ []) (d : V) (t : ℕ) : rim cl d t ∈ cl := by
  have hpos : 0 < cl.length := List.length_pos_iff.mpr hne
  unfold rim; rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]; exact List.getElem_mem _
theorem idxOf_rim [DecidableEq V] {cl : List V} (hnd : cl.Nodup) (d : V) {t : ℕ} (ht : t < cl.length) :
    cl.idxOf (rim cl d t) = t := by
  rw [rim_lt d ht]; exact List.Nodup.idxOf_getElem hnd t ht
theorem cyc_range_map (c : ℕ → V) (m i t : ℕ) (hm : 0 < m) :
    cyc ((List.range m).map c) i t = some (c ((i + t) % m)) := by
  unfold cyc
  simp only [List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hm)]
  rfl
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
noncomputable def yf [Fintype V] (Y : Set V) : Finset V := by classical exact Y.toFinset
@[simp] theorem mem_yf [Fintype V] {Y : Set V} {v : V} : v ∈ yf Y ↔ v ∈ Y := by
  classical
  unfold yf; simp
theorem ac_of_conn {G : SimpleGraph V} [Fintype V] {Y : Set V}
    (hne : Y.Nonempty) (hY : IsConnectedSet Gᶜ Y) : AC G (yf Y) := by
  refine ⟨by obtain ⟨y, hy⟩ := hne; exact ⟨y, by simpa using hy⟩, fun a ha b hb => ?_⟩
  rw [mem_yf] at ha hb
  have hr := hY a ha b hb
  let f : Gᶜ.induce Y →g Hgraph Gᶜ (yf Y) :=
    { toFun := fun x => x.1
      map_rel' := by
        intro x y hxy
        exact ⟨hxy, by simpa using x.2, by simpa using y.2⟩ }
  exact hr.map f
theorem xc_iff {G : SimpleGraph V} [Fintype V] {Y : Set V} {v : V} :
    XC G (yf Y) v ↔ v ∉ Y ∧ IsCompleteTo G v Y := by
  unfold XC IsCompleteTo; simp
theorem xc_of {G : SimpleGraph V} [Fintype V] {Y : Set V} {v : V}
    (h1 : v ∉ Y) (h2 : IsCompleteTo G v Y) : XC G (yf Y) v := xc_iff.mpr ⟨h1, h2⟩
theorem ecnt_shift (G : SimpleGraph V) (X : Finset V) (c : ℕ → V) (s a b : ℕ) :
    ecnt G X (fun t => c (s + t)) a b = ecnt G X c (s + a) (s + b) := by
  unfold ecnt
  rw [show s + a = a + s by ring, show s + b = b + s by ring, ← Finset.sum_Ico_add']
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_comm t s, Nat.add_assoc]
theorem ecnt_per {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
    (hper : ∀ t, c (t + n) = c t) (a b : ℕ) : ecnt G X c (a + n) (b + n) = ecnt G X c a b := by
  unfold ecnt
  rw [← Finset.sum_Ico_add']
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_right_comm, hper, hper]
theorem ecnt_full {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
    (hper : ∀ t, c (t + n) = c t) (s : ℕ) : ecnt G X c s (s + n) = ecnt G X c 0 n := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : ecnt G X c s (s + n + 1) = ecnt G X c s (s + 1) + ecnt G X c (s + 1) (s + n + 1) :=
      ecnt_split G X c (by omega) (by omega)
    have h2 : ecnt G X c s (s + n + 1) = ecnt G X c s (s + n) + ecnt G X c (s + n) (s + n + 1) :=
      ecnt_split G X c (by omega) (by omega)
    have h3 : ecnt G X c (s + n) (s + n + 1) = ecnt G X c s (s + 1) := by
      have := ecnt_per (G := G) (X := X) hper s (s + 1)
      rw [show s + 1 + n = s + n + 1 by omega] at this; exact this
    rw [show s + 1 + n = s + n + 1 by omega]
    omega
theorem ecnt_le_len (G : SimpleGraph V) (X : Finset V) (c : ℕ → V) (a b : ℕ) :
    ecnt G X c a b ≤ b - a := by
  unfold ecnt
  calc _ ≤ ∑ t ∈ Finset.Ico a b, 1 := Finset.sum_le_sum (fun t _ => by split_ifs <;> omega)
    _ = b - a := by simp
section parity
variable {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n : ℕ}
theorem h23 (hG : IsBerge G) (hX : AC G X) (hc : RimHole G c n) (hcX : ∀ t, c t ∉ X) :
    ∀ d a, d + 2 ≤ n → XC G X (c a) → XC G X (c (a + d)) →
      (∃ e, d < e ∧ e < n ∧ XC G X (c (a + e))) → ecnt G X c a (a + d) % 2 = d % 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a hd ha hb ⟨e, he1, he2, he3⟩
    by_cases hm : ∃ m, 0 < m ∧ m < d ∧ XC G X (c (a + m))
    · obtain ⟨m, hm0, hmd, hmX⟩ := hm
      have e1 := ih m hmd a (by omega) ha hmX ⟨e, by omega, he2, he3⟩
      have e2 := ih (d - m) (by omega) (a + m) (by omega) hmX
        (by rw [show a + m + (d - m) = a + d by omega]; exact hb)
        ⟨e - m, by omega, by omega, by rw [show a + m + (e - m) = a + e by omega]; exact he3⟩
      rw [ecnt_split G X c (show a ≤ a + m by omega) (show a + m ≤ a + d by omega)]
      rw [show a + m + (d - m) = a + d by omega] at e2
      omega
    · push Not at hm
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · interval_cases d
        · simp [ecnt]
        · rw [ecnt_one G X c ⟨ha, hb⟩]
      · have hz : ecnt G X c a (a + d) = 0 := by
          apply ecnt_zero
          intro t ht1 ht2 hh
          by_cases hta : t = a
          · subst hta; exact hm 1 (by omega) (by omega) hh.2
          · exact hm (t - a) (by omega) (by omega) (by rw [show a + (t - a) = t by omega]; exact hh.1)
        rw [hz]
        by_contra hodd
        have hodd' : Odd d := by rw [Nat.odd_iff]; omega
        have hp : IP G (fun t => c (a + t)) d := (hc.shift a).ip hd
        have hout := wonderful hG hX d (fun t => c (a + t)) hp hodd' (fun t _ => hcX _) ha hb
        have hno : ¬ ∃ i, i < d ∧ XC G X (c (a + i)) ∧ XC G X (c (a + (i + 1))) := by
          rintro ⟨i, hi, h1, h2⟩
          by_cases hi0 : i = 0
          · subst hi0; exact hm 1 (by omega) (by omega) h2
          · exact hm i (by omega) hi h1
        obtain ⟨u, hu1, hu2, hu3⟩ := cor21 hG hp hodd' (fun t _ => hcX _) hno hout he3
        rw [hc.adj_win a he2 (by omega)] at hu3
        omega
theorem total_even (hG : IsBerge G) (hX : AC G X) (hc : RimHole G c n) (hcX : ∀ t, c t ∉ X)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (hij1 : (i + 1) % n ≠ j)
    (hji1 : i ≠ (j + 1) % n) (hci : XC G X (c i)) (hci1 : XC G X (c (i + 1)))
    (hcj : XC G X (c j)) (hcj1 : XC G X (c (j + 1))) (s : ℕ) :
    ecnt G X c s (s + n) % 2 = 0 := by
  rw [ecnt_full hc.per s, ← ecnt_full (X := X) (G := G) hc.per i]
  have hn4 := hc.four
  set j' := (j + n - i) % n with hj'
  have hj'n : j' < n := Nat.mod_lt _ (by omega)
  have hmod : (i + j') % n = j % n := by
    rw [hj', Nat.add_mod_mod, show i + (j + n - i) = j + n by omega, Nat.add_mod_right]
  have hcj' : c (i + j') = c j := by rw [← hc.mod (i + j'), hmod, hc.mod]
  have hcj1' : c (i + (j' + 1)) = c (j + 1) := by
    rw [← hc.mod (i + (j' + 1)), ← Nat.add_assoc, Nat.add_mod, hmod, ← Nat.add_mod, hc.mod]
  have h2 : 2 ≤ j' := by
    by_contra hlt
    interval_cases j'
    · apply hij
      have := hmod
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this; exact this
    · apply hij1
      have := hmod
      rw [Nat.mod_eq_of_lt hj] at this; exact this
  have h3 : j' + 2 ≤ n := by
    by_contra hlt
    have hj'e : j' = n - 1 := by omega
    apply hji1
    have := hc.inj _ _ hcj1'
    rw [hj'e, show i + (n - 1 + 1) = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at this
    exact this
  have hXj : XC G X (c (i + j')) := hcj' ▸ hcj
  have hXj1 : XC G X (c (i + (j' + 1))) := hcj1' ▸ hcj1
  have e1 := h23 hG hX hc hcX j' i h3 hci hXj ⟨j' + 1, by omega, by omega, hXj1⟩
  have e2 := h23 hG hX hc hcX (n - j') (i + j') (by omega) hXj
    (by rw [show i + j' + (n - j') = i + n by omega, hc.per]; exact hci)
    ⟨n - j' + 1, by omega, by omega,
      by rw [show i + j' + (n - j' + 1) = (i + 1) + n by omega, hc.per]; exact hci1⟩
  rw [ecnt_split G X c (show i ≤ i + j' by omega) (show i + j' ≤ i + n by omega)]
  rw [show i + j' + (n - j') = i + n by omega] at e2
  have hev : Even n := hc.ihole.even hG.1
  rw [Nat.even_iff] at hev
  omega
end parity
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
end L
section G2
variable {V : Type*}
theorem getD_head {P : List V} {u d : V} (h : P.head? = some u) : P.getD 0 d = u := by
  rw [List.head?_eq_getElem?] at h; exact getD_of_getElem? h
theorem getD_last {P : List V} {w d : V} (h : P.getLast? = some w) :
    P.getD (P.length - 1) d = w := by
  rw [List.getLast?_eq_getElem?] at h; exact getD_of_getElem? h
theorem getD_mem {P : List V} {s : ℕ} (d : V) (hs : s < P.length) : P.getD s d ∈ P := by
  rw [getD_eq_getElem' d hs]; exact List.getElem_mem hs
theorem head_iff {P : List V} (hnd : P.Nodup) {s : ℕ} (d : V) (hs : s < P.length) :
    P.head? = some (P.getD s d) ↔ s = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), getD_eq_getElem' d hs,
    Option.some_inj, hnd.getElem_inj_iff]; omega
theorem last_iff {P : List V} (hnd : P.Nodup) {s : ℕ} (d : V) (hs : s < P.length) :
    P.getLast? = some (P.getD s d) ↔ s + 1 = P.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), getD_eq_getElem' d hs,
    Option.some_inj, hnd.getElem_inj_iff]; omega
theorem prism_parity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (P : Fin 3 → List V) (hP : IsPrism G P) (i j : Fin 3) :
    Even ((P i).length - 1) ↔ Even ((P j).length - 1) := by
  by_cases hij : i = j
  · subst hij; rfl
  obtain ⟨hpath, hdisj, hadj⟩ := hP
  obtain ⟨hPi, hli⟩ := hpath i
  obtain ⟨hPj, hlj⟩ := hpath j
  have d : V := (P i).head hPi.1
  have h1 := IP_of_isInducedPath hPi d
  have h2 := (IP_of_isInducedPath hPj d).rev
  have hd : ∀ s t, s ≤ (P i).length - 1 → t ≤ (P j).length - 1 →
      (P i).getD s d ≠ (P j).getD ((P j).length - 1 - t) d := by
    intro s t hs ht he
    exact hdisj i j hij _ (getD_mem (s := s) d (by omega))
      (he ▸ getD_mem (s := (P j).length - 1 - t) d (by omega))
  have hc : ∀ s t, s ≤ (P i).length - 1 → t ≤ (P j).length - 1 →
      (G.Adj ((P i).getD s d) ((P j).getD ((P j).length - 1 - t) d) ↔
        ((s = (P i).length - 1 ∧ t = 0) ∨ (s = 0 ∧ t = (P j).length - 1))) := by
    intro s t hs ht
    rw [hadj i j hij _ (getD_mem (s := s) d (by omega)) _
      (getD_mem (s := (P j).length - 1 - t) d (by omega)),
      head_iff hPi.2.1 d (by omega), head_iff hPj.2.1 d (by omega),
      last_iff hPi.2.1 d (by omega), last_iff hPj.2.1 d (by omega)]
    omega
  have hh := hole_of_append h1 h2 hd hc (by omega)
  have := hh.even hG.1
  rw [Nat.even_iff] at this
  rw [Nat.even_iff, Nat.even_iff]
  omega
theorem apex_path {V : Type*} {H : SimpleGraph V} (hB : NoOdd H) (p : List V) (u w z : V)
    (hp : IsInducedPath H p) (hodd : Odd (p.length - 1)) (hu : p.head? = some u)
    (hw : p.getLast? = some w) (hnuw : ¬ H.Adj u w) (hzu : H.Adj z u) (hzw : H.Adj z w)
    (hzp : z ∉ p) (hint : ∀ x ∈ p, x ≠ u → x ≠ w → ¬ H.Adj z x) : False := by
  have hne := hp.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have d := u
  have hq := IP_of_isInducedPath hp d
  have e0 := getD_head (d := d) hu
  have el := getD_last (d := d) hw
  have hℓ : 2 ≤ p.length - 1 := by
    obtain ⟨r, hr⟩ := hodd
    by_contra hlt
    have : p.length - 1 = 1 := by omega
    apply hnuw
    rw [← e0, ← el, hq.adj 0 _ (by omega) (by omega)]; omega
  have := apex_even hB hq hℓ z (fun t ht he => hzp (he ▸ getD_mem d (by omega)))
    (by rw [e0]; exact hzu) (by rw [el]; exact hzw) (fun t h1 h2 => by
      apply hint _ (getD_mem d (by omega))
      · rw [← e0]; intro he; have := hq.inj _ _ (by omega) (by omega) he; omega
      · rw [← el]; intro he; have := hq.inj _ _ (by omega) (by omega) he; omega)
  rw [Nat.even_iff] at this; rw [Nat.odd_iff] at hodd; omega
theorem lemma_2_6 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B : Set V) (hAB : Disjoint A B) (v : V)
    (hvA : v ∉ A) (hvB : v ∉ B) (hcB : IsCompleteTo G v B) (haA : IsAnticompleteTo G v A) :
    IsBalanced G A B := by
  refine ⟨fun p a b hp hodd ha hb haB hbB hab hint => ?_,
    fun p a b hp hodd ha hb haA' hbA hab hint => ?_⟩
  · refine apex_path hG.1 p a b v hp hodd ha hb hab (hcB a haB) (hcB b hbB) ?_ ?_
    · intro hv
      by_cases h1 : v = a
      · exact hvB (h1 ▸ haB)
      by_cases h2 : v = b
      · exact hvB (h2 ▸ hbB)
      exact hvA (hint v hv h1 h2)
    · intro x hx h1 h2; exact haA x (hint x hx h1 h2)
  · have hBc : NoOdd Gᶜ := hG.2
    refine apex_path hBc p a b v hp hodd ha hb ?_ ?_ ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]; tauto
    · rw [SimpleGraph.compl_adj]; exact ⟨fun e => hvA (e ▸ haA'), haA a haA'⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨fun e => hvA (e ▸ hbA), haA b hbA⟩
    · intro hv
      by_cases h1 : v = a
      · exact hvA (h1 ▸ haA')
      by_cases h2 : v = b
      · exact hvA (h2 ▸ hbA)
      exact hvB (hint v hv h1 h2)
    · intro x hx h1 h2 hh
      rw [SimpleGraph.compl_adj] at hh; exact hh.2 (hcB x (hint x hx h1 h2))
end G2
section G7x
variable {V : Type*}
theorem idx_interior {G : SimpleGraph V} {P : List V} {u v : V} (hP : IsInducedPath G P) (hu : P.head? = some u)
    (hv : P.getLast? = some v) {S : Set V} (hint : ∀ w ∈ P, w ≠ u → w ≠ v → w ∈ S) (t : ℕ)
    (ht0 : 0 < t) (htk : t < P.length - 1) : P.getD t u ∈ S := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  have hp := IP_of_isInducedPath hP u
  have e0 := getD_head (d := u) hu
  have el := getD_last (d := u) hv
  refine hint _ (getD_mem (s := t) u (by omega)) ?_ ?_
  · intro he; have := hp.inj t 0 (by omega) (by omega) (he.trans e0.symm); omega
  · intro he; have := hp.inj t (P.length - 1) (by omega) (by omega) (he.trans el.symm); omega
end G7x
variable {V : Type*}
section comp
variable {G : SimpleGraph V}
theorem c_reach_inv {S P : Set V} (hP : ∀ b ∈ P, ∀ c ∈ S, G.Adj b c → c ∈ P) {p z : V}
    (hp : p ∈ S) (hz : z ∈ S) (hpP : p ∈ P)
    (h : (G.induce S).Reachable ⟨p, hp⟩ ⟨z, hz⟩) : z ∈ P := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨p, hp⟩ w → w.1 ∈ P := by
    intro w hw
    induction hw with
    | refl => exact hpP
    | tail _ hbc ih => exact hP _ ih _ (Subtype.prop _) hbc
  exact key _ h
theorem c_reach_mono {S T : Set V} (hST : S ⊆ T) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (h : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨u, hu⟩ w →
      Relation.ReflTransGen (G.induce T).Adj ⟨u, hST hu⟩ ⟨w.1, hST w.2⟩ := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail hbc
  exact key _ h
theorem c_reach_of_adj {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)
def RSet (G : SimpleGraph V) (X : Set V) (x : V) : Set V :=
  {z | ∃ (hx : x ∈ X) (hz : z ∈ X), (G.induce X).Reachable ⟨x, hx⟩ ⟨z, hz⟩}
theorem rset_sub {X : Set V} {x : V} : RSet G X x ⊆ X := fun _ ⟨_, hz, _⟩ => hz
theorem self_mem_rset {X : Set V} {x : V} (hx : x ∈ X) : x ∈ RSet G X x :=
  ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
theorem rset_reach {X : Set V} {x : V} (hx : x ∈ X) {z : V} (hz : z ∈ RSet G X x) :
    (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨z, hz⟩ := by
  obtain ⟨-, hzX, hr⟩ := hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ w : X, Relation.ReflTransGen (G.induce X).Adj ⟨x, hx⟩ w →
      ∃ hw : w.1 ∈ RSet G X x,
        (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨w.1, hw⟩ := by
    intro w hw
    induction hw with
    | refl => exact ⟨self_mem_rset hx, SimpleGraph.Reachable.refl _⟩
    | @tail b c hab hbc ih =>
      obtain ⟨hb, hrb⟩ := ih
      have hc : c.1 ∈ RSet G X x :=
        ⟨hx, c.2, (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hab.tail hbc)⟩
      exact ⟨hc, hrb.trans (c_reach_of_adj hb hc hbc)⟩
  obtain ⟨_, h⟩ := key ⟨z, hzX⟩ hr
  exact h
theorem rset_conn {X : Set V} {x : V} (hx : x ∈ X) : IsConnectedSet G (RSet G X x) := by
  intro u hu v hv
  exact (rset_reach hx hu).symm.trans (rset_reach hx hv)
theorem conn_reach {S T : Set V} (hS : IsConnectedSet G S) (hST : S ⊆ T) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ :=
  c_reach_mono hST hu hv (hS u hu v hv)
theorem rset_comp {X : Set V} {x : V} (hx : x ∈ X) : IsComponentOf G X (RSet G X x) := by
  refine ⟨⟨x, self_mem_rset hx⟩, rset_sub, rset_conn hx, ?_⟩
  intro D hRD hDX hD z hz
  exact ⟨hx, hDX hz, conn_reach hD hDX (hRD (self_mem_rset hx)) hz⟩
theorem comp_eq_rset {X C0 : Set V} (hC : IsComponentOf G X C0) {x : V} (hx : x ∈ C0) :
    C0 = RSet G X x := by
  have hxX := hC.2.1 hx
  have h1 : C0 ⊆ RSet G X x := fun z hz => ⟨hxX, hC.2.1 hz, conn_reach hC.2.2.1 hC.2.1 hx hz⟩
  exact Set.Subset.antisymm h1 (hC.2.2.2 _ h1 rset_sub (rset_conn hxX))
theorem comp_adj {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : G.Adj z y) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, c_reach_of_adj _ _ h⟩
theorem comp_reach {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : (G.induce X).Reachable ⟨z, hC.2.1 hz⟩ ⟨y, hy⟩) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, h⟩
theorem not_conn_split {S P Q : Set V} (hS : S = P ∪ Q) (hPQ : Disjoint P Q)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) :
    ¬ IsConnectedSet G S := by
  intro hc
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  have hpS : p ∈ S := hS ▸ Or.inl hp
  have hqS : q ∈ S := hS ▸ Or.inr hq
  have := c_reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) hpS hqS hp (hc p hpS q hqS)
  exact Set.disjoint_left.1 hPQ this hq
theorem comp_sub_part {S P Q C0 : Set V} (hS : S = P ∪ Q)
    (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) (hC : IsComponentOf G S C0) {p : V}
    (hp : p ∈ C0) (hpP : p ∈ P) : C0 ⊆ P := by
  intro z hz
  exact c_reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) (hC.2.1 hp) (hC.2.1 hz) hpP
    (conn_reach hC.2.2.1 hC.2.1 hp hz)
end comp
section conn
variable {G : SimpleGraph V}
theorem rset_eq {X : Set V} {x y : V} (hy : y ∈ RSet G X x) : RSet G X y = RSet G X x := by
  obtain ⟨hx, hyX, hr⟩ := hy
  ext z; constructor
  · rintro ⟨_, hz, hr'⟩; exact ⟨hx, hz, hr.trans hr'⟩
  · rintro ⟨_, hz, hr'⟩; exact ⟨hyX, hz, hr.symm.trans hr'⟩
theorem rset_adj {X : Set V} {x y z : V} (hy : y ∈ RSet G X x) (hz : z ∈ X) (h : G.Adj y z) :
    z ∈ RSet G X x := by
  obtain ⟨hx, hyX, hr⟩ := hy
  exact ⟨hx, hz, hr.trans (c_reach_of_adj hyX hz h)⟩
theorem conn_hub {X : Set V} {z : V} (hz : z ∈ X)
    (h : ∀ x ∈ X, ∃ T ⊆ X, x ∈ T ∧ z ∈ T ∧ IsConnectedSet G T) : IsConnectedSet G X := by
  have key : ∀ x (hx : x ∈ X), (G.induce X).Reachable ⟨z, hz⟩ ⟨x, hx⟩ := by
    intro x hx
    obtain ⟨T, hTX, hxT, hzT, hT⟩ := h x hx
    exact c_reach_mono hTX hzT hxT (hT z hzT x hxT)
  intro u hu v hv
  exact (key u hu).symm.trans (key v hv)
theorem conn_union {S T : Set V} (hS : IsConnectedSet G S) (hT : IsConnectedSet G T) {x : V}
    (hxS : x ∈ S) (hxT : x ∈ T) : IsConnectedSet G (S ∪ T) := by
  apply conn_hub (z := x) (Or.inl hxS)
  intro y hy
  rcases hy with hy | hy
  · exact ⟨S, Set.subset_union_left, hy, hxS, hS⟩
  · exact ⟨T, Set.subset_union_right, hy, hxT, hT⟩
theorem conn_insert {Y : Set V} (hY : IsConnectedSet G Y) {y0 v : V}
    (hy0 : y0 ∈ Y) (hadj : G.Adj v y0) : IsConnectedSet G (insert v Y) := by
  have hsub : Y ⊆ insert v Y := Set.subset_insert v Y
  let f : G.induce Y →g G.induce (insert v Y) :=
    { toFun := fun x => ⟨x.1, hsub x.2⟩
      map_rel' := fun h => h }
  have hv : ∀ a (ha : a ∈ Y), (G.induce (insert v Y)).Reachable ⟨v, Set.mem_insert v Y⟩
      ⟨a, hsub ha⟩ := by
    intro a ha
    have h1 : (G.induce (insert v Y)).Adj ⟨v, Set.mem_insert v Y⟩ ⟨y0, hsub hy0⟩ := hadj
    exact h1.reachable.trans ((hY y0 hy0 a ha).map f)
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | ha'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · rfl
    · exact hv b hb'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hv a ha').symm
    · exact (hY a ha' b hb').map f
theorem conn_union_adj {S T : Set V} (hS : IsConnectedSet G S) (hT : IsConnectedSet G T)
    {x y : V} (hx : x ∈ S) (hy : y ∈ T) (hxy : G.Adj x y) : IsConnectedSet G (S ∪ T) := by
  have h1 : IsConnectedSet G (insert y S) := conn_insert hS hx hxy.symm
  have he : S ∪ T = insert y S ∪ T := by
    ext w; simp only [Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inr hy
      · exact Or.inl h
      · exact Or.inr h
  rw [he]; exact conn_union h1 hT (Set.mem_insert _ _) hy
theorem conn_single (x : V) : IsConnectedSet G {x} := by
  intro u hu v hv
  simp only [Set.mem_singleton_iff] at hu hv
  subst hu; subst hv; rfl
theorem conn_of_chain : ∀ (l : List V),
    (∀ i (h : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'h)) →
    IsConnectedSet G {v | v ∈ l}
  | [], _ => by intro u hu; simp at hu
  | [x], _ => by
    intro u hu v hv
    simp only [List.mem_singleton, Set.mem_ofPred_eq] at hu hv
    subst hu; subst hv; rfl
  | x :: y :: l, h => by
    have ih := conn_of_chain (y :: l) (fun i hi => by
      have := h (i + 1) (by simp at hi ⊢; omega)
      simpa using this)
    have hxy : G.Adj x y := by simpa using h 0 (by simp)
    have := conn_insert ih (y0 := y) (by simp) hxy
    convert this using 1
    ext v; simp
theorem chain_of_ip {l : List V} (hl : IsInducedPath G l) :
    ∀ i (h : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'h) := by
  intro i h
  have := (hl.2.2 ⟨i, by omega⟩ ⟨i + 1, h⟩).2 (Or.inl rfl)
  simpa using this
theorem comp_eq_of_conn {X C : Set V} (hX : IsConnectedSet G X) (hC : IsComponentOf G X C) :
    C = X :=
  Set.Subset.antisymm hC.2.1 (hC.2.2.2 X hC.2.1 le_rfl hX)
theorem comp_meets {X P Q : Set V}
    (h : ∀ c ∈ X, ∃ T ⊆ X, c ∈ T ∧ IsConnectedSet G T ∧ (T ∩ P).Nonempty ∧ (T ∩ Q).Nonempty)
    (C : Set V) (hC : IsComponentOf G X C) : (C ∩ P).Nonempty ∧ (C ∩ Q).Nonempty := by
  obtain ⟨c, hc⟩ := hC.1
  obtain ⟨T, hTX, hcT, hT, ⟨p, hpT, hp⟩, ⟨q, hqT, hq⟩⟩ := h c (hC.2.1 hc)
  have hu : IsConnectedSet G (C ∪ T) := conn_union hC.2.2.1 hT hc hcT
  have hsub := hC.2.2.2 (C ∪ T) Set.subset_union_left (Set.union_subset hC.2.1 hTX) hu
  exact ⟨⟨p, hsub (Or.inr hpT), hp⟩, ⟨q, hsub (Or.inr hqT), hq⟩⟩
end conn
section G10
variable {V : Type*}
theorem not_conn_sub {H : SimpleGraph V} {S P : Set V} (hPS : P ⊆ S) (hP : P.Nonempty)
    (hQ : ∃ q ∈ S, q ∉ P) (hno : ∀ p ∈ P, ∀ q ∈ S, q ∉ P → ¬ H.Adj p q) :
    ¬ IsConnectedSet H S := by
  intro hc
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hqS, hqP⟩ := hQ
  exact hqP (c_reach_inv (P := P) (fun b hb c hc' hbc => by
      by_contra h; exact hno b hb c hc' h hbc) (hPS hp) hqS hp (hc p (hPS hp) q hqS))
theorem comp_disj {H : SimpleGraph V} {X C D : Set V} (hC : IsComponentOf H X C)
    (hD : IsComponentOf H X D) (hne : C ≠ D) {x : V} (hxC : x ∈ C) (hxD : x ∈ D) : False :=
  hne ((comp_eq_rset hC hxC).trans (comp_eq_rset hD hxD).symm)
theorem comp_nadj {H : SimpleGraph V} {X C D : Set V} (hC : IsComponentOf H X C)
    (hD : IsComponentOf H X D) (hne : C ≠ D) {x y : V} (hx : x ∈ C) (hy : y ∈ D) :
    ¬ H.Adj x y :=
  fun h => comp_disj hC hD hne (comp_adj hC hx (hD.2.1 hy) h) hy
theorem anti_complete {G : SimpleGraph V} {X C D : Set V} (hC : IsComponentOf Gᶜ X C)
    (hD : IsComponentOf Gᶜ X D) (hne : C ≠ D) {x y : V} (hx : x ∈ C) (hy : y ∈ D) :
    G.Adj x y := by
  by_contra h
  have hxy : x ≠ y := fun e => comp_disj hC hD hne hx (e ▸ hy)
  exact comp_nadj hC hD hne hx hy (by rw [SimpleGraph.compl_adj]; exact ⟨hxy, h⟩)
theorem exists_other_comp {H : SimpleGraph V} {X C : Set V} (hX : ¬ IsConnectedSet H X)
    (hC : IsComponentOf H X C) : ∃ D, IsComponentOf H X D ∧ D ≠ C := by
  by_contra h
  apply hX
  have h' : ∀ D, IsComponentOf H X D → D = C := fun D hD => by
    by_contra hne; exact h ⟨D, hD, hne⟩
  have hsub : X ⊆ C := fun x hx => by
    rw [← h' _ (rset_comp hx)]; exact self_mem_rset hx
  have heq : C = X := Set.Subset.antisymm hC.2.1 hsub
  rw [← heq]; exact hC.2.2.1
theorem comp_two {H : SimpleGraph V} {X C : Set V} (hC : IsComponentOf H X C)
    (hns : ∀ a, ¬ IsComponentOf H X {a}) (x : V) : ∃ y ∈ C, y ≠ x := by
  by_contra h
  have hsub : C ⊆ {x} := fun y hy => by
    by_contra hne; exact h ⟨y, hy, hne⟩
  obtain ⟨c, hc⟩ := hC.1
  have hcx : c = x := hsub hc
  subst hcx
  have : C = {c} := Set.Subset.antisymm hsub (by simpa using hc)
  exact hns c (this ▸ hC)
theorem ip_interior_rset {H : SimpleGraph V} {S : Set V} {q : ℕ → V} {ℓ : ℕ} (hq : IP H q ℓ)
    (hint : ∀ t, 0 < t → t < ℓ → q t ∈ S) :
    ∀ t, 0 < t → t < ℓ → q t ∈ RSet H S (q 1) := by
  intro t h0 hl
  induction t with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact self_mem_rset (hint 1 (by omega) hl)
    · exact rset_adj (ih hn (by omega)) (hint _ h0 hl)
        ((hq.adj n (n + 1) (by omega) (by omega)).mpr (Or.inl rfl))
theorem bal_of_IP {G : SimpleGraph V} {A B : Set V}
    (h1 : ∀ (q : ℕ → V) (ℓ : ℕ), IP G q ℓ → Odd ℓ → q 0 ∈ B → q ℓ ∈ B →
      ¬ G.Adj (q 0) (q ℓ) → (∀ t, 0 < t → t < ℓ → q t ∈ A) → False)
    (h2 : ∀ (q : ℕ → V) (ℓ : ℕ), IP Gᶜ q ℓ → Odd ℓ → q 0 ∈ A → q ℓ ∈ A →
      G.Adj (q 0) (q ℓ) → (∀ t, 0 < t → t < ℓ → q t ∈ B) → False) :
    IsBalanced G A B := by
  refine ⟨fun p u v hp hodd hu hv huB hvB hna hint => ?_,
    fun p u v hp hodd hu hv huA hvA ha hint => ?_⟩
  · refine h1 (fun t => p.getD t u) (p.length - 1) (IP_of_isInducedPath hp u) hodd ?_ ?_ ?_ ?_
    · show p.getD 0 u ∈ B; rw [getD_head hu]; exact huB
    · show p.getD (p.length - 1) u ∈ B; rw [getD_last hv]; exact hvB
    · show ¬ G.Adj (p.getD 0 u) (p.getD (p.length - 1) u)
      rw [getD_head hu, getD_last hv]; exact hna
    · intro t h0 hl; exact idx_interior hp hu hv hint t h0 hl
  · refine h2 (fun t => p.getD t u) (p.length - 1) (IP_of_isInducedPath hp u) hodd ?_ ?_ ?_ ?_
    · show p.getD 0 u ∈ A; rw [getD_head hu]; exact huA
    · show p.getD (p.length - 1) u ∈ A; rw [getD_last hv]; exact hvA
    · show G.Adj (p.getD 0 u) (p.getD (p.length - 1) u)
      rw [getD_head hu, getD_last hv]; exact ha
    · intro t h0 hl; exact idx_interior hp hu hv hint t h0 hl
theorem anti_len {G : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP Gᶜ q ℓ) (hodd : Odd ℓ)
    (ha : G.Adj (q 0) (q ℓ)) : 3 ≤ ℓ := by
  rcases hodd with ⟨r, hr⟩
  by_contra h
  have h1 : ℓ = 1 := by omega
  subst h1
  have := (hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
  rw [SimpleGraph.compl_adj] at this; exact this.2 ha
theorem path_len {G : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (hodd : Odd ℓ)
    (hna : ¬ G.Adj (q 0) (q ℓ)) : 3 ≤ ℓ := by
  rcases hodd with ⟨r, hr⟩
  by_contra h
  have h1 : ℓ = 1 := by omega
  subst h1
  exact hna ((hq.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl))
theorem int_nb {H : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP H q ℓ) (h3 : 3 ≤ ℓ) (t : ℕ)
    (h0 : 0 < t) (hl : t < ℓ) : ∃ s, 0 < s ∧ s < ℓ ∧ H.Adj (q t) (q s) := by
  rcases Nat.lt_or_ge 1 t with h | h
  · exact ⟨t - 1, by omega, by omega, (hq.adj t (t - 1) (by omega) (by omega)).mpr (Or.inr (by omega))⟩
  · exact ⟨t + 1, by omega, by omega, (hq.adj t (t + 1) (by omega) (by omega)).mpr (Or.inl rfl)⟩
end G10
section G12
variable {V : Type*}
theorem two_paths_even {H : SimpleGraph V} (hB : NoOdd H) {p q : ℕ → V} {k l : ℕ}
    (hp : IP H p k) (hq : IP H q l) (hk : 2 ≤ k) (hl : 2 ≤ l) (h0 : p 0 = q 0)
    (hkl : p k = q l)
    (hd : ∀ i j, 0 < i → i < k → 0 < j → j < l → p i ≠ q j)
    (ha : ∀ i j, 0 < i → i < k → 0 < j → j < l → ¬ H.Adj (p i) (q j)) : Even (k + l) := by
  have hr := (hq.sub 1 (l - 1) (by omega) (by omega)).rev
  have e : ∀ j, (fun t => (fun t => q (1 + t)) (l - 1 - 1 - t)) j = q (1 + (l - 2 - j)) := by
    intro j; show q (1 + (l - 1 - 1 - j)) = _; congr 2
  have hd' : ∀ i j, i ≤ k → j ≤ l - 1 - 1 →
      p i ≠ (fun t => (fun t => q (1 + t)) (l - 1 - 1 - t)) j := by
    intro i j hi hj
    rw [e]
    by_cases hi0 : i = 0
    · subst hi0; rw [h0]; intro h
      have := hq.inj 0 (1 + (l - 2 - j)) (by omega) (by omega) h; omega
    by_cases hik : i = k
    · subst hik; rw [hkl]; intro h
      have := hq.inj l (1 + (l - 2 - j)) le_rfl (by omega) h; omega
    exact hd i _ (by omega) (by omega) (by omega) (by omega)
  have hc' : ∀ i j, i ≤ k → j ≤ l - 1 - 1 →
      (H.Adj (p i) ((fun t => (fun t => q (1 + t)) (l - 1 - 1 - t)) j) ↔
        ((i = k ∧ j = 0) ∨ (i = 0 ∧ j = l - 1 - 1))) := by
    intro i j hi hj
    rw [e]
    by_cases hi0 : i = 0
    · subst hi0; rw [h0, hq.adj 0 _ (by omega) (by omega)]; omega
    by_cases hik : i = k
    · subst hik; rw [hkl, hq.adj l _ le_rfl (by omega)]; omega
    constructor
    · intro h; exact absurd h (ha i _ (by omega) (by omega) (by omega) (by omega))
    · intro h; omega
  have hh := (hole_of_append hp hr hd' hc' (by omega)).even hB
  have : k + (l - 1 - 1) + 2 = k + l := by omega
  rwa [this] at hh
theorem via_IP {H : SimpleGraph V} {P : List V} {u v : V} {S : Set V}
    (h : IsPathVia H P u v S) :
    ∃ p k, IP H p k ∧ p 0 = u ∧ p k = v ∧ k = P.length - 1 ∧
      ∀ t, 0 < t → t < k → p t ∈ S := by
  obtain ⟨hP, hu, hv, hint⟩ := h
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  refine ⟨fun t => P.getD t u, P.length - 1, IP_of_isInducedPath hP u, getD_head hu,
    getD_last hv, rfl, fun t h0 h1 => hint ⟨t, h0, by omega, getElem?_getD_of_lt u (by omega)⟩⟩
theorem path_through [Fintype V] {G : SimpleGraph V} {S : Set V} (hS : IsConnectedSet G S)
    {u v a b : V} (ha : a ∈ S) (hb : b ∈ S) (hua : G.Adj u a) (hvb : G.Adj v b) :
    ∃ m r, IP G r m ∧ r 0 = u ∧ r m = v ∧ ∀ t, 0 < t → t < m → r t ∈ S := by
  classical
  let T : Set V := insert u (insert v S)
  have hST : yf S ⊆ yf T := fun x hx => by
    rw [mem_yf] at hx ⊢; exact Or.inr (Or.inr hx)
  have hab : (Hgraph G (yf S)).Reachable a b := by
    let f : G.induce S →g Hgraph G (yf S) :=
      { toFun := fun x => x.1
        map_rel' := by
          intro x y hxy
          exact ⟨hxy, by simpa using x.2, by simpa using y.2⟩ }
    exact (hS a ha b hb).map f
  have huT : u ∈ yf T := by rw [mem_yf]; exact Or.inl rfl
  have hvT : v ∈ yf T := by rw [mem_yf]; exact Or.inr (Or.inl rfl)
  have haT : a ∈ yf T := hST (by rw [mem_yf]; exact ha)
  have hbT : b ∈ yf T := hST (by rw [mem_yf]; exact hb)
  have hr : (Hgraph G (yf T)).Reachable u v :=
    (SimpleGraph.Adj.reachable (show (Hgraph G (yf T)).Adj u a from ⟨hua, huT, haT⟩)).trans
      ((reach_mono G hST hab).trans
        (SimpleGraph.Adj.reachable (show (Hgraph G (yf T)).Adj b v from ⟨hvb.symm, hbT, hvT⟩)))
  obtain ⟨m, r, hIP, h0, hm, hmem⟩ := exists_induced_path G (yf T) huT hvT hr
  refine ⟨m, r, hIP, h0, hm, fun t ht0 htm => ?_⟩
  have h := hmem t htm.le
  rw [mem_yf] at h
  rcases h with h | h | h
  · rw [← h0] at h; have := hIP.inj t 0 htm.le (by omega) h; omega
  · rw [← hm] at h; have := hIP.inj t m htm.le le_rfl h; omega
  · exact h
end G12
end TOOLSAux
set_option autoImplicit false
namespace SPGT.S16C
open StrongPerfectGraph.Main SPGT SPGT.RR
variable {V : Type*}
def sg (p : ℕ → V) (k : ℕ) (q : ℕ → V) : ℕ → V := fun t => if t ≤ k then p t else q (t - k)
theorem sg_le {p q : ℕ → V} {k t : ℕ} (h : t ≤ k) : sg p k q t = p t := if_pos h
theorem sg_gt {p q : ℕ → V} {k t : ℕ} (h : k < t) : sg p k q t = q (t - k) := if_neg (by omega)
theorem IP_congr {H : SimpleGraph V} {p q : ℕ → V} {k : ℕ} (hp : IP H p k)
    (e : ∀ t, t ≤ k → p t = q t) : IP H q k :=
  ⟨fun a b ha hb hab => hp.inj a b ha hb (by rw [e a ha, e b hb]; exact hab),
   fun a b ha hb => by rw [← e a ha, ← e b hb]; exact hp.adj a b ha hb⟩
theorem IP_sg {H : SimpleGraph V} {p q : ℕ → V} {k l : ℕ} (hp : IP H p k) (hq : IP H q l)
    (he : p k = q 0)
    (hd : ∀ s t, s < k → 0 < t → t ≤ l → p s ≠ q t)
    (hn : ∀ s t, s < k → 0 < t → t ≤ l → ¬ H.Adj (p s) (q t)) :
    IP H (sg p k q) (k + l) := by
  refine ⟨fun a b ha hb hab => ?_, fun a b ha hb => ?_⟩
  · rcases le_or_gt a k with h1 | h1 <;> rcases le_or_gt b k with h2 | h2
    · rw [sg_le h1, sg_le h2] at hab; exact hp.inj a b h1 h2 hab
    · rw [sg_le h1, sg_gt h2] at hab
      rcases lt_or_eq_of_le h1 with h3 | h3
      · exact absurd hab (hd a (b - k) h3 (by omega) (by omega))
      · subst h3; rw [he] at hab; have := hq.inj 0 (b - a) (by omega) (by omega) hab; omega
    · rw [sg_gt h1, sg_le h2] at hab
      rcases lt_or_eq_of_le h2 with h3 | h3
      · exact absurd hab.symm (hd b (a - k) h3 (by omega) (by omega))
      · subst h3; rw [he] at hab; have := hq.inj (a - b) 0 (by omega) (by omega) hab; omega
    · rw [sg_gt h1, sg_gt h2] at hab; have := hq.inj _ _ (by omega) (by omega) hab; omega
  · rcases le_or_gt a k with h1 | h1 <;> rcases le_or_gt b k with h2 | h2
    · rw [sg_le h1, sg_le h2]; exact hp.adj a b h1 h2
    · rw [sg_le h1, sg_gt h2]
      rcases lt_or_eq_of_le h1 with h3 | h3
      · exact ⟨fun h => absurd h (hn a (b - k) h3 (by omega) (by omega)), fun h => by omega⟩
      · subst h3; rw [he, hq.adj 0 (b - a) (by omega) (by omega)]
        exact ⟨fun h => by omega, fun h => by omega⟩
    · rw [sg_gt h1, sg_le h2]
      rcases lt_or_eq_of_le h2 with h3 | h3
      · exact ⟨fun h => absurd h.symm (hn b (a - k) h3 (by omega) (by omega)), fun h => by omega⟩
      · subst h3; rw [he, hq.adj (a - b) 0 (by omega) (by omega)]
        exact ⟨fun h => by omega, fun h => by omega⟩
    · rw [sg_gt h1, sg_gt h2, hq.adj _ _ (by omega) (by omega)]
      exact ⟨fun h => by omega, fun h => by omega⟩
structure Setup (G : SimpleGraph V) (X : Finset V) (c : ℕ → V) (n ch i cj : ℕ) (f : ℕ → V)
    (L : ℕ) : Prop where
  h0 : 0 < ch
  hi : ch < i
  ij : i + 1 < cj
  jn : cj + 1 < n
  inj : ∀ a b, a < n → b < n → c a = c b → a = b
  adj : ∀ a b, a < n → b < n → ¬ (a = ch ∧ b = cj) → ¬ (a = cj ∧ b = ch) →
    (G.Adj (c a) (c b) ↔ (a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = n) ∨ (b = 0 ∧ a + 1 = n)))
  cX : ∀ a, a < n → c a ∉ X
  xc : ∀ a, a < n → (XC G X (c a) ↔ (a + 1 = n ∨ a = 0 ∨ a = i ∨ a = i + 1))
  fip : IP G f L
  f0 : f 0 = c ch
  fL : f L = c cj
  fX : ∀ t, t ≤ L → f t ∉ X
  fxc : ∀ t, t ≤ L → ¬ XC G X (f t)
  fd : ∀ t a, 0 < t → t < L → a < n → f t ≠ c a
  fn : ∀ t a, 0 < t → t < L → a < n → a ≠ ch → a ≠ cj → ¬ G.Adj (f t) (c a)
section S
variable {G : SimpleGraph V} {X : Finset V} {c : ℕ → V} {n ch i cj : ℕ} {f : ℕ → V} {L : ℕ}
theorem Setup.L1 (S : Setup G X c n ch i cj f L) : 1 ≤ L := by
  by_contra h
  have hL : L = 0 := by omega
  have e := S.f0.symm.trans (hL ▸ S.fL)
  have := S.hi; have := S.ij; have := S.jn
  have := S.inj _ _ (by omega) (by omega) e
  omega
theorem Setup.A (S : Setup G X c n ch i cj f L) : ∀ a b, a < n → b < n →
    (G.Adj (c a) (c b) ↔ (a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = n) ∨ (b = 0 ∧ a + 1 = n) ∨
      (L = 1 ∧ (a = ch ∧ b = cj ∨ a = cj ∧ b = ch)))) := by
  have := S.h0; have := S.hi; have := S.ij; have := S.jn; have := S.L1
  have key : G.Adj (c ch) (c cj) ↔ L = 1 := by
    rw [← S.f0, ← S.fL, S.fip.adj 0 L (by omega) le_rfl]; omega
  intro a b ha hb
  by_cases e1 : a = ch ∧ b = cj
  · obtain ⟨rfl, rfl⟩ := e1; rw [key]; omega
  by_cases e2 : a = cj ∧ b = ch
  · obtain ⟨rfl, rfl⟩ := e2; rw [G.adj_comm, key]; omega
  rw [S.adj a b ha hb e1 e2]
  exact ⟨fun h => by omega, fun h => by omega⟩
theorem Setup.arc (S : Setup G X c n ch i cj f L) {a b : ℕ} (hb : b < n) (hab : a ≤ b)
    (hw : ¬ (a = 0 ∧ b + 1 = n)) (hch : ¬ (a ≤ ch ∧ cj ≤ b ∧ L = 1)) :
    IP G (fun t => c (a + t)) (b - a) := by
  refine ⟨fun s t hs ht e => ?_, fun s t hs ht => ?_⟩
  · have := S.inj _ _ (by omega) (by omega) e; omega
  · rw [S.A (a + s) (a + t) (by omega) (by omega)]
    exact ⟨fun h => by omega, fun h => by omega⟩
theorem Setup.arcr (S : Setup G X c n ch i cj f L) {a b : ℕ} (hb : b < n) (hab : a ≤ b)
    (hw : ¬ (a = 0 ∧ b + 1 = n)) (hch : ¬ (a ≤ ch ∧ cj ≤ b ∧ L = 1)) :
    IP G (fun t => c (b - t)) (b - a) :=
  IP_congr (S.arc hb hab hw hch).rev (fun t ht => by
    show c (a + (b - a - t)) = c (b - t); congr 1; omega)
theorem Setup.even_i (S : Setup G X c n ch i cj f L) (hB : IsBerge G) (hX : AC G X) :
    i % 2 = 0 := by
  have := S.h0; have := S.hi; have := S.ij; have := S.jn
  by_contra hodd
  have hp := S.arc (a := 0) (b := i) (by omega) (by omega) (by omega) (by omega)
  have hv : XC G X (c (i + 1)) := (S.xc (i + 1) (by omega)).mpr (by omega)
  obtain ⟨t, ht0, hti, hadj⟩ := corollary_2_1 hB hX hp (Nat.odd_iff.mpr (by omega))
    (fun t ht => S.cX _ (by omega)) ((S.xc _ (by omega)).mpr (by omega))
    ((S.xc _ (by omega)).mpr (by omega))
    (fun ⟨t, ht, h1, h2⟩ => by
      rw [S.xc _ (by omega)] at h1 h2; omega) hv
  rw [S.A _ _ (by omega) (by omega)] at hadj
  omega
theorem Setup.even_n (S : Setup G X c n ch i cj f L) (hB : IsBerge G) (hX : AC G X) :
    (n - i - 2) % 2 = 0 := by
  have := S.h0; have := S.hi; have := S.ij; have := S.jn
  by_contra hodd
  have hp := S.arc (a := i + 1) (b := n - 1) (by omega) (by omega) (by omega) (by omega)
  have hv : XC G X (c i) := (S.xc i (by omega)).mpr (by omega)
  obtain ⟨t, ht0, hti, hadj⟩ := corollary_2_1 hB hX hp (Nat.odd_iff.mpr (by omega))
    (fun t ht => S.cX _ (by omega)) ((S.xc _ (by omega)).mpr (by omega))
    ((S.xc _ (by omega)).mpr (by omega))
    (fun ⟨t, ht, h1, h2⟩ => by
      rw [S.xc _ (by omega)] at h1 h2; omega) hv
  rw [S.A _ _ (by omega) (by omega)] at hadj
  omega
theorem ip3' {H : SimpleGraph V} {x y z : V} (hxy : H.Adj x y) (hyz : H.Adj y z)
    (hxz : ¬ H.Adj x z) (dxz : x ≠ z) : IP H (fun t => [x, y, z].getD t x) 2 := by
  have d1 := hxy.ne
  have d2 := hyz.ne
  refine ⟨fun i j hi hj h => ?_, fun i j hi hj => ?_⟩
  · interval_cases i <;> interval_cases j <;> simp_all [eq_comm]
  · interval_cases i <;> interval_cases j <;> simp_all [SimpleGraph.adj_comm]
theorem Setup.even_hole (S : Setup G X c n ch i cj f L) (hB : IsBerge G) :
    (ch + L + n - cj) % 2 = 0 := by
  have := S.h0; have := S.hi; have := S.ij; have := S.jn; have := S.L1
  have hP1 : IP G (fun t => c (ch - t)) ch :=
    S.arcr (a := 0) (b := ch) (by omega) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge L 2 with hL | hL
  · have hL1 : L = 1 := by omega
    have hP2 : IP G (fun t => c (n - 1 - t)) (n - 1 - (cj + 1)) :=
      S.arcr (a := cj + 1) (b := n - 1) (by omega) (by omega) (by omega) (by omega)
    have hW := IP.append hP1 hP2
      (fun s t hs ht e => by have := S.inj _ _ (by omega) (by omega) e; omega)
      (fun s t hs ht => by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := (S.A _ _ (by omega) (by omega)).mp h; omega
        · exact (S.A _ _ (by omega) (by omega)).mpr (by omega))
    have hcj : G.Adj (c ch) (c cj) := (S.A _ _ (by omega) (by omega)).mpr (by omega)
    have hcj1 : G.Adj (c cj) (c (cj + 1)) := (S.A _ _ (by omega) (by omega)).mpr (by omega)
    have hnn : ¬ G.Adj (c ch) (c (cj + 1)) := fun h => by
      have := (S.A _ _ (by omega) (by omega)).mp h; omega
    have hne : c ch ≠ c (cj + 1) := fun e => by have := S.inj _ _ (by omega) (by omega) e; omega
    have hF := ip3' hcj hcj1 hnn hne
    have hev := TOOLSAux.two_paths_even hB.1 hW hF (by omega) le_rfl
      (by rw [app_le (Nat.zero_le _)]; rfl)
      (by rw [app_gt (by omega)]; show c _ = c (cj + 1); congr 1; omega)
      (fun s t hs hsk ht htl => by
        obtain rfl : t = 1 := by omega
        show _ ≠ c cj
        rcases le_or_gt s ch with h1 | h1
        · rw [app_le h1]; intro e; have := S.inj _ _ (by omega) (by omega) e; omega
        · rw [app_gt h1]; intro e; have := S.inj _ _ (by omega) (by omega) e; omega)
      (fun s t hs hsk ht htl => by
        obtain rfl : t = 1 := by omega
        show ¬ G.Adj _ (c cj)
        rcases le_or_gt s ch with h1 | h1
        · rw [app_le h1]; intro e; have := (S.A _ _ (by omega) (by omega)).mp e; omega
        · rw [app_gt h1]; intro e; have := (S.A _ _ (by omega) (by omega)).mp e; omega)
    have := Nat.even_iff.mp hev
    omega
  · have hP2 : IP G (fun t => c (n - 1 - t)) (n - 1 - cj) :=
      S.arcr (a := cj) (b := n - 1) (by omega) (by omega) (by omega) (by omega)
    have hW := IP.append hP1 hP2
      (fun s t hs ht e => by have := S.inj _ _ (by omega) (by omega) e; omega)
      (fun s t hs ht => by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := (S.A _ _ (by omega) (by omega)).mp h; omega
        · exact (S.A _ _ (by omega) (by omega)).mpr (by omega))
    have hev := TOOLSAux.two_paths_even hB.1 hW S.fip (by omega) hL
      (by rw [app_le (Nat.zero_le _), S.f0]; rfl)
      (by rw [app_gt (by omega), S.fL]; show c _ = c cj; congr 1; omega)
      (fun s t hs hsk ht htl => by
        rcases le_or_gt s ch with h1 | h1
        · rw [app_le h1]; exact (S.fd t _ ht htl (by omega)).symm
        · rw [app_gt h1]; exact (S.fd t _ ht htl (by omega)).symm)
      (fun s t hs hsk ht htl => by
        rcases le_or_gt s ch with h1 | h1
        · rw [app_le h1]; intro e
          exact S.fn t _ ht htl (by omega) (by omega) (by omega) e.symm
        · rw [app_gt h1]; intro e
          exact S.fn t _ ht htl (by omega) (by omega) (by omega) e.symm)
    have := Nat.even_iff.mp hev
    omega
theorem Setup.R_len (S : Setup G X c n ch i cj f L) (hB : IsBerge G)
    (hLP : ¬ ContainsLongPrism G) (hX : AC G X) : i = ch + 1 ∧ L = 1 ∧ cj + 2 = n := by
  have := S.h0; have := S.hi; have := S.ij; have := S.jn; have := S.L1
  have hA1 : IP G (fun t => c (i - t)) (i - ch) :=
    S.arcr (a := ch) (b := i) (by omega) (by omega) (by omega) (by omega)
  have hR1 := IP_sg hA1 S.fip (by show c (i - (i - ch)) = f 0; rw [S.f0]; congr 1; omega)
    (fun s t hs ht htL => by
      show c (i - s) ≠ f t
      rcases lt_or_eq_of_le htL with h | h
      · exact (S.fd t _ ht h (by omega)).symm
      · rw [h, S.fL]; intro e; have := S.inj _ _ (by omega) (by omega) e; omega)
    (fun s t hs ht htL => by
      show ¬ G.Adj (c (i - s)) (f t)
      rcases lt_or_eq_of_le htL with h | h
      · exact fun hh => S.fn t (i - s) ht h (by omega) (by omega) (by omega) hh.symm
      · rw [h, S.fL]; intro e; have := (S.A _ _ (by omega) (by omega)).mp e; omega)
  have hB1 : IP G (fun t => c (cj + t)) (n - 1 - cj) :=
    S.arc (a := cj) (b := n - 1) (by omega) (by omega) (by omega) (by omega)
  have hR := IP_sg hR1 hB1
    (by rw [sg_gt (by omega)]; show f (i - ch + L - (i - ch)) = c (cj + 0)
        rw [show i - ch + L - (i - ch) = L by omega, S.fL, Nat.add_zero])
    (fun s t hs ht htk => by
      show sg _ _ _ s ≠ c (cj + t)
      rcases le_or_gt s (i - ch) with h1 | h1
      · rw [sg_le h1]; intro e; have := S.inj _ _ (by omega) (by omega) e; omega
      · rw [sg_gt h1]; exact S.fd _ _ (by omega) (by omega) (by omega))
    (fun s t hs ht htk => by
      show ¬ G.Adj (sg _ _ _ s) (c (cj + t))
      rcases le_or_gt s (i - ch) with h1 | h1
      · rw [sg_le h1]; intro e; have := (S.A _ _ (by omega) (by omega)).mp e; omega
      · rw [sg_gt h1]; exact S.fn _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  set R := sg (sg (fun t => c (i - t)) (i - ch) f) (i - ch + L) (fun t => c (cj + t)) with hRdef
  have Rv : ∀ t, (t ≤ i - ch ∧ R t = c (i - t)) ∨
      (i - ch < t ∧ t ≤ i - ch + L ∧ R t = f (t - (i - ch))) ∨
      (i - ch + L < t ∧ R t = c (cj + (t - (i - ch + L)))) := by
    intro t
    rcases le_or_gt t (i - ch + L) with h1 | h1
    · rcases le_or_gt t (i - ch) with h2 | h2
      · left; exact ⟨h2, by rw [hRdef, sg_le h1, sg_le h2]⟩
      · right; left; exact ⟨h2, h1, by rw [hRdef, sg_le h1, sg_gt h2]⟩
    · right; right; exact ⟨h1, by rw [hRdef, sg_gt h1]⟩
  have hodd : (i - ch + L + (n - 1 - cj)) % 2 = 1 := by
    have e1 := S.even_i hB hX; have e2 := S.even_hole hB; omega
  have nint : ∀ t, 0 < t → t < i - ch + L + (n - 1 - cj) → ¬ XC G X (R t) := by
    intro t h0 hk
    rcases Rv t with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩ <;> rw [e]
    · rw [S.xc _ (by omega)]; omega
    · exact S.fxc _ (by omega)
    · rw [S.xc _ (by omega)]; omega
  by_cases hk5 : 5 ≤ i - ch + L + (n - 1 - cj)
  · exfalso
    refine SPGT.S17.l136 hB hLP hX hR (Nat.odd_iff.mpr hodd) hk5 ?_ ?_ ?_ ?_
    · intro t ht
      rcases Rv t with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩ <;> rw [e]
      · exact S.cX _ (by omega)
      · exact S.fX _ (by omega)
      · exact S.cX _ (by omega)
    · rcases Rv 0 with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩
      · rw [e]; exact (S.xc _ (by omega)).mpr (by omega)
      · omega
      · omega
    · rcases Rv (i - ch + L + (n - 1 - cj)) with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩
      · omega
      · omega
      · rw [e]; exact (S.xc _ (by omega)).mpr (by omega)
    · rintro ⟨t, ht, h1, h2⟩
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; exact nint 1 (by omega) (by omega) h2
      · exact nint t h ht h1
  · refine ⟨by omega, by omega, by omega⟩
theorem Setup.R'_len (S : Setup G X c n ch i cj f L) (hB : IsBerge G)
    (hLP : ¬ ContainsLongPrism G) (hX : AC G X) : ch = 1 ∧ L = 1 ∧ cj = i + 2 := by
  have := S.h0; have := S.hi; have := S.ij; have := S.jn; have := S.L1
  have hA1 : IP G (fun t => c (0 + t)) ch :=
    S.arc (a := 0) (b := ch) (by omega) (by omega) (by omega) (by omega)
  have hR1 := IP_sg hA1 S.fip (by show c (0 + ch) = f 0; rw [S.f0, Nat.zero_add])
    (fun s t hs ht htL => by
      show c (0 + s) ≠ f t
      rcases lt_or_eq_of_le htL with h | h
      · exact (S.fd t _ ht h (by omega)).symm
      · rw [h, S.fL]; intro e; have := S.inj _ _ (by omega) (by omega) e; omega)
    (fun s t hs ht htL => by
      show ¬ G.Adj (c (0 + s)) (f t)
      rcases lt_or_eq_of_le htL with h | h
      · exact fun hh => S.fn t (0 + s) ht h (by omega) (by omega) (by omega) hh.symm
      · rw [h, S.fL]; intro e; have := (S.A _ _ (by omega) (by omega)).mp e; omega)
  have hB1 : IP G (fun t => c (cj - t)) (cj - (i + 1)) :=
    S.arcr (a := i + 1) (b := cj) (by omega) (by omega) (by omega) (by omega)
  have hR := IP_sg hR1 hB1
    (by rw [sg_gt (by omega)]; show f (ch + L - ch) = c (cj - 0)
        rw [show ch + L - ch = L by omega, S.fL, Nat.sub_zero])
    (fun s t hs ht htk => by
      show sg _ _ _ s ≠ c (cj - t)
      rcases le_or_gt s ch with h1 | h1
      · rw [sg_le h1]; intro e; have := S.inj _ _ (by omega) (by omega) e; omega
      · rw [sg_gt h1]; exact S.fd _ _ (by omega) (by omega) (by omega))
    (fun s t hs ht htk => by
      show ¬ G.Adj (sg _ _ _ s) (c (cj - t))
      rcases le_or_gt s ch with h1 | h1
      · rw [sg_le h1]; intro e; have := (S.A _ _ (by omega) (by omega)).mp e; omega
      · rw [sg_gt h1]; exact S.fn _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  set R := sg (sg (fun t => c (0 + t)) ch f) (ch + L) (fun t => c (cj - t)) with hRdef
  have Rv : ∀ t, (t ≤ ch ∧ R t = c (0 + t)) ∨
      (ch < t ∧ t ≤ ch + L ∧ R t = f (t - ch)) ∨
      (ch + L < t ∧ R t = c (cj - (t - (ch + L)))) := by
    intro t
    rcases le_or_gt t (ch + L) with h1 | h1
    · rcases le_or_gt t ch with h2 | h2
      · left; exact ⟨h2, by rw [hRdef, sg_le h1, sg_le h2]⟩
      · right; left; exact ⟨h2, h1, by rw [hRdef, sg_le h1, sg_gt h2]⟩
    · right; right; exact ⟨h1, by rw [hRdef, sg_gt h1]⟩
  have hodd : (ch + L + (cj - (i + 1))) % 2 = 1 := by
    have e1 := S.even_n hB hX; have e2 := S.even_hole hB; omega
  have nint : ∀ t, 0 < t → t < ch + L + (cj - (i + 1)) → ¬ XC G X (R t) := by
    intro t h0 hk
    rcases Rv t with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩ <;> rw [e]
    · rw [S.xc _ (by omega)]; omega
    · exact S.fxc _ (by omega)
    · rw [S.xc _ (by omega)]; omega
  by_cases hk5 : 5 ≤ ch + L + (cj - (i + 1))
  · exfalso
    refine SPGT.S17.l136 hB hLP hX hR (Nat.odd_iff.mpr hodd) hk5 ?_ ?_ ?_ ?_
    · intro t ht
      rcases Rv t with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩ <;> rw [e]
      · exact S.cX _ (by omega)
      · exact S.fX _ (by omega)
      · exact S.cX _ (by omega)
    · rcases Rv 0 with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩
      · rw [e]; exact (S.xc _ (by omega)).mpr (by omega)
      · omega
      · omega
    · rcases Rv (ch + L + (cj - (i + 1))) with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩
      · omega
      · omega
      · rw [e]; exact (S.xc _ (by omega)).mpr (by omega)
    · rintro ⟨t, ht, h1, h2⟩
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; exact nint 1 (by omega) (by omega) h2
      · exact nint t h ht h1
  · refine ⟨by omega, by omega, by omega⟩
theorem ip2 {H : SimpleGraph V} {x y : V} (hxy : H.Adj x y) : IP H (pair2 x y) 1 := by
  refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · interval_cases i <;> interval_cases j <;> simp_all
  · interval_cases i <;> interval_cases j <;> simp_all [hxy.symm]
theorem Setup.false [Fintype V] {Y : Set V} (S : Setup G (TOOLSAux.yf Y) c n ch i cj f L)
    (hB : IsBerge G) (hLP : ¬ ContainsLongPrism G) (hLPc : ¬ ContainsLongPrism Gᶜ)
    (hX : AC G (TOOLSAux.yf Y)) (hYc : IsConnectedSet Gᶜ Y) : False := by
  obtain ⟨e1, e2, e3⟩ := S.R_len hB hLP hX
  obtain ⟨e4, -, e6⟩ := S.R'_len hB hLP hX
  subst e4 e2
  have hi2 : i = 2 := by omega
  subst hi2
  have hc4 : cj = 4 := by omega
  subst hc4
  have hn6 : n = 6 := by omega
  subst hn6
  have GA := S.A
  have cGi : ∀ a b, a < 6 → b < 6 → a ≠ b → (Gᶜ.Adj (c a) (c b) ↔ ¬ (a + 1 = b ∨ b + 1 = a ∨
      (a = 0 ∧ b + 1 = 6) ∨ (b = 0 ∧ a + 1 = 6) ∨ (1 = 1 ∧ (a = 1 ∧ b = 4 ∨ a = 4 ∧ b = 1)))) := by
    intro a b ha hb hab
    rw [SimpleGraph.compl_adj, GA a b ha hb]
    exact ⟨fun h => h.2, fun h => ⟨fun e => hab (S.inj a b ha hb e), h⟩⟩
  have cY : ∀ a, a < 6 → c a ∉ Y := fun a ha hm => S.cX a ha (TOOLSAux.mem_yf.mpr hm)
  have nY : ∀ a, a < 6 → (a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 5) → ∀ y ∈ Y, ¬ Gᶜ.Adj (c a) y := by
    intro a ha hx y hy h
    have hxc := (S.xc a ha).mpr (by omega)
    exact ((SimpleGraph.compl_adj G _ _).mp h).2 (hxc.2 y (TOOLSAux.mem_yf.mpr hy))
  have anti : ∀ a, a < 6 → (a = 1 ∨ a = 4) → ∃ y ∈ Y, Gᶜ.Adj (c a) y := by
    intro a ha hx
    have hn : ¬ XC G (TOOLSAux.yf Y) (c a) := by rw [S.xc a ha]; omega
    by_contra hh
    push_neg at hh
    refine hn ⟨S.cX a ha, fun y hy => ?_⟩
    by_contra hny
    exact hh y (TOOLSAux.mem_yf.mp hy) ((SimpleGraph.compl_adj G _ _).mpr
      ⟨fun e => S.cX a ha (by rw [e]; exact hy), hny⟩)
  obtain ⟨y4, hy4, h4⟩ := anti 4 (by norm_num) (by norm_num)
  obtain ⟨y1, hy1, h1⟩ := anti 1 (by norm_num) (by norm_num)
  obtain ⟨m, r, hr, hr0, hrm, hrY⟩ := TOOLSAux.path_through hYc hy4 hy1 h4 h1
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · exfalso
      interval_cases m
      · have := S.inj 4 1 (by norm_num) (by norm_num) (hr0.symm.trans hrm); omega
      · have hh := (hr.adj 0 1 (by norm_num) le_rfl).mpr (Or.inl rfl)
        rw [hr0, hrm, cGi 4 1 (by norm_num) (by norm_num) (by norm_num)] at hh
        exact hh (by decide)
    · exact h
  have dr : ∀ a, a < 6 → a ≠ 4 → a ≠ 1 → ∀ t, t ≤ m → c a ≠ r t := by
    intro a ha h4 h1 t ht e
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, hr0] at e; have := S.inj _ _ ha (by norm_num) e; omega
    · rcases Nat.lt_or_ge t m with h' | h'
      · exact cY a ha (e ▸ hrY t h h')
      · rw [show t = m by omega, hrm] at e; have := S.inj _ _ ha (by norm_num) e; omega
  have eR : ∀ a, a < 6 → (a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 5) → ∀ t, t ≤ m →
      (Gᶜ.Adj (c a) (r t) ↔ (t = 0 ∧ Gᶜ.Adj (c a) (c 4)) ∨ (t = m ∧ Gᶜ.Adj (c a) (c 1))) := by
    intro a ha hx t ht
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; rw [hr0]; constructor
      · intro hh; exact Or.inl ⟨rfl, hh⟩
      · rintro (⟨-, hh⟩ | ⟨hh, -⟩); exact hh; omega
    · rcases Nat.lt_or_ge t m with h' | h'
      · constructor
        · intro hh; exact absurd hh (nY a ha hx _ (hrY t h h'))
        · rintro (⟨hh, -⟩ | ⟨hh, -⟩) <;> omega
      · have htm : t = m := by omega
        subst htm; rw [hrm]; constructor
        · intro hh; exact Or.inr ⟨rfl, hh⟩
        · rintro (⟨hh, -⟩ | ⟨-, hh⟩); omega; exact hh
  have g04 : Gᶜ.Adj (c 0) (c 4) := (cGi 0 4 (by norm_num) (by norm_num) (by norm_num)).mpr (by decide)
  have g01 : ¬ Gᶜ.Adj (c 0) (c 1) := fun h => (cGi 0 1 (by norm_num) (by norm_num) (by norm_num)).mp h (by decide)
  have g34 : ¬ Gᶜ.Adj (c 3) (c 4) := fun h => (cGi 3 4 (by norm_num) (by norm_num) (by norm_num)).mp h (by decide)
  have g31 : Gᶜ.Adj (c 3) (c 1) := (cGi 3 1 (by norm_num) (by norm_num) (by norm_num)).mpr (by decide)
  have g24 : Gᶜ.Adj (c 2) (c 4) := (cGi 2 4 (by norm_num) (by norm_num) (by norm_num)).mpr (by decide)
  have g21 : ¬ Gᶜ.Adj (c 2) (c 1) := fun h => (cGi 2 1 (by norm_num) (by norm_num) (by norm_num)).mp h (by decide)
  have g54 : ¬ Gᶜ.Adj (c 5) (c 4) := fun h => (cGi 5 4 (by norm_num) (by norm_num) (by norm_num)).mp h (by decide)
  have g51 : Gᶜ.Adj (c 5) (c 1) := (cGi 5 1 (by norm_num) (by norm_num) (by norm_num)).mpr (by decide)
  have g03 : Gᶜ.Adj (c 0) (c 3) := (cGi 0 3 (by norm_num) (by norm_num) (by norm_num)).mpr (by decide)
  have g25 : Gᶜ.Adj (c 2) (c 5) := (cGi 2 5 (by norm_num) (by norm_num) (by norm_num)).mpr (by decide)
  have g02 : Gᶜ.Adj (c 0) (c 2) := (cGi 0 2 (by norm_num) (by norm_num) (by norm_num)).mpr (by decide)
  have g05 : ¬ Gᶜ.Adj (c 0) (c 5) := fun h => (cGi 0 5 (by norm_num) (by norm_num) (by norm_num)).mp h (by decide)
  have g32 : ¬ Gᶜ.Adj (c 3) (c 2) := fun h => (cGi 3 2 (by norm_num) (by norm_num) (by norm_num)).mp h (by decide)
  have g35 : Gᶜ.Adj (c 3) (c 5) := (cGi 3 5 (by norm_num) (by norm_num) (by norm_num)).mpr (by decide)
  have res := SPGT.S17.prism3 hLPc (ip2 g03) (ip2 g25) hr le_rfl le_rfl (by omega)
    (by
      intro s t hs ht
      interval_cases s <;> interval_cases t <;> simp only [pair2_zero, pair2_one] <;>
        exact fun e => by have := S.inj _ _ (by norm_num) (by norm_num) e; omega)
    (by
      intro s t hs ht
      interval_cases s <;> simp only [pair2_zero, pair2_one]
      · exact dr 0 (by norm_num) (by norm_num) (by norm_num) t ht
      · exact dr 3 (by norm_num) (by norm_num) (by norm_num) t ht)
    (by
      intro s t hs ht
      interval_cases s <;> simp only [pair2_zero, pair2_one]
      · exact dr 2 (by norm_num) (by norm_num) (by norm_num) t ht
      · exact dr 5 (by norm_num) (by norm_num) (by norm_num) t ht)
    (by
      intro s t hs ht
      interval_cases s <;> interval_cases t <;> simp only [pair2_zero, pair2_one] <;>
        simp [g02, g05, g32, g35])
    (by
      intro s t hs ht
      interval_cases s <;> simp only [pair2_zero, pair2_one]
      · rw [eR 0 (by norm_num) (by norm_num) t ht]; simp only [g04, g01, and_true, and_false, or_false, false_or, true_and]; exact ⟨fun hh => by omega, fun hh => by omega⟩
      · rw [eR 3 (by norm_num) (by norm_num) t ht]; simp only [g34, g31, and_true, and_false, or_false, false_or, true_and]; exact ⟨fun hh => by omega, fun hh => by omega⟩)
    (by
      intro s t hs ht
      interval_cases s <;> simp only [pair2_zero, pair2_one]
      · rw [eR 2 (by norm_num) (by norm_num) t ht]; simp only [g24, g21, and_true, and_false, or_false, false_or, true_and]; exact ⟨fun hh => by omega, fun hh => by omega⟩
      · rw [eR 5 (by norm_num) (by norm_num) t ht]; simp only [g54, g51, and_true, and_false, or_false, false_or, true_and]; exact ⟨fun hh => by omega, fun hh => by omega⟩)
  omega
end S
theorem crst153 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : F6 G)
    (cl : List V) (hn : 6 ≤ cl.length) (hnd : cl.Nodup) (h i j : ℕ) (h0h : 0 < h) (hhi : h < i)
    (hij : i + 1 < j) (hjn : j + 1 < cl.length)
    (hcyc : ∀ a b u w, cl[a]? = some u → cl[b]? = some w → ¬ (a = h ∧ b = j) →
      ¬ (a = j ∧ b = h) → (G.Adj u w ↔ ((a + 1) % cl.length = b ∨ (b + 1) % cl.length = a)))
    (Y : Set V) (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYC : ∀ v ∈ cl, v ∉ Y)
    (hYcomp : ∀ a u, cl[a]? = some u →
      (IsCompleteTo G u Y ↔ (a + 1 = cl.length ∨ a = 0 ∨ a = i ∨ a = i + 1)))
    (F : List V) (ph pj : V) (hph : cl[h]? = some ph) (hpj : cl[j]? = some pj)
    (hF : IsInducedPath G F) (hF0 : F.head? = some ph) (hF1 : F.getLast? = some pj)
    (hFY : ∀ x ∈ F, x ∉ Y)
    (hFint : ∀ x ∈ F, x ≠ ph → x ≠ pj →
      x ∉ cl ∧ ∀ a u, cl[a]? = some u → a ≠ h → a ≠ j → ¬ G.Adj x u) :
    ∃ x ∈ F, IsCompleteTo G x Y := by
  by_contra hcon
  push_neg at hcon
  let c : ℕ → V := fun t => cl.getD t ph
  have hc : ∀ a, a < cl.length → cl[a]? = some (c a) := fun a ha => getElem?_getD_of_lt ph ha
  have hcm : ∀ a, a < cl.length → c a ∈ cl := fun a ha => TOOLSAux.getD_mem ph ha
  let f : ℕ → V := fun t => F.getD t ph
  have hFlen : 0 < F.length := List.length_pos_iff.mpr hF.1
  have hfm : ∀ t, t ≤ F.length - 1 → f t ∈ F := fun t ht => TOOLSAux.getD_mem ph (by omega)
  have fip : IP G f (F.length - 1) := IP_of_isInducedPath hF ph
  have f0 : f 0 = ph := TOOLSAux.getD_head hF0
  have fL : f (F.length - 1) = pj := TOOLSAux.getD_last hF1
  have cch : c h = ph := getD_of_getElem? hph
  have ccj : c j = pj := getD_of_getElem? hpj
  have ne0 : ∀ t, 0 < t → t < F.length - 1 → f t ≠ ph := fun t h1 h2 e => by
    have := fip.inj t 0 (by omega) (by omega) (e.trans f0.symm); omega
  have neL : ∀ t, 0 < t → t < F.length - 1 → f t ≠ pj := fun t h1 h2 e => by
    have := fip.inj t (F.length - 1) (by omega) le_rfl (e.trans fL.symm); omega
  have S : Setup G (TOOLSAux.yf Y) c cl.length h i j f (F.length - 1) :=
    { h0 := h0h
      hi := hhi
      ij := hij
      jn := hjn
      inj := fun a b ha hb e => by
        have e' : cl.getD a ph = cl.getD b ph := e
        rw [getD_eq_getElem' ph ha, getD_eq_getElem' ph hb] at e'
        exact hnd.getElem_inj_iff.mp e'
      adj := fun a b ha hb h1 h2 => by
        rw [hcyc a b (c a) (c b) (hc a ha) (hc b hb) h1 h2, succ_mod_eq' ha, succ_mod_eq' hb]
        split_ifs <;> exact ⟨fun h => by omega, fun h => by omega⟩
      cX := fun a ha hm => hYC (c a) (hcm a ha) (TOOLSAux.mem_yf.mp hm)
      xc := fun a ha => by
        rw [← hYcomp a (c a) (hc a ha)]
        exact ⟨fun h y hy => h.2 y (TOOLSAux.mem_yf.mpr hy),
          fun h => ⟨fun hm => hYC _ (hcm a ha) (TOOLSAux.mem_yf.mp hm),
            fun y hy => h y (TOOLSAux.mem_yf.mp hy)⟩⟩
      fip := fip
      f0 := f0.trans cch.symm
      fL := fL.trans ccj.symm
      fX := fun t ht hm => hFY _ (hfm t ht) (TOOLSAux.mem_yf.mp hm)
      fxc := fun t ht hx => hcon _ (hfm t ht) (fun y hy => hx.2 y (TOOLSAux.mem_yf.mpr hy))
      fd := fun t a ht0 htL ha e =>
        (hFint _ (hfm t (by omega)) (ne0 t ht0 htL) (neL t ht0 htL)).1 (by rw [e]; exact hcm a ha)
      fn := fun t a ht0 htL ha hah haj =>
        (hFint _ (hfm t (by omega)) (ne0 t ht0 htL) (neL t ht0 htL)).2 a (c a) (hc a ha) hah haj }
  exact S.false hG.1.1.1 hG.1.2.1 hG.1.2.2 (TOOLSAux.ac_of_conn hYne hYc) hYc
end SPGT.S16C
open StrongPerfectGraph.Main SPGT
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : F6 G)
    (cl : List V) (hn : 6 ≤ cl.length) (hnd : cl.Nodup) (h i j : ℕ) (h0h : 0 < h) (hhi : h < i)
    (hij : i + 1 < j) (hjn : j + 1 < cl.length)
    (hcyc : ∀ a b u w, cl[a]? = some u → cl[b]? = some w → ¬ (a = h ∧ b = j) →
      ¬ (a = j ∧ b = h) → (G.Adj u w ↔ ((a + 1) % cl.length = b ∨ (b + 1) % cl.length = a)))
    (Y : Set V) (hYne : Y.Nonempty) (hYc : IsConnectedSet Gᶜ Y) (hYC : ∀ v ∈ cl, v ∉ Y)
    (hYcomp : ∀ a u, cl[a]? = some u →
      (IsCompleteTo G u Y ↔ (a + 1 = cl.length ∨ a = 0 ∨ a = i ∨ a = i + 1)))
    (F : List V) (ph pj : V) (hph : cl[h]? = some ph) (hpj : cl[j]? = some pj)
    (hF : IsInducedPath G F) (hF0 : F.head? = some ph) (hF1 : F.getLast? = some pj)
    (hFY : ∀ x ∈ F, x ∉ Y)
    (hFint : ∀ x ∈ F, x ≠ ph → x ≠ pj →
      x ∉ cl ∧ ∀ a u, cl[a]? = some u → a ≠ h → a ≠ j → ¬ G.Adj x u) :
    ∃ x ∈ F, IsCompleteTo G x Y :=
  SPGT.S16C.crst153 G hG cl hn hnd h i j h0h hhi hij hjn hcyc Y hYne hYc hYC hYcomp F ph pj hph hpj
    hF hF0 hF1 hFY hFint
