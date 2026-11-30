-- Prove2me | solution 1 for SPGT.S15.crst_15_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:10:37.471715+00:00
-- url     : https://prove2.me/submissions/93679085-0745-4b6f-aa2e-e77d18ea9e3e

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Theorems.hex_13.hex_97.Thm_SPGT_S10_appears_of_appearance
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
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem tblLK {G : SimpleGraph V} (c : ℕ → V) (q1 q2 : V)
    (hcc : ∀ i j, i < 6 → j < 6 → (G.Adj (c i) (c j) ↔ cadj 6 i j))
    (hq1 : ∀ i, i < 6 → (G.Adj (c i) q1 ↔ (i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5)))
    (hq2 : ∀ i, i < 6 → (G.Adj (c i) q2 ↔ (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4)))
    (hqq : ¬ G.Adj q1 q2) :
    ∀ a b : Fin 8, G.Adj (![c 0, c 1, c 2, c 3, c 4, c 5, q1, q2] a)
      (![c 0, c 1, c 2, c 3, c 4, c 5, q1, q2] b) ↔ MLK.Adj a b := by
  have hq1' : ∀ i, i < 6 → (G.Adj q1 (c i) ↔ (i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5)) :=
    fun i hi => by rw [SimpleGraph.adj_comm]; exact hq1 i hi
  have hq2' : ∀ i, i < 6 → (G.Adj q2 (c i) ↔ (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4)) :=
    fun i hi => by rw [SimpleGraph.adj_comm]; exact hq2 i hi
  have hqq' : ¬ G.Adj q2 q1 := fun h => hqq h.symm
  intro a b
  fin_cases a <;> fin_cases b <;> simp [hcc, hq1, hq1', hq2, hq2', hqq, hqq', cadj] <;> decide
theorem tblDD {G : SimpleGraph V} (c : ℕ → V) (q1 q2 : V)
    (hcc : ∀ i j, i < 6 → j < 6 → (G.Adj (c i) (c j) ↔ cadj 6 i j))
    (hq1 : ∀ i, i < 6 → (G.Adj (c i) q1 ↔ (i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4)))
    (hq2 : ∀ i, i < 6 → (G.Adj (c i) q2 ↔ (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5)))
    (hqq : ¬ G.Adj q1 q2) :
    ∀ a b : Fin 8, G.Adj (![c 0, c 1, c 2, c 3, c 4, c 5, q1, q2] a)
      (![c 0, c 1, c 2, c 3, c 4, c 5, q1, q2] b) ↔ MDD.Adj a b := by
  have hq1' : ∀ i, i < 6 → (G.Adj q1 (c i) ↔ (i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4)) :=
    fun i hi => by rw [SimpleGraph.adj_comm]; exact hq1 i hi
  have hq2' : ∀ i, i < 6 → (G.Adj q2 (c i) ↔ (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5)) :=
    fun i hi => by rw [SimpleGraph.adj_comm]; exact hq2 i hi
  have hqq' : ¬ G.Adj q2 q1 := fun h => hqq h.symm
  intro a b
  fin_cases a <;> fin_cases b <;> simp [hcc, hq1, hq1', hq2, hq2', hqq, hqq', cadj] <;> decide
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem prismR {H : SimpleGraph V} (hLP : ¬ ContainsLongPrism H) {r : ℕ → V} {ℓ : ℕ}
    (hr : IP H r ℓ) (hℓ : 4 ≤ ℓ) {z1 z2 : V} (hz1 : ∀ t, t ≤ ℓ → z1 ≠ r t)
    (hz2 : ∀ t, t ≤ ℓ → z2 ≠ r t) (hz12 : z1 ≠ z2)
    (h1 : ∀ t, 0 < t → t < ℓ → (H.Adj z1 (r t) ↔ t = 1))
    (h2 : ∀ t, 0 < t → t < ℓ → (H.Adj z2 (r t) ↔ t = ℓ - 1))
    (h1a : H.Adj z1 (r 0)) (h1b : H.Adj z1 (r ℓ)) (h2a : H.Adj (r 0) z2) (h2b : H.Adj (r ℓ) z2)
    (hn12 : ¬ H.Adj z1 z2) : False := by
  have hri := hr.inj
  have i0 : IP H (fun t => r (1 + t)) (ℓ - 2) := by
    have h := hr.sub 1 (ℓ - 1) (by omega) (by omega)
    rw [show ℓ - 1 - 1 = ℓ - 2 by omega] at h; exact h
  have i1 : IP H (pair2 z1 (r ℓ)) 1 := ip_pair (hz1 ℓ le_rfl) h1b
  have i2 : IP H (pair2 (r 0) z2) 1 := ip_pair (fun h => hz2 0 (by omega) h.symm) h2a
  have d01 : ∀ s t, s ≤ ℓ - 2 → t ≤ 1 → r (1 + s) ≠ pair2 z1 (r ℓ) t := by
    intro s t hs ht
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
    · exact fun h => hz1 _ (by omega) h.symm
    · exact fun h => by have := hri _ _ (by omega) le_rfl h; omega
  have d02 : ∀ s t, s ≤ ℓ - 2 → t ≤ 1 → r (1 + s) ≠ pair2 (r 0) z2 t := by
    intro s t hs ht
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
    · exact fun h => by have := hri _ _ (by omega) (by omega) h; omega
    · exact fun h => hz2 _ (by omega) h.symm
  have d12 : ∀ s t, s ≤ 1 → t ≤ 1 → pair2 z1 (r ℓ) s ≠ pair2 (r 0) z2 t := by
    intro s t hs ht
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
    · exact hz1 0 (by omega)
    · exact hz12
    · exact fun h => by have := hri _ _ le_rfl (by omega) h; omega
    · exact fun h => hz2 ℓ le_rfl h.symm
  have e01 : ∀ s t, s ≤ ℓ - 2 → t ≤ 1 → (H.Adj (r (1 + s)) (pair2 z1 (r ℓ) t) ↔
      (s = 0 ∧ t = 0) ∨ (s = ℓ - 2 ∧ t = 1)) := by
    intro s t hs ht
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
    · rw [SimpleGraph.adj_comm, h1 _ (by omega) (by omega)]; simp
    · rw [hr.adj _ _ (by omega) le_rfl]; simp; omega
  have e02 : ∀ s t, s ≤ ℓ - 2 → t ≤ 1 → (H.Adj (r (1 + s)) (pair2 (r 0) z2 t) ↔
      (s = 0 ∧ t = 0) ∨ (s = ℓ - 2 ∧ t = 1)) := by
    intro s t hs ht
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
    · rw [hr.adj _ _ (by omega) (by omega)]; simp
    · rw [SimpleGraph.adj_comm, h2 _ (by omega) (by omega)]; simp; omega
  have e12 : ∀ s t, s ≤ 1 → t ≤ 1 → (H.Adj (pair2 z1 (r ℓ) s) (pair2 (r 0) z2 t) ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) := by
    intro s t hs ht
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp only [pair2_zero, pair2_one]
    · exact iff_of_true h1a (by simp)
    · exact iff_of_false hn12 (by simp)
    · refine iff_of_false ?_ (by simp)
      rw [hr.adj _ _ le_rfl (by omega)]; omega
    · exact iff_of_true h2b (by simp)
  have := prism3 hLP i0 i1 i2 (by omega) le_rfl le_rfl d01 d02 d12 e01 e02 e12
  omega
theorem compl_of {G : SimpleGraph V} {u v : V} (h : u ≠ v) (h' : ¬ G.Adj u v) : Gᶜ.Adj u v :=
  (gadj_iff h).mpr h'
theorem six [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : F6 G) {c : ℕ → V}
    (hc : IHole G c 6) {X : Finset V} (hcX : ∀ t, t < 6 → c t ∉ X) (h0 : XC G X (c 0))
    (h3 : XC G X (c 3)) {r : ℕ → V} {ℓ : ℕ} (hr : IP Gᶜ r ℓ) (hr0 : r 0 = c 1) (hrl : r ℓ = c 2)
    (hrX : ∀ t, 0 < t → t < ℓ → r t ∈ X)
    (hmin : ∀ (ℓ' : ℕ) (r' : ℕ → V), IP Gᶜ r' ℓ' →
      ((r' 0 = c 1 ∧ r' ℓ' = c 2) ∨ (r' 0 = c 4 ∧ r' ℓ' = c 5)) →
      (∀ t, 0 < t → t < ℓ' → r' t ∈ X) → ℓ ≤ ℓ') : False := by
  have hB : IsBerge G := hG.1.1.1
  have hLPc : ¬ ContainsLongPrism Gᶜ := hG.1.2.2
  have hAK : ¬ AppearsK4 G := hG.1.1.2.1
  have hDD : ¬ ContainsDoubleDiamond G := hG.2
  have cA : ∀ i j, i < 6 → j < 6 → (G.Adj (c i) (c j) ↔ cadj 6 i j) :=
    fun i j hi hj => hc.adj' hi hj
  have cY : ∀ i j, i < 6 → j < 6 → cadj 6 i j → G.Adj (c i) (c j) :=
    fun i j hi hj h => (cA i j hi hj).mpr h
  have cN : ∀ i j, i < 6 → j < 6 → ¬ cadj 6 i j → ¬ G.Adj (c i) (c j) :=
    fun i j hi hj h h' => h ((cA i j hi hj).mp h')
  have cne : ∀ i j, i < 6 → j < 6 → i ≠ j → c i ≠ c j :=
    fun i j hi hj hij h => hij (hc.inj _ _ hi hj h)
  have rne : ∀ s t, s ≤ ℓ → t ≤ ℓ → s ≠ t → r s ≠ r t :=
    fun s t hs ht hst h => hst (hr.inj _ _ hs ht h)
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl; exact cne 1 2 (by omega) (by omega) (by omega) (hr0.symm.trans hrl)
  have hℓ1 : ℓ ≠ 1 := by
    rintro rfl
    have := (hr.adj 0 1 (by omega) le_rfl).mpr (Or.inl rfl)
    rw [hr0, hrl] at this
    exact ((gadj_iff (cne 1 2 (by omega) (by omega) (by omega))).mp this)
      (cY 1 2 (by omega) (by omega) (by unfold cadj; omega))
  have off : ∀ i, i < 6 → i ≠ 1 → i ≠ 2 → ∀ t, t ≤ ℓ → c i ≠ r t := by
    intro i hi h1 h2 t ht he
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rw [hr0] at he; exact cne i 1 hi (by omega) h1 he
    · rcases Nat.lt_or_ge t ℓ with htl | htl
      · exact hcX i hi (he ▸ hrX t ht0 htl)
      · rw [show t = ℓ by omega, hrl] at he; exact cne i 2 hi (by omega) h2 he
  have hodd : Odd ℓ := by
    have := closeC hB hr (by omega) (x := c 0) (y := c 3) (cne 0 3 (by omega) (by omega) (by omega))
      (cN 0 3 (by omega) (by omega) (by unfold cadj; omega))
      (fun t ht h => off 0 (by omega) (by omega) (by omega) t ht h.symm)
      (fun t ht h => off 3 (by omega) (by omega) (by omega) t ht h.symm)
      (by rw [hr0]; exact cN 1 3 (by omega) (by omega) (by unfold cadj; omega))
      (by rw [hrl]; exact cN 2 0 (by omega) (by omega) (by unfold cadj; omega))
      (fun t ht => by
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · rw [hr0]; exact cY 1 0 (by omega) (by omega) (by unfold cadj; omega)
        · exact (h0.2 _ (hrX t ht0 ht)).symm)
      (fun t ht0 ht => by
        rcases Nat.lt_or_ge t ℓ with htl | htl
        · exact (h3.2 _ (hrX t ht0 htl)).symm
        · rw [show t = ℓ by omega, hrl]; exact cY 2 3 (by omega) (by omega) (by unfold cadj; omega))
    rcases Nat.even_or_odd ℓ with he | he
    · exfalso; rw [Nat.even_iff] at he this; omega
    · exact he
  have hℓ3 : 3 ≤ ℓ := by rcases hodd with ⟨k, hk⟩; omega
  have ex : ∀ i, i = 4 ∨ i = 5 → ∃ t, 0 < t ∧ t < ℓ ∧ ¬ G.Adj (c i) (r t) := by
    intro i hi
    by_contra hno
    push Not at hno
    refine apexC hB hr (by omega) hodd (c i) (fun t ht => off i (by omega) (by omega) (by omega) t ht)
      (by rw [hr0]; exact cN i 1 (by omega) (by omega) (by unfold cadj; omega))
      (by rw [hrl]; exact cN i 2 (by omega) (by omega) (by unfold cadj; omega)) hno
  classical
  let P : ℕ → Prop := fun d => ∃ i j, 0 < i ∧ i < ℓ ∧ 0 < j ∧ j < ℓ ∧ ¬ G.Adj (c 4) (r i) ∧
    ¬ G.Adj (c 5) (r j) ∧ (i + d = j ∨ j + d = i)
  have hP : ∃ d, P d := by
    obtain ⟨i, hi0, hil, hi⟩ := ex 4 (Or.inl rfl)
    obtain ⟨j, hj0, hjl, hj⟩ := ex 5 (Or.inr rfl)
    rcases le_total i j with h | h
    · exact ⟨j - i, i, j, hi0, hil, hj0, hjl, hi, hj, Or.inl (by omega)⟩
    · exact ⟨i - j, i, j, hi0, hil, hj0, hjl, hi, hj, Or.inr (by omega)⟩
  obtain ⟨i, j, hi0, hil, hj0, hjl, hi4, hj5, hd⟩ := Nat.find_spec hP
  set d := Nat.find hP with hddef
  have hm : ∀ i' j', 0 < i' → i' < ℓ → 0 < j' → j' < ℓ → ¬ G.Adj (c 4) (r i') →
      ¬ G.Adj (c 5) (r j') → ∀ d', (i' + d' = j' ∨ j' + d' = i') → d ≤ d' := by
    intro i' j' a1 a2 a3 a4 a5 a6 d' h
    by_contra hlt
    exact Nat.find_min hP (by omega) ⟨i', j', a1, a2, a3, a4, a5, a6, h⟩
  have c4c5 : G.Adj (c 4) (c 5) := cY 4 5 (by omega) (by omega) (by unfold cadj; omega)
  have o4 := off 4 (by omega) (by omega) (by omega)
  have o5 := off 5 (by omega) (by omega) (by omega)
  have ne45 := cne 4 5 (by omega) (by omega) (by omega)
  have nadjC : ¬ Gᶜ.Adj (c 4) (c 5) := fun h => ((gadj_iff ne45).mp h) c4c5
  have hd2 : ℓ ≤ d + 2 := by
    rcases hd with hd | hd
    · have hs := shortcut hr (x := c 4) (y := c 5) (fun t ht => o4 t ht) (fun t ht => o5 t ht) ne45
        nadjC (i := i) (j := j) (by omega) (by omega) (compl_of (o4 i (by omega)) hi4)
        (fun t h1 h2 h => by
          have := hm t j (by omega) (by omega) hj0 hjl ((gadj_iff (o4 t (by omega))).mp h) hj5
            (j - t) (Or.inl (by omega))
          omega)
        (compl_of (o5 j (by omega)) hj5)
        (fun t h1 h2 h => by
          have := hm i t hi0 hil (by omega) (by omega) hi4 ((gadj_iff (o5 t (by omega))).mp h)
            (t - i) (Or.inl (by omega))
          omega)
      have := hmin _ _ hs (Or.inr ⟨by simp, by
        simp only [cons_succ]; rw [app_gt (by omega)]⟩) (fun t h1 h2 => by
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          rw [cons_succ, app_le (by omega)]
          exact hrX _ (by omega) (by omega))
      omega
    · have hr' := hr.rev
      have hs := shortcut hr' (x := c 4) (y := c 5) (fun t ht => o4 _ (by omega))
        (fun t ht => o5 _ (by omega)) ne45 nadjC (i := ℓ - i) (j := ℓ - j) (by omega) (by omega)
        (by rw [show ℓ - (ℓ - i) = i by omega]; exact compl_of (o4 i (by omega)) hi4)
        (fun t h1 h2 h => by
          have := hm (ℓ - t) j (by omega) (by omega) hj0 hjl
            ((gadj_iff (o4 _ (by omega))).mp h) hj5 (ℓ - t - j) (Or.inr (by omega))
          omega)
        (by rw [show ℓ - (ℓ - j) = j by omega]; exact compl_of (o5 j (by omega)) hj5)
        (fun t h1 h2 h => by
          have := hm i (ℓ - t) hi0 hil (by omega) (by omega) hi4
            ((gadj_iff (o5 _ (by omega))).mp h) (i - (ℓ - t)) (Or.inr (by omega))
          omega)
      have := hmin _ _ hs (Or.inr ⟨by simp, by
        simp only [cons_succ]; rw [app_gt (by omega)]⟩) (fun t h1 h2 => by
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          rw [cons_succ, app_le (by omega)]
          exact hrX _ (by omega) (by omega))
      omega
  have key : (i = 1 ∧ j = ℓ - 1) ∨ (i = ℓ - 1 ∧ j = 1) := by omega
  have N4 : ∀ t, 0 < t → t < ℓ → ¬ G.Adj (c 4) (r t) → t = i := by
    intro t h1 h2 h
    have := hm t j h1 h2 hj0 hjl h hj5
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := this (ℓ - 1 - t) (Or.inl (by omega)); omega
    · have := this (t - 1) (Or.inr (by omega)); omega
  have N5 : ∀ t, 0 < t → t < ℓ → ¬ G.Adj (c 5) (r t) → t = j := by
    intro t h1 h2 h
    have := hm i t hi0 hil h1 h2 hi4 h
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := this (t - 1) (Or.inl (by omega)); omega
    · have := this (ℓ - 1 - t) (Or.inr (by omega)); omega
  have A4 : ∀ t, 0 < t → t < ℓ → (Gᶜ.Adj (c 4) (r t) ↔ t = i) := by
    intro t h1 h2
    rw [gadj_iff (o4 t (by omega))]
    exact ⟨N4 t h1 h2, fun h => h ▸ hi4⟩
  have A5 : ∀ t, 0 < t → t < ℓ → (Gᶜ.Adj (c 5) (r t) ↔ t = j) := by
    intro t h1 h2
    rw [gadj_iff (o5 t (by omega))]
    exact ⟨N5 t h1 h2, fun h => h ▸ hj5⟩
  have cC : ∀ a b, a < 6 → b < 6 → a ≠ b → ¬ cadj 6 a b → Gᶜ.Adj (c a) (c b) :=
    fun a b ha hb hab h => compl_of (cne a b ha hb hab) (cN a b ha hb h)
  rcases Nat.lt_or_ge ℓ 4 with hl4 | hl4
  · 
    have hℓ' : ℓ = 3 := by omega
    subst hℓ'
    have q1X := hrX 1 (by omega) (by omega)
    have q2X := hrX 2 (by omega) (by omega)
    have qc : ∀ a, a < 6 → ∀ t, 0 < t → t < 3 → c a ≠ r t :=
      fun a ha t h1 h2 h => hcX a ha (h ▸ hrX t h1 h2)
    have rG : ∀ s t, s ≤ 3 → t ≤ 3 → s ≠ t → ¬ (s + 1 = t ∨ t + 1 = s) → G.Adj (r s) (r t) := by
      intro s t hs ht hst hn
      by_contra h
      exact hn ((hr.adj s t hs ht).mp (compl_of (rne s t hs ht hst) h))
    have rN : ∀ s t, s ≤ 3 → t ≤ 3 → (s + 1 = t ∨ t + 1 = s) → ¬ G.Adj (r s) (r t) := by
      intro s t hs ht hst h
      exact ((gadj_iff (rne s t hs ht (by omega))).mp ((hr.adj s t hs ht).mpr hst)) h
    have hqq : ¬ G.Adj (r 1) (r 2) := rN 1 2 (by omega) (by omega) (Or.inl rfl)
    have c0q : ∀ t, 0 < t → t < 3 → G.Adj (c 0) (r t) := fun t h1 h2 => h0.2 _ (hrX t h1 h2)
    have c3q : ∀ t, 0 < t → t < 3 → G.Adj (c 3) (r t) := fun t h1 h2 => h3.2 _ (hrX t h1 h2)
    have c1q1 : ¬ G.Adj (c 1) (r 1) := by rw [← hr0]; exact rN 0 1 (by omega) (by omega) (Or.inl rfl)
    have c1q2 : G.Adj (c 1) (r 2) := by rw [← hr0]; exact rG 0 2 (by omega) (by omega) (by omega) (by omega)
    have c2q1 : G.Adj (c 2) (r 1) := by rw [← hrl]; exact rG 3 1 (by omega) (by omega) (by omega) (by omega)
    have c2q2 : ¬ G.Adj (c 2) (r 2) := by rw [← hrl]; exact rN 3 2 (by omega) (by omega) (Or.inr rfl)
    have g4 : ∀ t, 0 < t → t < 3 → (G.Adj (c 4) (r t) ↔ t ≠ i) := by
      intro t h1 h2
      constructor
      · rintro h rfl; exact hi4 h
      · intro h; by_contra h'; exact h (N4 t h1 h2 h')
    have g5 : ∀ t, 0 < t → t < 3 → (G.Adj (c 5) (r t) ↔ t ≠ j) := by
      intro t h1 h2
      constructor
      · rintro h rfl; exact hj5 h
      · intro h; by_contra h'; exact h (N5 t h1 h2 h')
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply hAK
      refine appearsK4_of_LK _ (tblLK c (r 1) (r 2) cA (fun a ha => ?_) (fun a ha => ?_) hqq)
      · interval_cases a
        · simp [c0q 1 (by omega) (by omega)]
        · simp [c1q1]
        · simp [c2q1]
        · simp [c3q 1 (by omega) (by omega)]
        · simp [(g4 1 (by omega) (by omega))]
        · simp [(g5 1 (by omega) (by omega))]
      · interval_cases a
        · simp [c0q 2 (by omega) (by omega)]
        · simp [c1q2]
        · simp [c2q2]
        · simp [c3q 2 (by omega) (by omega)]
        · simp [(g4 2 (by omega) (by omega))]
        · simp [(g5 2 (by omega) (by omega))]
    · apply hDD
      refine dd_of_DD _ (tblDD c (r 1) (r 2) cA (fun a ha => ?_) (fun a ha => ?_) hqq)
      · interval_cases a
        · simp [c0q 1 (by omega) (by omega)]
        · simp [c1q1]
        · simp [c2q1]
        · simp [c3q 1 (by omega) (by omega)]
        · simp [(g4 1 (by omega) (by omega))]
        · simp [(g5 1 (by omega) (by omega))]
      · interval_cases a
        · simp [c0q 2 (by omega) (by omega)]
        · simp [c1q2]
        · simp [c2q2]
        · simp [c3q 2 (by omega) (by omega)]
        · simp [(g4 2 (by omega) (by omega))]
        · simp [(g5 2 (by omega) (by omega))]
  · 
    rcases key with ⟨rfl, rfl⟩ | ⟨hi', hj'⟩
    · refine prismR hLPc hr hl4 (z1 := c 4) (z2 := c 5) o4 o5 ne45 A4 A5 ?_ ?_ ?_ ?_ nadjC
      · rw [hr0]; exact cC 4 1 (by omega) (by omega) (by omega) (by unfold cadj; omega)
      · rw [hrl]; exact cC 4 2 (by omega) (by omega) (by omega) (by unfold cadj; omega)
      · rw [hr0]; exact cC 1 5 (by omega) (by omega) (by omega) (by unfold cadj; omega)
      · rw [hrl]; exact cC 2 5 (by omega) (by omega) (by omega) (by unfold cadj; omega)
    · subst hi' hj'
      refine prismR hLPc hr hl4 (z1 := c 5) (z2 := c 4) o5 o4 (Ne.symm ne45) A5 A4 ?_ ?_ ?_ ?_
        (fun h => nadjC h.symm)
      · rw [hr0]; exact cC 5 1 (by omega) (by omega) (by omega) (by unfold cadj; omega)
      · rw [hrl]; exact cC 5 2 (by omega) (by omega) (by omega) (by unfold cadj; omega)
      · rw [hr0]; exact cC 1 4 (by omega) (by omega) (by omega) (by unfold cadj; omega)
      · rw [hrl]; exact cC 2 4 (by omega) (by omega) (by omega) (by unfold cadj; omega)
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem core155 [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : F6 G) {c : ℕ → V} {m : ℕ}
    (hc : IHole G c m) {X : Finset V} (hX : AC G X) (hcX : ∀ t, t < m → c t ∉ X) {k : ℕ}
    (hk2 : 2 ≤ k) (hkm : k + 2 ≤ m) (h0 : XC G X (c 0)) (hk : XC G X (c k))
    (hint : ∀ t, 0 < t → t < k → ¬ XC G X (c t)) : Even k := by
  have hB : IsBerge G := hG.1.1.1
  have hLP : ¬ ContainsLongPrism G := hG.1.2.1
  have hmev : Even m := hc.even hB.1
  rw [Nat.even_iff] at hmev
  by_contra hev
  have hodd : Odd k := Nat.not_even_iff_odd.mp hev
  have hpk : IP G c k := holeSeg0 hc hkm
  have hno : ∀ (p : ℕ → V) (L : ℕ), (∀ t, 0 < t → t < L → ¬ XC G X (p t)) → 2 ≤ L →
      ¬ ∃ i, i < L ∧ XC G X (p i) ∧ XC G X (p (i + 1)) := by
    rintro p L h hL ⟨i, hi, h1, h2⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact h 1 (by omega) (by omega) h2
    · exact h i hi0 hi h1
  have hk3 : k = 3 := by
    by_contra hne
    have hk5 : 5 ≤ k := by rcases hodd with ⟨a, ha⟩; omega
    exact l136 hB hLP hX hpk hodd hk5 (fun t ht => hcX t (by omega)) h0 hk (hno c k hint (by omega))
  subst hk3
  have nbr : ∀ v, XC G X v → G.Adj v (c 1) ∨ G.Adj v (c 2) := by
    intro v hv
    obtain ⟨t, h1, h2, ht⟩ := corollary_2_1 hB hX hpk hodd (fun t ht => hcX t (by omega)) h0 hk
      (hno c 3 hint (by omega)) hv
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · exact Or.inl ht
    · exact Or.inr ht
  have notXC : ∀ j, 4 ≤ j → j < m → ¬ XC G X (c j) := by
    intro j h1 h2 hj
    rcases nbr _ hj with h | h
    · rw [hc.adj' (by omega) (by omega)] at h; unfold cadj at h; omega
    · rw [hc.adj' (by omega) (by omega)] at h; unfold cadj at h; omega
  have hm6 : m = 6 := by
    by_contra hne
    have hm8 : 8 ≤ m := by omega
    have hp' := holeSeg hc (a := 3) (L := m - 3) (by omega) (by omega)
    refine l136 hB hLP hX hp' (by rw [Nat.odd_iff]; omega) (by omega)
      (fun t ht => hcX _ (Nat.mod_lt _ (by omega))) ?_ ?_ (hno _ _ (fun t h1 h2 => ?_) (by omega))
    · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; exact hk
    · rw [show 3 + (m - 3) = m by omega, Nat.mod_self]; exact h0
    · rw [Nat.mod_eq_of_lt (by omega)]; exact notXC _ (by omega) (by omega)
  subst hm6
  have nc : ∀ v, v ∉ X → ¬ XC G X v → ∃ x ∈ X, ¬ G.Adj v x := by
    intro v hv h
    by_contra hh
    push Not at hh
    exact h ⟨hv, hh⟩
  obtain ⟨x1, hx1, hn1⟩ := nc (c 1) (hcX 1 (by omega)) (hint 1 (by omega) (by omega))
  obtain ⟨x2, hx2, hn2⟩ := nc (c 2) (hcX 2 (by omega)) (hint 2 (by omega) (by omega))
  let T : Finset V := insert (c 1) (insert (c 2) X)
  have hreach : (Hgraph Gᶜ T).Reachable (c 1) (c 2) := by
    have e1 : (Hgraph Gᶜ T).Adj (c 1) x1 :=
      ⟨compl_of (fun h => hcX 1 (by omega) (by rw [h]; exact hx1)) hn1, by simp [T], by simp [T, hx1]⟩
    have e2 : (Hgraph Gᶜ T).Adj x2 (c 2) :=
      ⟨compl_of (fun h => hcX 2 (by omega) (by rw [← h]; exact hx2)) (fun h => hn2 h.symm),
        by simp [T, hx2], by simp [T]⟩
    have hm : (Hgraph Gᶜ T).Reachable x1 x2 :=
      reach_mono Gᶜ (fun v hv => by simp [T, hv]) (hX.2 x1 hx1 x2 hx2)
    exact e1.reachable.trans (hm.trans e2.reachable)
  obtain ⟨ℓ0, q0, hq0, hq00, hq0l, hq0T⟩ :=
    exists_induced_path Gᶜ T (by simp [T]) (by simp [T]) hreach
  classical
  let Good : ℕ → Prop := fun ℓ => ∃ r : ℕ → V, IP Gᶜ r ℓ ∧
    ((r 0 = c 1 ∧ r ℓ = c 2) ∨ (r 0 = c 4 ∧ r ℓ = c 5)) ∧ ∀ t, 0 < t → t < ℓ → r t ∈ X
  have hGood : ∃ ℓ, Good ℓ := by
    refine ⟨ℓ0, q0, hq0, Or.inl ⟨hq00, hq0l⟩, fun t h1 h2 => ?_⟩
    have h := hq0T t (by omega)
    simp only [T, Finset.mem_insert] at h
    rcases h with h | h | h
    · rw [← hq00] at h; have := hq0.inj _ _ (by omega) (by omega) h; omega
    · rw [← hq0l] at h; have := hq0.inj _ _ (by omega) le_rfl h; omega
    · exact h
  obtain ⟨r, hr, hends, hrX⟩ := Nat.find_spec hGood
  have hmin : ∀ (ℓ' : ℕ) (r' : ℕ → V), IP Gᶜ r' ℓ' →
      ((r' 0 = c 1 ∧ r' ℓ' = c 2) ∨ (r' 0 = c 4 ∧ r' ℓ' = c 5)) →
      (∀ t, 0 < t → t < ℓ' → r' t ∈ X) → Nat.find hGood ≤ ℓ' :=
    fun ℓ' r' h1 h2 h3 => Nat.find_min' hGood ⟨r', h1, h2, h3⟩
  rcases hends with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · exact six hG hc (fun t ht => hcX t ht) h0 hk hr e0 e1 hrX hmin
  · have hc' := rotH hc (i := 3) (by omega)
    refine six hG hc' (fun t ht => hcX _ (by unfold rotI; split_ifs <;> omega)) ?_ ?_ hr ?_ ?_ hrX ?_
    · simpa [rotI] using hk
    · simpa [rotI] using h0
    · simpa [rotI] using e0
    · simpa [rotI] using e1
    · intro ℓ' r' h1 h2 h3
      refine hmin ℓ' r' h1 ?_ h3
      simp only [rotI] at h2
      norm_num at h2
      tauto
end SPGT.S17
set_option autoImplicit false
open StrongPerfectGraph.Main SPGT SPGT.RR SPGT.S17
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : SPGT.F6 G)
    (C : List V) (hC : IsHole G C) (X : Set V) (hX : IsConnectedSet Gᶜ X)
    (hCX : ∀ v ∈ C, v ∉ X) (i k : ℕ) (hi : i < C.length) (hk2 : 2 ≤ k) (hkC : k + 2 ≤ C.length)
    (hends : ∀ v, (SPGT.cyc C i 0 = some v ∨ SPGT.cyc C i k = some v) → IsCompleteTo G v X)
    (hint : ∀ t v, 0 < t → t < k → SPGT.cyc C i t = some v → ¬ IsCompleteTo G v X) :
    Even k := by
  classical
  set m := C.length with hm
  have hc0 := IHole_of_isHole hC C[i]
  set c0 : ℕ → V := fun t => C.getD t C[i] with hc0def
  have hc := rotH hc0 (i := i) hi
  set c : ℕ → V := fun t => c0 (rotI m i t) with hcdef
  have hcyc : ∀ t, t < m → SPGT.cyc C i t = some (c t) := by
    intro t ht
    unfold SPGT.cyc
    rw [← hm, getElem?_getD_of_lt C[i] (Nat.mod_lt _ (by omega))]
    simp only [c, c0, rotI]
    congr 2
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcC : ∀ t, t < m → c t ∈ C := by
    intro t ht
    have := hcyc t ht
    unfold SPGT.cyc at this
    exact List.mem_of_getElem? this
  let Xf : Finset V := Finset.univ.filter (· ∈ X)
  have hXf : ∀ v, v ∈ Xf ↔ v ∈ X := fun v => by simp [Xf]
  have hcX : ∀ t, t < m → c t ∉ Xf := fun t ht h => hCX _ (hcC t ht) ((hXf _).mp h)
  have hXC : ∀ t, t < m → (XC G Xf (c t) ↔ IsCompleteTo G (c t) X) := by
    intro t ht
    unfold XC IsCompleteTo
    constructor
    · rintro ⟨-, h⟩ x hx; exact h x ((hXf x).mpr hx)
    · intro h; exact ⟨hcX t ht, fun x hx => h x ((hXf x).mp hx)⟩
  have hne : Xf.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hint 1 (c 1) (by omega) (by omega) (hcyc 1 (by omega))
    intro x hx
    have : x ∈ Xf := (hXf x).mpr hx
    rw [h] at this; simp at this
  have hAC : AC G Xf := ⟨hne, reach_of_isConn hXf hX⟩
  refine core155 hG hc hAC hcX hk2 (by omega) ((hXC 0 (by omega)).mpr ?_) ((hXC k (by omega)).mpr ?_)
    (fun t h1 h2 h => hint t (c t) h1 h2 (hcyc t (by omega)) ((hXC t (by omega)).mp h))
  · exact hends _ (Or.inl (hcyc 0 (by omega)))
  · exact hends _ (Or.inr (hcyc k (by omega)))
