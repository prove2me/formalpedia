-- Prove2me | solution 1 for SignFreeOracle.Separation.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:55:20.885412+00:00
-- url     : https://prove2.me/submissions/7771e15c-f712-4e50-b782-349d9876bd79

import Definitions.hex_77.hex_cf.Def_SignFreeOracle_Separation_Graph
import Theorems.hex_c9.hex_54.Thm_SignFreeOracle_Separation_lemma_2_6

set_option autoImplicit false

namespace SignFreeOracle.Separation.SPECB

open SignFreeOracle.Separation

variable {V : Type} [DecidableEq V]

/-- degree sum of the induced subgraph on W -/
def degSum (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) : ℕ :=
  ∑ v ∈ W, (W.filter (G.Adj v)).card

theorem step_bound (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (W W' : Finset V)
    (h : ClosureStep G r W W') :
    W ⊆ W' ∧ W'.card + 1 ≤ W.card + r ∧
      2 * W'.card + degSum G W + 2 ≤ degSum G W' + 2 * W.card := by
  obtain ⟨a, b, ins, ha, hb, hab, hlen1, hlenr, hnd, hch, hout, rfl⟩ := h
  set I := ins.toFinset with hI
  have hdisj : Disjoint W I := by
    rw [Finset.disjoint_left]
    intro x hx hxI
    exact hout x (List.mem_toFinset.mp hxI) hx
  have hndins : ins.Nodup := by
    have := (List.nodup_cons.mp hnd).2
    exact (List.nodup_append.mp this).1
  have hIcard : I.card = ins.length := List.toFinset_card_of_nodup hndins
  have hcard : (W ∪ I).card = W.card + ins.length := by
    rw [Finset.card_union_of_disjoint hdisj, hIcard]
  refine ⟨Finset.subset_union_left, by omega, ?_⟩
  -- degree sum
  have hsplit : degSum G (W ∪ I) = ∑ v ∈ W, ((W ∪ I).filter (G.Adj v)).card +
      ∑ v ∈ I, ((W ∪ I).filter (G.Adj v)).card := by
    unfold degSum; rw [Finset.sum_union hdisj]
  have hW : ∑ v ∈ W, ((W ∪ I).filter (G.Adj v)).card =
      degSum G W + ∑ v ∈ W, (I.filter (G.Adj v)).card := by
    unfold degSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]
  -- the endpoints a, b each see an interior vertex
  obtain ⟨x, xs, hx⟩ : ∃ x xs, ins = x :: xs := by
    cases ins with
    | nil => simp at hlen1
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hL : (a :: (ins ++ [b])).length = ins.length + 2 := by simp
  have hchI := List.isChain_iff_getElem.mp hch
  have hA1 : 1 ≤ (I.filter (G.Adj a)).card := by
      apply Finset.card_pos.mpr
      refine ⟨x, ?_⟩
      simp only [Finset.mem_filter, hI, List.mem_toFinset, hx, List.mem_cons, true_or, true_and]
      have := hchI 0 (by simp)
      simpa [hx] using this
  have hB1 : 1 ≤ (I.filter (G.Adj b)).card := by
      apply Finset.card_pos.mpr
      refine ⟨ins.getLast (by simp [hx]), ?_⟩
      simp only [Finset.mem_filter, hI, List.mem_toFinset]
      refine ⟨List.getLast_mem _, ?_⟩
      have hc2 : List.IsChain G.Adj ((a :: ins) ++ [b]) := by simpa using hch
      have := (List.isChain_append.mp hc2).2.2 (ins.getLast (by simp [hx])) (by
        rw [List.getLast?_eq_some_getLast (by simp)]
        simp [List.getLast_cons (by simp [hx] : ins ≠ [])]) b (by simp)
      exact this.symm
  have hsumW : 2 ≤ ∑ v ∈ W, (I.filter (G.Adj v)).card := by
    have hsub : ({a, b} : Finset V) ⊆ W := by
      intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
    calc 2 ≤ (I.filter (G.Adj a)).card + (I.filter (G.Adj b)).card := by
          omega
      _ = ∑ v ∈ {a, b}, (I.filter (G.Adj v)).card := by rw [Finset.sum_pair hab]
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  -- interior vertices have two neighbours
  have hint : ∀ v ∈ I, 2 ≤ ((W ∪ I).filter (G.Adj v)).card := by
    intro v hv
    have hvins : v ∈ ins := List.mem_toFinset.mp hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvins
    set L := a :: (ins ++ [b]) with hLdef
    have hLlen : L.length = ins.length + 2 := hL
    have hLj : L[j + 1]'(by omega) = ins[j] := by
      simp only [hLdef, List.getElem_cons_succ]
      rw [List.getElem_append_left hj]
    have hmemL : ∀ i (hi : i < L.length), L[i] ∈ W ∪ I := by
      intro i hi
      have : L[i] ∈ L := List.getElem_mem hi
      simp only [hLdef, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
      rcases this with h | h | h
      · rw [h]; exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
      · rw [h]; exact Finset.mem_union_left _ hb
    have h1 := hchI j (by omega)
    have h2 := hchI (j + 1) (by omega)
    rw [hLj] at h1 h2
    have hne : L[j]'(by omega) ≠ L[j + 2]'(by omega) := by
      intro h
      have := (List.Nodup.getElem_inj_iff hnd).mp h
      omega
    calc 2 = ({L[j]'(by omega), L[j + 2]'(by omega)} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ _ := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hmemL _ _, h1.symm⟩
        · exact Finset.mem_filter.mpr ⟨hmemL _ _, h2⟩
  have hsumI : 2 * I.card ≤ ∑ v ∈ I, ((W ∪ I).filter (G.Adj v)).card := by
    calc 2 * I.card = ∑ v ∈ I, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hint
  rw [hsplit, hW, hcard]
  rw [hIcard] at hsumI
  omega


theorem chain_bound (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    ∀ (steps : List (Finset V)) (U : Finset V), (U :: steps).IsChain (ClosureStep G r) →
      U ⊆ (U :: steps).getLast (List.cons_ne_nil _ _) ∧
      ((U :: steps).getLast (List.cons_ne_nil _ _)).card + steps.length ≤
        U.card + steps.length * r ∧
      2 * ((U :: steps).getLast (List.cons_ne_nil _ _)).card + degSum G U + 2 * steps.length ≤
        degSum G ((U :: steps).getLast (List.cons_ne_nil _ _)) + 2 * U.card := by
  intro steps
  induction steps with
  | nil => intro U _; simp; omega
  | cons W rest ih =>
    intro U h
    rw [List.isChain_cons_cons] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨s1, s2, s3⟩ := step_bound G r U W h1
    obtain ⟨i1, i2, i3⟩ := ih W h2
    rw [List.getLast_cons_cons]
    simp only [List.length_cons]
    refine ⟨s1.trans i1, ?_, ?_⟩
    · nlinarith
    · omega

/-- extract a segment leaving W -/
theorem split_first (W : Finset V) : ∀ l : List V, (∃ z ∈ l, z ∈ W) →
    ∃ ins b rest, l = ins ++ b :: rest ∧ b ∈ W ∧ ∀ v ∈ ins, v ∉ W := by
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    intro hz
    by_cases hy : y ∈ W
    · exact ⟨[], y, l, by simp, hy, by simp⟩
    · obtain ⟨z, hz1, hz2⟩ := hz
      have hzl : z ∈ l := by
        rcases List.mem_cons.mp hz1 with rfl | h
        · exact absurd hz2 hy
        · exact h
      obtain ⟨ins, b, rest, rfl, hb, hins⟩ := ih ⟨z, hzl, hz2⟩
      refine ⟨y :: ins, b, rest, by simp, hb, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact hy
      · exact hins v h

theorem segment (W : Finset V) : ∀ (l : List V) (x : V), x ∈ W → (x :: l).Nodup →
    (∃ y ∈ l, y ∉ W) → (∀ y ∈ l.getLast?, y ∈ W) →
    ∃ a b ins, a ∈ W ∧ b ∈ W ∧ a ≠ b ∧ 1 ≤ ins.length ∧ (∀ v ∈ ins, v ∉ W) ∧
      (a :: (ins ++ [b])) <:+: (x :: l) := by
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    intro x hx hnd hbad hlast
    by_cases hy : y ∈ W
    · have hbad' : ∃ z ∈ l, z ∉ W := by
        obtain ⟨z, hz1, hz2⟩ := hbad
        rcases List.mem_cons.mp hz1 with rfl | h
        · exact absurd hy hz2
        · exact ⟨z, h, hz2⟩
      have hl : l ≠ [] := by rintro rfl; simp at hbad'
      have hlast' : ∀ z ∈ l.getLast?, z ∈ W := by
        intro z hz
        apply hlast
        rw [List.getLast?_cons, hz]; rfl
      obtain ⟨a, b, ins, ha, hb, hab, h1, hout, hinf⟩ :=
        ih y hy (List.nodup_cons.mp hnd).2 hbad' hlast'
      exact ⟨a, b, ins, ha, hb, hab, h1, hout, hinf.trans (List.infix_cons (List.infix_refl _))⟩
    · have hex : ∃ z ∈ y :: l, z ∈ W := by
        have hne : (y :: l) ≠ [] := by simp
        refine ⟨(y :: l).getLast hne, List.getLast_mem _, hlast _ ?_⟩
        rw [List.getLast?_eq_some_getLast hne]; rfl
      obtain ⟨ins, b, rest, hsplit, hb, hins⟩ := split_first W (y :: l) hex
      have hins_ne : ins ≠ [] := by
        rintro rfl
        simp at hsplit
        exact hy (hsplit.1 ▸ hb)
      refine ⟨x, b, ins, hx, hb, ?_, ?_, hins, ?_⟩
      · rintro rfl
        have : x ∈ y :: l := by rw [hsplit]; simp
        exact (List.nodup_cons.mp hnd).1 this
      · cases ins with
        | nil => exact absurd rfl hins_ne
        | cons _ _ => simp
      · rw [hsplit]
        exact ⟨[], rest, by simp⟩


theorem terminal_pathClosed (G : SimpleGraph V) (r : ℕ) (W : Finset V)
    (hmax : ∀ W', ¬ ClosureStep G r W W') : PathClosed G r (W : Set V) := by
  intro a b ins ha hb hab h1 hr hnd hch v hv
  by_contra hvW
  rw [Finset.mem_coe] at ha hb hvW
  obtain ⟨a', b', ins', ha', hb', hab', h1', hout', hinf⟩ :=
    segment W (ins ++ [b]) a ha hnd ⟨v, by simp [hv], hvW⟩ (by simp [hb])
  have hlen := hinf.length_le
  simp only [List.length_cons, List.length_append, List.length_singleton] at hlen
  exact hmax (W ∪ ins'.toFinset) ⟨a', b', ins', ha', hb', hab', h1', by omega,
    hnd.sublist hinf.sublist, hch.infix hinf, hout', rfl⟩

theorem degSum_eq (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) :
    (∑ v : {x // x ∈ W}, Nat.card {u : {x // x ∈ W} // (G.comap Subtype.val).Adj v u}) =
      degSum G W := by
  unfold degSum
  rw [← Finset.sum_coe_sort W]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact {
    toFun := fun u => ⟨u.1.1, Finset.mem_filter.mpr ⟨u.1.2, u.2⟩⟩
    invFun := fun u => ⟨⟨u.1, (Finset.mem_filter.mp u.2).1⟩, (Finset.mem_filter.mp u.2).2⟩
    left_inv := fun u => rfl
    right_inv := fun u => rfl }



theorem moore_arith (r t c : ℕ) (g : ℝ) (hr : 2 ≤ r) (ht : 1 ≤ t)
    (hg : 4 * r * Real.logb 2 (2 * r * (t : ℝ)) + 4 ≤ g) (hc : g ≤ c) :
    (2 * r * t : ℝ) ≤ (1 + 1 / (r : ℝ)) ^ ((c - 1) / 2) := by
  set L := Real.logb 2 (2 * r * (t : ℝ)) with hL
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hrt : (2 : ℝ) ≤ 2 * r * t := by nlinarith
  have hL1 : 1 ≤ L := by
    rw [hL, show (1 : ℝ) = Real.logb 2 2 by simp]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hrt
  set m := (c - 1) / 2 with hm
  have hc4 : (4 : ℝ) ≤ c := by nlinarith
  have hc4' : 4 ≤ c := by exact_mod_cast hc4
  have h2m : c ≤ 2 * m + 2 := by omega
  have h2m' : (c : ℝ) ≤ 2 * m + 2 := by exact_mod_cast h2m
  have hmL : 2 * r * L + 1 ≤ (m : ℝ) := by nlinarith
  set q := m / r with hq
  have hrpos : 0 < r := by omega
  have hqr : m < (q + 1) * r := by
    rw [hq]; exact (Nat.lt_div_mul_add hrpos).trans_eq (by ring)
  have hqr' : (m : ℝ) < (q + 1) * r := by exact_mod_cast hqr
  have hqL : L ≤ q := by
    have : 2 * L < q + 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    linarith
  have hx1 : (1 : ℝ) ≤ 1 + 1 / r := by
    have : (0 : ℝ) ≤ 1 / r := by positivity
    linarith
  have hxr : (2 : ℝ) ≤ (1 + 1 / (r : ℝ)) ^ r := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / r by
      have : (0 : ℝ) ≤ 1 / r := by positivity
      linarith) r
    have hh : (r : ℝ) * (1 / r) = 1 := by field_simp
    linarith
  have hrq : r * q ≤ m := by rw [hq, mul_comm]; exact Nat.div_mul_le_self m r
  calc (2 * r * t : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    _ ≤ (2 : ℝ) ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hqL
    _ = (2 : ℝ) ^ q := Real.rpow_natCast 2 q
    _ ≤ ((1 + 1 / (r : ℝ)) ^ r) ^ q := pow_le_pow_left₀ (by norm_num) hxr q
    _ = (1 + 1 / (r : ℝ)) ^ (r * q) := (pow_mul _ _ _).symm
    _ ≤ (1 + 1 / (r : ℝ)) ^ m := pow_le_pow_right₀ hx1 hrq

theorem chain_lt (G : SimpleGraph V) [Fintype V] (U : Finset V) (r : ℕ) (g : ℝ) (hU : 1 ≤ U.card) (hr : 2 ≤ r)
    (hg : 4 * r * Real.logb 2 (2 * r * (U.card : ℝ)) + 4 ≤ g)
    (hgir : GirthAtLeast G g) :
    ∀ steps : List (Finset V), (U :: steps).IsChain (ClosureStep G r) →
      steps.length < 2 * U.card := by
  classical
  intro steps hch
  by_contra hcon
  push Not at hcon
  set t := U.card with ht
  have hch' : (U :: steps.take (2 * t)).IsChain (ClosureStep G r) := by
    have := hch.take (2 * t + 1)
    rwa [List.take_succ_cons] at this
  have hlen : (steps.take (2 * t)).length = 2 * t := by
    rw [List.length_take]; omega
  obtain ⟨hUW, hcard, hdeg⟩ := chain_bound G r _ U hch'
  rw [hlen] at hcard hdeg
  set W := (U :: steps.take (2 * t)).getLast (List.cons_ne_nil _ _) with hW
  have hWne : Nonempty {x // x ∈ W} := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    exact ⟨⟨u, hUW hu⟩⟩
  set H : SimpleGraph {x // x ∈ W} := G.comap Subtype.val with hH
  have hgirH : GirthAtLeast H (⌈g⌉₊ : ℕ) := by
    intro v p hp
    let f : H →g G := ⟨Subtype.val, fun h => h⟩
    have hp' : (p.map f).IsCycle := hp.map Subtype.val_injective
    have := hgir _ (p.map f) hp'
    rw [SimpleGraph.Walk.length_map] at this
    exact_mod_cast Nat.ceil_le.mpr this
  have hWcard : Fintype.card {x // x ∈ W} = W.card := Fintype.card_coe W
  have hvpos : (0 : ℝ) < W.card := by
    have : 0 < W.card := by have := Finset.card_le_card hUW; omega
    exact_mod_cast this
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have havg : 2 + 1 / (r : ℝ) ≤ avgDegree H := by
    unfold avgDegree
    rw [hH, ← Nat.cast_sum, degSum_eq G W, hWcard, le_div_iff₀ hvpos]
    have h1 : (2 * W.card + 2 * t : ℝ) ≤ degSum G W := by
      have : 2 * W.card + 2 * t ≤ degSum G W := by omega
      exact_mod_cast this
    have h2 : (W.card : ℝ) ≤ 2 * t * r := by
      have : W.card ≤ 2 * t * r := by nlinarith
      exact_mod_cast this
    have h3 : (1 / (r : ℝ)) * W.card ≤ 2 * t := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]; linarith
    nlinarith
  have hmoore := lemma_2_6 H ⌈g⌉₊ (2 + 1 / (r : ℝ)) hgirH
    (by have : (0 : ℝ) ≤ 1 / r := by positivity
        linarith) havg
  rw [hWcard, show (2 + 1 / (r : ℝ) - 1) = 1 + 1 / (r : ℝ) by ring] at hmoore
  have harith := moore_arith r t ⌈g⌉₊ g hr hU hg (Nat.le_ceil g)
  have hlt : (W.card : ℝ) < 2 * r * t := by
    have : W.card + t ≤ 2 * r * t := by nlinarith
    have : (W.card : ℝ) + t ≤ 2 * r * t := by exact_mod_cast this
    have : (1 : ℝ) ≤ t := by exact_mod_cast hU
    linarith
  linarith

end SignFreeOracle.Separation.SPECB

open SignFreeOracle.Separation in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (r : ℕ) (g : ℝ) (hU : 1 ≤ U.card) (hr : 2 ≤ r)
    (hg : 4 * r * Real.logb 2 (2 * r * (U.card : ℝ)) + 4 ≤ g)
    (hgir : GirthAtLeast G g) :
    (∀ steps : List (Finset V), (U :: steps).IsChain (ClosureStep G r) →
      steps.length < 2 * U.card) ∧
    (SignFreeOracle.Separation.closure G r (U : Set V)).ncard < 2 * r * U.card := by
  classical
  have h1 := SPECB.chain_lt G U r g hU hr hg hgir
  refine ⟨h1, ?_⟩
  let P : ℕ → Prop := fun k => ∃ steps : List (Finset V), steps.length = k ∧
    (U :: steps).IsChain (ClosureStep G r)
  have hP0 : P 0 := ⟨[], rfl, List.isChain_singleton _⟩
  set k := Nat.findGreatest P (2 * U.card) with hk
  obtain ⟨steps, hlen, hch⟩ : P k := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hklt : k < 2 * U.card := hlen ▸ h1 steps hch
  obtain ⟨hUW, hcard, -⟩ := SPECB.chain_bound G r steps U hch
  set W := (U :: steps).getLast (List.cons_ne_nil _ _) with hW
  have hmax : ∀ W', ¬ ClosureStep G r W W' := by
    intro W' hstep
    have hP : P (k + 1) := by
      refine ⟨steps ++ [W'], by simp [hlen], ?_⟩
      have : (U :: (steps ++ [W'])) = (U :: steps) ++ [W'] := by simp
      rw [this]
      refine List.IsChain.append hch (List.isChain_singleton _) ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      rw [← hx, ← hy]
      exact hstep
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (by omega) hP
  have hPC := SPECB.terminal_pathClosed G r W hmax
  have hsub : SignFreeOracle.Separation.closure G r (U : Set V) ⊆ (W : Set V) := by
    unfold SignFreeOracle.Separation.closure
    exact Set.biInter_subset_of_mem ⟨Finset.coe_subset.mpr hUW, hPC⟩
  have hle : (SignFreeOracle.Separation.closure G r (U : Set V)).ncard ≤ W.card := by
    rw [← Set.ncard_coe_finset W]
    exact Set.ncard_le_ncard hsub W.finite_toSet
  rw [hlen] at hcard
  have : W.card < 2 * r * U.card := by
    zify at hcard hklt hr hU ⊢
    nlinarith
  omega
