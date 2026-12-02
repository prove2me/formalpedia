-- Prove2me | solution 1 for BipartiteMatchingHT.Delay.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T19:30:42.647574+00:00
-- url     : https://prove2.me/submissions/faf54bd2-2456-4f39-bc02-7b306116b8dd

import Definitions.hex_fb.hex_61.Def_BipartiteMatchingHT_Delay_Aggregates

open BipartiteMatchingHT.Delay Finset
open scoped BigOperators ENNReal

namespace FlowProof
noncomputable section
open Classical in
private def mass {X : Type} (p : X → ℝ≥0∞) (P : X → Prop) : ℝ≥0∞ :=
  ∑' x, if P x then p x else 0

private theorem mass_level {X : Type} (p : X → ℝ≥0∞) (Z : X → ℤ) :
    ∑' k, mass p (fun x => Z x = k) = ∑' x, p x := by
  classical
  unfold mass; rw [ENNReal.tsum_comm]; apply tsum_congr; intro x; simp [eq_comm (a := Z x)]

private theorem weights {S E : Type} [Fintype E] (C : EventChain S E) : ∑ e, C.weight e = 1 := by
  unfold EventChain.weight
  have hpos : 0 < C.total := C.total_pos
  rw [← ENNReal.ofReal_sum_of_nonneg (s := univ) (fun e _ => div_nonneg (C.nonneg e) hpos.le), ← sum_div]
  change ENNReal.ofReal (C.total / C.total) = 1
  simp [hpos.ne']

private theorem oldMass {S E : Type} [Fintype E] (C : EventChain S E) (p : S → ℝ≥0∞) (P : S → Prop) (A : Finset E) :
    mass (fun z : S × E => p z.1 * C.weight z.2) (fun z => P z.1 ∧ z.2 ∈ A) = mass p P * ∑ e ∈ A, C.weight e := by
  classical
  unfold mass; rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]; apply tsum_congr; intro s
  rw [tsum_fintype]; by_cases h : P s <;> simp [h, mul_sum]

private theorem newMass {S E : Type} [Fintype E] (C : EventChain S E) (p : S → ℝ≥0∞) (h : C.IsStationary p) (P : S → Prop) :
    mass (fun z : S × E => p z.1 * C.weight z.2) (fun z => P (C.step z.1 z.2)) = mass p P := by
  classical
  let w (z : S × E) := p z.1 * C.weight z.2
  have atom (y : S) : mass w (fun z => C.step z.1 z.2 = y) = p y := by
    rw [← h.2 y]; unfold mass; rw [ENNReal.tsum_prod']; apply tsum_congr; intro s
    simp [EventChain.kernel, w, tsum_fintype, mul_sum, mul_ite]
  unfold mass
  calc
    _ = ∑' z : S × E, ∑' y : S, if C.step z.1 z.2 = y then (if P y then w z else 0) else 0 := by simp [w]
    _ = _ := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr; intro y; by_cases hy : P y
      · simpa [hy, mass] using atom y
      · simp [hy]

/-- Traffic in the rising event set cannot exceed that in the falling set if
there is a stationary integer level with these one-step displacement bounds. -/
private theorem cutRates {S E : Type} [Fintype E] (C : EventChain S E) (p : S → ℝ≥0∞) (h : C.IsStationary p)
    (Z : S → ℤ) (A B : Finset E) (rise : ∀ s e, e ∈ A → Z s + 1 ≤ Z (C.step s e))
    (hold : ∀ s e, e ∉ B → Z s ≤ Z (C.step s e)) (fall : ∀ s e, Z s - 1 ≤ Z (C.step s e)) :
    ∑ e ∈ A, C.weight e ≤ ∑ e ∈ B, C.weight e := by
  classical
  let w (z : S × E) := p z.1 * C.weight z.2
  have single (k : ℤ) : mass p (fun s => Z s = k) * ∑ e ∈ A, C.weight e ≤
      mass p (fun s => Z s - 1 = k) * ∑ e ∈ B, C.weight e := by
    let T s := k < Z s
    have old : mass w (fun z => T z.1) = mass p T := by simpa [w, mass, weights] using oldMass C p T univ
    have new := newMass C p h T
    have finite : mass p T ≠ ⊤ := by
      apply ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      rw [← h.1]; unfold mass; exact ENNReal.tsum_le_tsum fun s => by split_ifs <;> simp
    apply (ENNReal.add_le_add_iff_left finite).mp
    rw [← oldMass C p _ A, ← oldMass C p _ B]
    conv_lhs => rw [← old]
    conv_rhs => rw [← new]
    -- Use the old tail on the left and the new tail on the right.
    unfold mass; rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum; rintro ⟨s,e⟩
    dsimp [T, w]; have h1 := rise s e; have h2 := hold s e; have h3 := fall s e
    split_ifs <;> simp only [zero_add, add_zero, le_refl, zero_le, le_add_self] <;> (exfalso; grind)
  have hh := ENNReal.tsum_le_tsum single
  simpa only [ENNReal.tsum_mul_right, mass_level, h.1, one_mul] using hh

variable {n m : ℕ}
private def tally {α : Type} (g : α → ℤ) (L : List α) := (L.map g).sum
private theorem erase_tally {α : Type} [DecidableEq α] (g : α → ℤ) (L : List α) (j : α) (h : j ∈ L) :
    tally g L = tally g (L.erase j) + g j := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    by_cases hx : x = j
    · subst x; simp [tally, add_comm]
    · have hj : j ∈ L := (List.mem_cons.mp h).resolve_left (Ne.symm hx)
      simpa [tally, List.erase_cons, hx, Ne.symm hx, add_assoc] using congrArg (g x + ·) (ih hj)

private def waiting (D : Model n m) (A : Finset (Fin m)) (x : Job n m) : ℤ :=
  if x.server = none ∧ x.kind ∈ onlyClasses D.edge A then 1 else 0
private def idleMark (A : Finset (Fin m)) (j : Fin m) : ℤ := if j ∈ A then 1 else 0
/-- Waiting customers confined to A minus idle server entries in A. Signed levels
avoid any assumption on the expected size of the queue or its idle list. -/
private def level (D : Model n m) (A : Finset (Fin m)) (q : QueueState n m) :=
  tally (waiting D A) q.jobs - tally (idleMark A) q.idle

private theorem arr_level (D : Model n m) (A : Finset (Fin m)) (q : QueueState n m) (i : Fin n) :
    level D A q + (if i ∈ onlyClasses D.edge A then 1 else 0) ≤ level D A (arrival D q i) := by
  classical
  cases he : q.idle.find? (D.compatible i) with
  | none => simp [arrival, he, level,tally,waiting]; omega
  | some j =>
    simp only [arrival, he]
    have hm : j ∈ q.idle := List.mem_of_find?_eq_some he
    have hj : D.edge i j := List.find?_some he
    have key (hi : i ∈ onlyClasses D.edge A) : j ∈ A := (mem_filter.mp hi).2 j hj
    have ht := erase_tally (idleMark A) q.idle j hm
    simp only [level,tally,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    unfold tally at ht; simp only [waiting, Option.some_ne_none, false_and, if_false, add_zero]
    dsimp [idleMark] at ht; split_ifs at * <;> first | omega | grind

private theorem filtered (D : Model n m) (A : Finset (Fin m)) (j : Fin m) (L : List (Job n m)) :
    tally (waiting D A) (L.filter (fun x => x.server != some j)) = tally (waiting D A) L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x.server = some j <;> simp_all [tally, waiting]

private theorem alloc_wait (D : Model n m) (A : Finset (Fin m)) (j : Fin m) (L : List (Job n m)) :
    tally (waiting D A) L - idleMark A j ≤ tally (waiting D A) (BipartiteMatchingHT.Delay.allocate D j L) := by
  classical
  induction L with
  | nil => simp [BipartiteMatchingHT.Delay.allocate,tally,idleMark]; split_ifs <;> omega
  | cons x L ih =>
    unfold BipartiteMatchingHT.Delay.allocate; split
    next h =>
      have he : D.edge x.kind j := (Bool.and_eq_true_iff.mp h).2
      have key (hi : x.kind ∈ onlyClasses D.edge A) : j ∈ A := (mem_filter.mp hi).2 j he
      simp [tally,waiting,idleMark]; split_ifs <;> first | omega | grind
    next => simpa [tally,add_sub_assoc] using add_le_add_left ih (waiting D A x)

private theorem depart_level (D : Model n m) (A : Finset (Fin m)) (q : QueueState n m) (j : Fin m) :
    level D A q - idleMark A j ≤ level D A (completion D q j) := by
  have nonneg : 0 ≤ idleMark A j := by simp [idleMark]; split_ifs <;> omega
  unfold completion; split
  next => dsimp only; split
          next => have h := alloc_wait D A j (q.jobs.filter (fun x => x.server != some j)); rw [filtered] at h; unfold level; dsimp only; omega
          next => unfold level; dsimp only; rw [filtered]; simp [tally]; omega
  next => omega

private theorem capacityCut (D : Model n m) (ρ : ℝ) (hs : Stable D ρ) (A : Finset (Fin m)) :
    (∑ i ∈ onlyClasses D.edge A, ρ * D.nominal i) ≤ ∑ j ∈ A, D.service j := by
  classical
  obtain ⟨p,hρ,hp,_⟩ := hs
  let C := queueChain D ρ hρ
  let I := onlyClasses D.edge A
  let up : Finset (Event n m) := I.map ⟨Sum.inl, Sum.inl_injective⟩
  let down : Finset (Event n m) := A.map ⟨Sum.inr, Sum.inr_injective⟩
  have cut := cutRates C p hp (level D A) up down
  have result : ∑ e ∈ up, C.weight e ≤ ∑ e ∈ down, C.weight e := by
    apply cut
    · intro s e he; obtain ⟨i,hi,rfl⟩ := mem_map.mp he
      change level D A s + 1 ≤ level D A (arrival D s i)
      simpa [show i ∈ onlyClasses D.edge A from hi] using arr_level D A s i
    · intro s e he; cases e with
      | inl i => change level D A s ≤ level D A (arrival D s i)
                 have := arr_level D A s i; split_ifs at this <;> omega
      | inr j => have hj : j ∉ A := fun h => he (mem_map.mpr ⟨j,h,rfl⟩)
                 simpa [C,queueChain,queueStep,idleMark,hj] using depart_level D A s j
    · intro s e; cases e with
      | inl i => change level D A s - 1 ≤ level D A (arrival D s i)
                 have := arr_level D A s i; split_ifs at this <;> omega
      | inr j => change level D A s - 1 ≤ level D A (completion D s j)
                 have := depart_level D A s j; unfold idleMark at this; split_ifs at this <;> omega
  have htot : 0 < C.total := C.total_pos
  have sumW (U : Finset (Event n m)) : ∑ e ∈ U, C.weight e = ENNReal.ofReal ((∑ e ∈ U, C.rate e) / C.total) := by
    rw [sum_div, ENNReal.ofReal_sum_of_nonneg (fun e _ => div_nonneg (C.nonneg e) htot.le)]; rfl
  rw [sumW, sumW, ENNReal.ofReal_le_ofReal_iff (div_nonneg (sum_nonneg fun e _ => C.nonneg e) htot.le), div_le_div_iff_of_pos_right htot] at result
  simpa [up,down,I,C,queueChain] using result

/-- Fractional Hall allocation: fill one row against a submodular slack function.
Increasing a site by its minimum remaining slack makes a cut containing it tight. -/
private theorem fill {I : Type} [Fintype I] [DecidableEq I] (f : Finset I → ℝ)
    (h0 : f ∅ = 0) (hn : ∀ S, 0 ≤ f S)
    (hsub : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (T : Finset I) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i ∉ T, a i = 0) ∧
      (∀ S, ∑ i ∈ S, a i ≤ f S) ∧ ∃ B, T ⊆ B ∧ ∑ i ∈ B, a i = f B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simpa using hn, ∅, by simp, by simpa using h0.symm⟩
  | @insert k T hk ih =>
    obtain ⟨a, ha, supp, feas, B, hTB, eqB⟩ := ih
    let slack (S : Finset I) := f S - ∑ i ∈ S, a i
    let sets := (univ : Finset (Finset I)).filter (k ∈ ·)
    have hmem (S : Finset I) : S ∈ sets ↔ k ∈ S := by simp [sets]
    obtain ⟨C, hC, hmin⟩ := exists_min_image sets slack ⟨{k}, (hmem _).2 (by simp)⟩
    have hδ : 0 ≤ slack C := sub_nonneg.mpr (feas C)
    let b (i : I) := a i + if k = i then slack C else 0
    have mass (S : Finset I) : ∑ i ∈ S, b i = (∑ i ∈ S, a i) + if k ∈ S then slack C else 0 := by
      simp [b, sum_add_distrib]
    have hb (S : Finset I) : ∑ i ∈ S, b i ≤ f S := by
      rw [mass]; split_ifs with h
      · have := hmin S ((hmem S).2 h); dsimp [slack] at this ⊢; linarith
      · simpa using feas S
    refine ⟨b, fun i => add_nonneg (ha i) (by split_ifs <;> positivity), ?_, hb, B ∪ C, ?_, ?_⟩
    · intro i hi; simp only [mem_insert, not_or] at hi
      simp [b, supp i hi.2, Ne.symm hi.1]
    · exact insert_subset ((mem_union_right B) ((hmem C).1 hC)) (hTB.trans subset_union_left)
    · have tightB : ∑ i ∈ B, b i = f B := by
        apply le_antisymm (hb B); rw [mass, eqB]; split_ifs <;> linarith
      have tightC : ∑ i ∈ C, b i = f C := by rw [mass, if_pos ((hmem C).1 hC)]; simp [slack]
      have sums : (∑ i ∈ B ∪ C, b i) + (∑ i ∈ B ∩ C, b i) = _ := sum_union_inter (s₁ := B) (s₂ := C) (f := b)
      exact le_antisymm (hb _) (by linarith [hsub B C, hb (B ∩ C)])

private def demand {I : Type} [DecidableEq I] {J : Type} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → ℝ) (S : Finset I) : ℝ :=
  ∑ T ∈ ts, if scope T ⊆ S then c T else 0

private theorem demand_super {I : Type} [DecidableEq I] {J : Type} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → ℝ)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (A B : Finset I) :
    demand scope ts c A + demand scope ts c B ≤ demand scope ts c (A ∪ B) + demand scope ts c (A ∩ B) := by
  unfold demand; rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_le_sum
  intro T hT
  have hu₁ (h : scope T ⊆ A) : scope T ⊆ A ∪ B := h.trans subset_union_left
  have hu₂ (h : scope T ⊆ B) : scope T ⊆ A ∪ B := h.trans subset_union_right
  by_cases h₁ : scope T ⊆ A <;> by_cases h₂ : scope T ⊆ B <;> simp [subset_inter_iff, *]
  split_ifs <;> linarith [hc T hT]

private theorem allocate {I : Type} [Fintype I] [DecidableEq I] {J : Type} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → ℝ)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (y : I → ℝ)
    (cuts : ∀ S, demand scope ts c S ≤ ∑ i ∈ S, y i) :
    ∃ alloc : J → I → ℝ,
      (∀ T ∈ ts, ∀ i, 0 ≤ alloc T i) ∧ (∀ T ∈ ts, ∀ i, i ∉ scope T → alloc T i = 0) ∧
      (∀ T ∈ ts, ∑ i, alloc T i = c T) ∧ (∀ i, ∑ T ∈ ts, alloc T i ≤ y i) := by
  classical
  induction ts using Finset.induction_on generalizing y with
  | empty =>
    refine ⟨0, by simp, by simp, by simp, fun i => ?_⟩
    simpa [demand] using cuts {i}
  | @insert T ts hT ih =>
    have hc' (U) (hU : U ∈ ts) := hc U (mem_insert_of_mem hU)
    have ht := hc T (mem_insert_self ..)
    let f (S : Finset I) := (∑ i ∈ S, y i) - demand scope ts c S
    have hcut (S : Finset I) : (if scope T ⊆ S then c T else 0) ≤ f S := by
      have := cuts S; simp only [demand, sum_insert hT] at this; dsimp [f, demand]; linarith
    have hf (S) : 0 ≤ f S := le_trans (by split_ifs <;> linarith : 0 ≤ if scope T ⊆ S then c T else 0) (hcut S)
    have hzero : f ∅ = 0 := by
      apply le_antisymm _ (hf _)
      simp only [f, sum_empty, zero_sub, neg_nonpos, demand]
      exact sum_nonneg fun U hu => by split_ifs <;> linarith [hc' U hu]
    have sub (A B) : f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
      dsimp [f]; linarith [demand_super scope ts c hc' A B, sum_union_inter (s₁ := A) (s₂ := B) (f := y)]
    obtain ⟨a, ha, supp, feas, B, hTB, tight⟩ := fill f hzero hf sub (scope T)
    have htotal : ∑ i, a i = f B := by
      rw [← tight]; exact (sum_subset (subset_univ B) fun i _ hi => supp i (fun h => hi (hTB h))).symm
    have hcB : c T ≤ f B := by simpa [hTB] using hcut B
    let t := c T / f B
    have ht₀ : 0 ≤ t := div_nonneg ht (hf B)
    have ht₁ : t ≤ 1 := div_le_one_of_le₀ hcB (hf B)
    let b (i : I) := t * a i
    have hb (i) : 0 ≤ b i := mul_nonneg ht₀ (ha i)
    have hba (i) : b i ≤ a i := mul_le_of_le_one_left (ha i) ht₁
    have bsum : ∑ i, b i = c T := by
      simp only [b, ← mul_sum, htotal, t]
      by_cases he : f B = 0
      · have : c T = 0 := by linarith
        simp [this]
      · exact div_mul_cancel₀ _ he
    have remcut (S) : demand scope ts c S ≤ ∑ i ∈ S, (y i - b i) := by
      rw [sum_sub_distrib]
      have := (sum_le_sum (s := S) (fun i _ => hba i)).trans (feas S)
      dsimp [f] at this; linarith
    obtain ⟨alloc, hpos, hsupp, hsum, hcol⟩ := ih hc' _ remcut
    let res (U : J) (i : I) := if U = T then b i else alloc U i
    refine ⟨res, ?_, ?_, ?_, ?_⟩
    · intro U hU i; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using hb i
      · simpa [res, ne_of_mem_of_not_mem h hT] using hpos U h i
    · intro U hU i hi; rcases mem_insert.mp hU with rfl | h
      · simp [res, b, supp i hi]
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsupp U h i hi
    · intro U hU; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using bsum
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsum U h
    · intro i; rw [sum_insert hT]; have h : ∑ U ∈ ts, res U i = ∑ U ∈ ts, alloc U i :=
                                sum_congr rfl fun U hU => by simp [res, ne_of_mem_of_not_mem hU hT]
      rw [h]; simp only [res, if_true]; linarith [hcol i]

end
end FlowProof

namespace QueueCertificate
variable {n m : ℕ} {D : Model n m}
private abbrev V (n m : ℕ) := Fin n ⊕ Fin m
private def unitAt {α : Type} [DecidableEq α] (u v : α) : ℝ := if u = v then 1 else 0

/-- A nonnegative compatible flow at scale t, with one unit of boundary from u to v.
When marked, it uses an edge absent from every nominal saturated flow. -/
private structure Bridge (D : Model n m) (u v : V n m) (marked : Prop) where
  t : ℝ
  f : Fin n → Fin m → ℝ
  t0 : 0 ≤ t
  nn : ∀ i j, 0 ≤ f i j
  off : ∀ i j, ¬D.edge i j → f i j = 0
  row : ∀ i, ∑ j, f i j = t * D.nominal i + unitAt (.inl i) u - unitAt (.inl i) v
  col : ∀ j, ∑ i, f i j = t * D.service j + unitAt (.inr j) v - unitAt (.inr j) u
  hit : marked → ∃ i j, ¬D.residual i j ∧ 0 < f i j

private def idle (u : V n m) : Bridge D u u False where
  t := 0
  f := fun _ _ => 0
  t0 := le_rfl
  nn := by simp
  off := by simp
  row := by simp
  col := by simp
  hit := False.elim

private def join {u v w : V n m} {P Q R : Prop} (a : Bridge D u v P) (b : Bridge D v w Q)
    (h : R → P ∨ Q) : Bridge D u w R where
  t := a.t + b.t
  f := fun i j => a.f i j + b.f i j
  t0 := add_nonneg a.t0 b.t0
  nn i j := add_nonneg (a.nn i j) (b.nn i j)
  off i j hn := by simp [a.off i j hn, b.off i j hn]
  row i := by rw [sum_add_distrib, a.row, b.row]; ring
  col j := by rw [sum_add_distrib, a.col, b.col]; ring
  hit hr := by
    rcases h hr with hp | hq
    · obtain ⟨i,j,hn,hi⟩ := a.hit hp; exact ⟨i,j,hn,add_pos_of_pos_of_nonneg hi (b.nn i j)⟩
    · obtain ⟨i,j,hn,hi⟩ := b.hit hq; exact ⟨i,j,hn,add_pos_of_nonneg_of_pos (a.nn i j) hi⟩

private def entry (i : Fin n) (j : Fin m) (x : Fin n) (y : Fin m) : ℝ :=
  if i = x then (if j = y then 1 else 0) else 0

private theorem entry_row (i : Fin n) (j : Fin m) (x : Fin n) :
    ∑ y, entry i j x y = if x = i then 1 else 0 := by by_cases h : i = x <;> simp_all [entry, eq_comm]
private theorem entry_col (i : Fin n) (j : Fin m) (y : Fin m) :
    ∑ x, entry i j x y = if y = j then 1 else 0 := by simp [entry, eq_comm]

private def forward (i : Fin n) (j : Fin m) (he : D.edge i j) {P : Prop} (hp : P → ¬D.residual i j) :
    Bridge D (.inl i) (.inr j) P where
  t := 0
  f := entry i j
  t0 := le_rfl
  nn := by intro x y; unfold entry; split_ifs <;> norm_num
  off := by intro x y hn; unfold entry; split_ifs <;> subst_vars <;> simp_all
  row := by intro x; simp [entry_row, unitAt]
  col := by intro y; simp [entry_col, unitAt]
  hit h := ⟨i,j,hp h,by simp [entry]⟩

private theorem back (i : Fin n) (j : Fin m) (hr : D.residual i j) : Nonempty (Bridge D (.inr j) (.inl i) False) := by
  obtain ⟨f, hf, hp⟩ := hr
  have hrw (x) : ∑ y, f x y = D.nominal x := by simpa [Model.network] using hf.2.1 x
  have hcl (y) : ∑ x, f x y = D.service y := hf.2.2 y
  have he : D.edge i j := by by_contra h; have := hf.1.2.1 i j h; linarith
  refine ⟨{ t := (f i j)⁻¹, f := fun x y => (f i j)⁻¹ * f x y - entry i j x y,
            t0 := inv_nonneg.mpr hp.le, nn := ?_, off := ?_, row := ?_, col := ?_, hit := False.elim }⟩
  · intro x y; by_cases hi : i = x <;> by_cases hj : j = y <;> subst_vars <;>
      simp_all [entry, hp.ne', mul_nonneg (inv_nonneg.mpr hp.le) (hf.1.1 _ _)]
  · intro x y hn; have hz := hf.1.2.1 x y hn
    change f x y = 0 at hz
    simp only [hz, mul_zero, zero_sub, neg_eq_zero, entry]; split_ifs <;> subst_vars <;> simp_all
  · intro x; rw [sum_sub_distrib, ← mul_sum, hrw, entry_row]; simp [unitAt]
  · intro y; rw [sum_sub_distrib, ← mul_sum, hcl, entry_col]; simp [unitAt]

private theorem within {u v : V n m} (eq : (residualGraph D).connectedComponentMk u = (residualGraph D).connectedComponentMk v) :
    Nonempty (Bridge D u v False) := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact eq
  clear eq
  induction p with
  | nil => exact ⟨idle _⟩
  | @cons u v w e _ ih =>
    have step : Nonempty (Bridge D u v False) := by
      cases u with
      | inl i => cases v with
        | inl i' => exact False.elim e
        | inr j =>
          change D.residual i j at e
          obtain ⟨f,hf,hp⟩ := e
          have he : D.edge i j := by by_contra h; have := hf.1.2.1 i j h; linarith
          exact ⟨forward i j he False.elim⟩
      | inr j => cases v with
        | inr j' => exact False.elim e
        | inl i => exact back i j e
    obtain ⟨s⟩ := step; obtain ⟨b⟩ := ih
    exact ⟨join s b False.elim⟩

private theorem arc {k l : Component D} (e : componentArc D k l) {u v : V n m}
    (hu : (residualGraph D).connectedComponentMk u = k) (hv : (residualGraph D).connectedComponentMk v = l) :
    Nonempty (Bridge D u v True) := by
  classical
  obtain ⟨i,hi,j,hj,he,hn⟩ := e
  have eqi : customerComponent D i = k := (mem_filter.mp hi).2
  have eqj : serverComponent D j = l := (mem_filter.mp hj).2
  obtain ⟨a⟩ := within (D := D) (hu.trans eqi.symm)
  obtain ⟨b⟩ := within (D := D) (eqj.trans hv.symm)
  exact ⟨join (join a (forward i j he (P := True) (fun _ => hn)) (R := True) Or.inr) b Or.inl⟩

private theorem path {k l : Component D} (p : Relation.TransGen (componentArc D) k l) :
    ∀ {u v : V n m}, (residualGraph D).connectedComponentMk u = k → (residualGraph D).connectedComponentMk v = l → Nonempty (Bridge D u v True) := by
  induction p with
  | single h => exact fun hu hv => arc h hu hv
  | @tail l z _ e ih =>
    intro u v hu hv
    obtain ⟨w,hw⟩ := l.exists_rep
    obtain ⟨a⟩ := ih hu hw
    obtain ⟨b⟩ := arc e hw hv
    exact ⟨join a b Or.inl⟩

private theorem impossible {u : V n m} (b : Bridge D u u True) : False := by
  obtain ⟨i,j,hn,hpos⟩ := b.hit trivial
  have row (x) : ∑ y, b.f x y = b.t * D.nominal x := by simpa using b.row x
  have col (y) : ∑ x, b.f x y = b.t * D.service y := by simpa using b.col y
  have ht : 0 < b.t := by
    have := (single_le_sum (fun y _ => b.nn i y) (mem_univ j)).trans_eq (row i)
    by_contra! hz; linarith [mul_nonpos_of_nonpos_of_nonneg hz (D.nominal_pos i).le]
  let f x y := (b.t)⁻¹ * b.f x y
  have hr (x) : ∑ y, f x y = (D.network 1).supply x := by simp [f, ← mul_sum, row, ht.ne', Model.network]
  have hc (y) : ∑ x, f x y = (D.network 1).capacity y := by simp [f, ← mul_sum, col, ht.ne', Model.network]
  exact hn ⟨f, ⟨⟨fun x y => mul_nonneg (inv_nonneg.mpr ht.le) (b.nn x y), fun x y h => by simp [f, b.off x y h], fun x => (hr x).le, fun y => (hc y).le⟩, hr, hc⟩, mul_pos (inv_pos.mpr ht) hpos⟩

end QueueCertificate

open QueueCertificate in
private theorem componentArc_acyclic {n m : ℕ} (D : Model n m) :
    ∀ k, ¬ Relation.TransGen (componentArc D) k k := by
  intro k p
  obtain ⟨u,hu⟩ := k.exists_rep
  obtain ⟨b⟩ := path p hu hu
  exact impossible b


open Filter Topology
namespace Critical
variable {n m : ℕ} {D : Model n m}

private theorem saturated (hD : Admissible D) : ∃ f, (D.network 1).Saturated f := by
  classical
  obtain ⟨r,_,hr,hs⟩ := hD
  let sc (i : Fin n) := univ.filter (D.edge i)
  have isc (i : Fin n) (A : Finset (Fin m)) : sc i ⊆ A ↔ i ∈ onlyClasses D.edge A := by
    simp [sc, onlyClasses, subset_iff]
  have cuts (A : Finset (Fin m)) : FlowProof.demand sc univ D.nominal A ≤ ∑ j ∈ A, D.service j := by
    have cut (ρ : ℝ) (hrρ : r < ρ) (hρ : ρ < 1) : ρ * D.demand (onlyClasses D.edge A) ≤ D.capacity A := by
      simpa [Model.demand, Model.capacity, mul_sum] using FlowProof.capacityCut D ρ (hs ρ hrρ hρ) A
    have lim : Tendsto (fun ρ : ℝ => ρ * D.demand (onlyClasses D.edge A)) (𝓝[<] 1) (𝓝 (1 * D.demand (onlyClasses D.edge A))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
    have ev : ∀ᶠ ρ in 𝓝[<] (1:ℝ), ρ * D.demand (onlyClasses D.edge A) ≤ D.capacity A := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr), self_mem_nhdsWithin] with ρ hrρ hρ
      exact cut ρ hrρ hρ
    simpa [FlowProof.demand, isc, Model.demand, Model.capacity, sum_filter] using le_of_tendsto lim ev
  obtain ⟨f,nn,off,row,col⟩ := FlowProof.allocate sc univ D.nominal (fun i _ => (D.nominal_pos i).le) D.service cuts
  have rows (i) : ∑ j, f i j = D.nominal i := row i (mem_univ i)
  have cols : ∀ j, ∑ i, f i j = D.service j := by
    intro j
    apply (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) => col j)).mp _ j (mem_univ j)
    rw [sum_comm]; simpa only [rows] using D.balance
  refine ⟨f, ⟨fun i j => nn i (mem_univ _) j, ?_, fun i => (by simpa [Model.network] using (rows i).le), fun j => col j⟩, ?_, cols⟩
  · intro i j h; exact off i (mem_univ _) j (by simpa [sc,Model.network] using h)
  · intro i; simpa [Model.network] using rows i

private theorem critical_iff_tight (D : Model n m) (A : Finset (Fin m)) (ha : A.Nonempty) :
    (∃ L : ℝ, 0 < L ∧ Tendsto (fun ρ : ℝ => (1 - ρ) / D.slack ρ A) (𝓝[Set.Ioo 0 1] 1) (𝓝 L)) ↔
      D.capacity A = D.demand (onlyClasses D.edge A) := by
  rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<1)]
  let d := D.demand (onlyClasses D.edge A)
  let c := D.capacity A
  change (∃ L : ℝ, 0 < L ∧ Tendsto (fun ρ : ℝ => (1 - ρ) / (c - ρ*d)) (𝓝[<] 1) (𝓝 L)) ↔ c = d
  have hc : 0 < c := sum_pos (fun j _ => D.service_pos j) ha
  have hρ : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  constructor
  · rintro ⟨L,hL,hlim⟩; by_contra hn
    have hzero : Tendsto (fun ρ : ℝ => (1-ρ) / (c - ρ*d)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Pi.div_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub hρ).div
        ((tendsto_const_nhds (x := c)).sub (hρ.mul_const d)) (by simpa using sub_ne_zero.mpr hn)
    exact hL.ne' (tendsto_nhds_unique hlim hzero)
  · intro heq
    rw [heq] at hc ⊢
    refine ⟨d⁻¹, inv_pos.mpr hc, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hn : 1 - ρ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρ)
    rw [show d-ρ*d = (1-ρ)*d by ring]
    field_simp

end Critical

namespace Critical
variable {n m : ℕ} {D : Model n m} {A : Finset (Fin m)}

private theorem only_iff (i : Fin n) : i ∈ onlyClasses D.edge A ↔ ∀ j, D.edge i j → j ∈ A := by
  classical
  simp [onlyClasses]

private theorem edge_of_res {i j} (h : D.residual i j) : D.edge i j := by
  obtain ⟨f,hf,hp⟩ := h
  by_contra hn
  exact hp.ne' (hf.1.2.1 i j hn)

private theorem row_tot {f} (hf : (D.network 1).Saturated f) (i) : ∑ j, f i j = D.nominal i := by
  simpa [Model.network] using hf.2.1 i

private theorem row_only {f} (hf : (D.network 1).Saturated f) {i}
    (hi : i ∈ onlyClasses D.edge A) : ∑ j ∈ A, f i j = D.nominal i := by
  rw [← row_tot hf i]
  apply sum_subset (subset_univ _)
  intro j _ hj
  exact hf.1.2.1 i j (fun he => hj ((only_iff i).1 hi j he))

private theorem sum_to_cut {f} (hf : (D.network 1).Saturated f) (A : Finset (Fin m)) :
    ∑ i, ∑ j ∈ A, f i j = D.capacity A := by
  rw [sum_comm]; exact sum_congr rfl fun j _ => hf.2.2 j

private theorem cut_residual (ht : D.capacity A = D.demand (onlyClasses D.edge A)) {i j}
    (he : D.residual i j) : (i ∈ onlyClasses D.edge A ↔ j ∈ A) := by
  classical
  constructor
  · intro hi; exact (only_iff i).1 hi j (edge_of_res he)
  intro hj
  obtain ⟨f,hf,hp⟩ := he
  let I := onlyClasses D.edge A
  have hh (x) : (if x ∈ I then D.nominal x else 0) ≤ ∑ y ∈ A, f x y := by
    split_ifs with h
    · exact (row_only hf h).ge
    · exact sum_nonneg fun y _ => hf.1.1 x y
  have eqs : ∑ x, (if x ∈ I then D.nominal x else 0) = ∑ x, ∑ y ∈ A, f x y := by
    rw [sum_to_cut hf A, ht]; simp [Model.demand, I]
  have eqi := (sum_eq_sum_iff_of_le (fun x (_ : x ∈ univ) => hh x)).mp eqs i (mem_univ i)
  by_contra hn
  rw [if_neg (show i ∉ I from hn)] at eqi
  have := single_le_sum (fun y (_ : y ∈ A) => hf.1.1 i y) hj
  linarith

private theorem cut_tight {f} (hf : (D.network 1).Saturated f)
    (h : ∀ i j, D.residual i j → (i ∈ onlyClasses D.edge A ↔ j ∈ A)) :
    D.capacity A = D.demand (onlyClasses D.edge A) := by
  classical
  rw [← sum_to_cut hf A, Model.demand]
  calc
    _ = ∑ i, (if i ∈ onlyClasses D.edge A then D.nominal i else 0) := by
      apply sum_congr rfl; intro i _; split_ifs with hi
      · exact row_only hf hi
      · apply sum_eq_zero; intro j hj
        by_contra hne
        have hp := lt_of_le_of_ne (hf.1.1 i j) (Ne.symm hne)
        exact hi ((h i j ⟨f,hf,hp⟩).2 hj)
    _ = _ := by simp

end Critical

namespace Critical
variable {n m : ℕ} {D : Model n m}

private theorem list_closed (acyc : ∀ k, ¬ Relation.TransGen (componentArc D) k k)
    (S : Finset (Component D)) (nonempty : S.Nonempty)
    (closed : ∀ {k h}, componentArc D k h → k ∈ S → h ∈ S) :
    ∃ σ ∈ orders D, ∃ r : ℕ, 1 ≤ r ∧ r ≤ componentCount D ∧
      ∀ k : Component D, k ∈ S ↔ (σ.symm k).val < r := by
  classical
  let down (k : Component D) := univ.filter (Relation.ReflTransGen (componentArc D) k)
  have sub {k h} (a : componentArc D k h) : down h ⊂ down k := by
    apply lt_of_le_of_ne
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ t, Relation.ReflTransGen.head a (mem_filter.mp ht).2⟩
    · intro eq
      have hk : k ∈ down k := mem_filter.mpr ⟨mem_univ k, Relation.ReflTransGen.refl⟩
      rw [← eq] at hk
      exact acyc k (Relation.TransGen.head' a (mem_filter.mp hk).2)
  let K := componentCount D
  have bound (k) : (down k).card ≤ K := card_le_univ _
  let score (k : Component D) := (if k ∈ S then 0 else K+1) + (down k).card
  have sep (k) : score k < K+1 ↔ k ∈ S := by
    have hb := bound k
    by_cases h : k ∈ S <;> simp [score, h] <;> omega
  have less {k h} (arc : componentArc D k h) : score h < score k := by
    have cardlt := card_lt_card (sub arc)
    dsimp only [score]
    by_cases hk : k ∈ S
    · simp [hk, closed arc hk, cardlt]
    · by_cases hh : h ∈ S <;> simp [hk, hh] <;> omega
  let e : Fin K ≃ Component D := (Fintype.equivFin (Component D)).symm
  let σ : ComponentOrder D := (Tuple.sort (score ∘ e)).trans e
  have sorted : Monotone (score ∘ σ) := Tuple.monotone_sort (score ∘ e)
  let r := (univ.filter (fun t : Fin K => score (σ t) < K+1)).card
  have hprefix (k) : (σ.symm k).val < r ↔ k ∈ S := by
    have h := Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := σ.symm k) (a := K+1) sorted
    simpa [Function.comp_def, r, sep] using h
  have htop : IsTopological D σ := by
    intro k h arc
    by_contra! he
    have opp := sorted he
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at opp
    exact (less arc).not_ge opp
  obtain ⟨k,hk⟩ := nonempty
  have pos := (hprefix k).2 hk
  refine ⟨σ,mem_filter.mpr ⟨mem_univ _,htop⟩,r,by omega,?_,fun k => (hprefix k).symm⟩
  simpa [r,K] using card_le_univ (univ.filter (fun t : Fin K => score (σ t) < K+1))

end Critical

namespace Critical
variable {n m : ℕ} {D : Model n m} {A : Finset (Fin m)}

private theorem tight_prefix (ha : A.Nonempty) (ht : D.capacity A = D.demand (onlyClasses D.edge A)) :
    ∃ σ ∈ orders D, ∃ r : ℕ, 1 ≤ r ∧ r ≤ componentCount D ∧ A = prefixServers D σ r := by
  classical
  let mk := (residualGraph D).connectedComponentMk
  let P : Fin n ⊕ Fin m → Prop := Sum.elim (· ∈ onlyClasses D.edge A) (· ∈ A)
  have agree {u v} (path : (residualGraph D).Walk u v) : P u ↔ P v := by
    induction path with
    | nil => rfl
    | @cons u v w e _ ih =>
      apply Iff.trans _ ih
      cases u with
      | inl i => cases v with
        | inl _ => exact False.elim e
        | inr j => exact cut_residual ht e
      | inr j => cases v with
        | inl i => exact (cut_residual ht e).symm
        | inr _ => exact False.elim e
  let S := univ.filter (fun k => ∃ u, mk u = k ∧ P u)
  have mem (u) : mk u ∈ S ↔ P u := by
    constructor
    · intro h; obtain ⟨v,eq,hv⟩ := (mem_filter.mp h).2
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact eq
      exact (agree p).1 hv
    · intro h; exact mem_filter.mpr ⟨mem_univ _,u,rfl,h⟩
  have server (j) : serverComponent D j ∈ S ↔ j ∈ A := mem (.inr j)
  have cls (i) : customerComponent D i ∈ S ↔ i ∈ onlyClasses D.edge A := mem (.inl i)
  obtain ⟨j,hj⟩ := ha
  have closed {k h : Component D} (arc : componentArc D k h) (hk : k ∈ S) : h ∈ S := by
    obtain ⟨i,hi,j,hj,he,_⟩ := arc
    have ki : customerComponent D i = k := (mem_filter.mp hi).2
    have kj : serverComponent D j = h := (mem_filter.mp hj).2
    rw [← ki] at hk; rw [← kj, server]
    exact (only_iff i).1 ((cls _).1 hk) j he
  obtain ⟨σ,hσ,r,hpos,hr,flag⟩ := list_closed (componentArc_acyclic D) S ⟨_,(server _).2 hj⟩ closed
  refine ⟨σ,hσ,r,hpos,hr,?_⟩
  ext j
  simpa only [prefixServers, mem_filter, mem_univ, true_and] using (server j).symm.trans (flag _)

private theorem res_same {i j} (he : D.residual i j) : customerComponent D i = serverComponent D j :=
  SimpleGraph.ConnectedComponent.sound ((show (residualGraph D).Adj (.inl i) (.inr j) from he).reachable)

private theorem prefix_tight {f} (hf : (D.network 1).Saturated f) {σ : ComponentOrder D}
    (hσ : σ ∈ orders D) (r : ℕ) : D.capacity (prefixServers D σ r) = D.demand (onlyClasses D.edge (prefixServers D σ r)) := by
  classical
  let A := prefixServers D σ r
  have smem (j) : j ∈ A ↔ (σ.symm (serverComponent D j)).val < r := by simp [A,prefixServers]
  have top : IsTopological D σ := (mem_filter.mp hσ).2
  apply cut_tight hf
  intro i j hr
  constructor
  · intro hi; exact (only_iff i).1 hi j (edge_of_res hr)
  · intro hj
    have hx : (σ.symm (customerComponent D i)).val < r := by simpa [res_same hr] using (smem j).1 hj
    apply (only_iff i).2
    intro l hl; apply (smem l).2
    by_cases he : D.residual i l
    · rwa [← res_same he]
    · have arc : componentArc D (customerComponent D i) (serverComponent D l) :=
        ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,l,mem_filter.mpr ⟨mem_univ _,rfl⟩,hl,he⟩
      exact lt_trans (top _ _ arc) hx

end Critical

open Critical in
theorem solution {n m : ℕ} (D : Model n m) (hD : Admissible D) (A : Finset (Fin m)) (hA : A.Nonempty) :
    (∃ L : ℝ, 0 < L ∧ Tendsto (fun ρ : ℝ => (1 - ρ) / D.slack ρ A)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds L)) ↔
    ∃ σ ∈ orders D, ∃ r : ℕ, 1 ≤ r ∧ r ≤ componentCount D ∧ A = prefixServers D σ r := by
  rw [critical_iff_tight D A hA]
  refine ⟨tight_prefix hA, ?_⟩
  rintro ⟨σ,hσ,r,_,_,rfl⟩
  obtain ⟨f,hf⟩ := saturated hD
  exact prefix_tight hf hσ r
