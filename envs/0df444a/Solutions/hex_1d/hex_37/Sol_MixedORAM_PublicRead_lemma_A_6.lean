-- Prove2me | solution 1 for MixedORAM.PublicRead.lemma_A_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:04:46.010116+00:00
-- url     : https://prove2.me/submissions/48d6a5aa-150f-4ecc-8f8a-6bfbeab05bc3

import Mathlib
import Definitions.hex_ef.hex_92.Def_MixedORAM_PublicRead_Epochs
import Definitions.hex_69.hex_36.Def_MixedORAM_PublicRead_Frontier

set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
private def edgeAt {a : ℕ} (L : List (ℕ × Probe a)) (j : ℕ) : Option (ℕ × ℕ) :=
  match L[j]? with
  | some (t,q) => if q.isWrite then none else
      ((L.take j).reverse.find? fun x => decide (x.2.addr = q.addr)).map (fun x => (x.1,t))
  | none => none

private theorem read_count {a : ℕ} (L : List (ℕ × Probe a)) (e : ℕ) (n : ℕ) (h : n ≤ L.length) :
    (((List.range n).filterMap (edgeAt L)).filter (fun uv => decide (e ≤ uv.2))).length ≤
      ((L.take n).filter (fun x => decide (e ≤ x.1))).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lt : n < L.length := by omega
    have prev := ih lt.le
    rw [List.range_succ,List.filterMap_append,List.filter_append,List.length_append,
      List.take_succ_eq_append_getElem lt,List.filter_append,List.length_append]
    apply Nat.add_le_add prev
    simp only [List.filterMap_cons,List.filterMap_nil,edgeAt,List.getElem?_eq_getElem lt]
    split <;> simp_all
    rename_i b hb
    obtain ⟨_,i,_,rfl⟩ := hb
    by_cases h : e ≤ L[n].1 <;> simp [h]

private def tagged {a : ℕ} (start : ℕ) (tr : ReqTrace a) :=
  (tr.zipIdx start).flatMap fun pt => pt.1.map (fun q => (pt.2,q))
private theorem suffix_count {a : ℕ} (e start : ℕ) (tr : ReqTrace a) :
    ((tagged start tr).filter (fun x => decide (e ≤ x.1))).length =
      ((tr.drop (e-start)).map List.length).sum := by
  induction tr generalizing start with
  | nil => simp [tagged]
  | cons p ps ih =>
    change (((p.map (fun q => (start,q))) ++ tagged (start+1) ps).filter _).length = _
    rw [List.filter_append,List.length_append,ih,List.filter_map]
    by_cases h : e ≤ start
    · simp [h,Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (by omega : e ≤ start+1)]
    · have hd : e-start = (e-(start+1))+1 := by omega
      simp [h,hd]

private theorem terminal_reads {a w : ℕ} (e : ℕ) (xs : List (StepRecord a w)) :
    ((depEdges (traceOf xs)).filter (fun uv => decide (e ≤ uv.2))).length ≤ terminalProbes e xs := by
  let L := indexedProbes (traceOf xs)
  have h := read_count L e L.length le_rfl
  rw [List.take_length] at h
  change _ ≤ ((xs.drop e).map (·.probes.length)).sum
  refine h.trans_eq ?_
  change ((tagged 0 (traceOf xs)).filter _).length = _
  rw [suffix_count]; simp [traceOf,← List.map_drop,List.map_map,Function.comp_def]

private theorem partition_count {ι : Type} [Fintype ι] (p : ι → ℕ → Prop)
    [∀ i, DecidablePred (p i)] (unique : ∀ t i j, p i t → p j t → i=j)
    (L : List (ℕ × ℕ)) (e : ℕ) :
    ∑ i, (L.filter fun uv => decide (p i uv.1 ∧ e ≤ uv.2)).length ≤
      (L.filter fun uv => decide (e ≤ uv.2)).length := by
  classical
  induction L with
  | nil => simp
  | cons uv L ih =>
    have cons {α : Type} (f : α → Bool) (x : α) (l : List α) :
        ((x::l).filter f).length = (if f x then 1 else 0) + (l.filter f).length := by
      cases h : f x <;> simp [List.filter_cons,h,Nat.add_comm]
    simp only [cons,Finset.sum_add_distrib,decide_eq_true_eq]
    by_cases existsI : ∃ i, p i uv.1 ∧ e ≤ uv.2
    · obtain ⟨i,hi,hend⟩ := existsI
      have eq (j : ι) : (p j uv.1 ∧ e ≤ uv.2) ↔ j=i :=
        ⟨fun hj => unique _ _ _ hj.1 hi,fun h => h ▸ ⟨hi,hend⟩⟩
      simp only [eq,if_pos hend,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      omega
    · simp only [not_exists] at existsI
      simp only [if_neg (existsI _),Finset.sum_const_zero,zero_add]; split <;> omega

/-- A terminal probe can pay for at most one source epoch in a disjoint family. -/
theorem terminal_epoch_packing {a w : ℕ} {ι : Type} [Fintype ι] (e : ℕ) (s len : ι → ℕ)
    (disj : ∀ t i j, inEpoch e (s i) (len i) t → inEpoch e (s j) (len j) t → i=j)
    (xs : List (StepRecord a w)) :
    ∑ i, edgesD e (s i) (len i) (traceOf xs) ≤ terminalProbes e xs :=
  (partition_count _ disj _ e).trans (terminal_reads e xs)
/-- The possible endpoints for one fixed edge form the intersection of two
integer intervals, one for its source and one for its destination. -/
theorem endpoint_incidence (V : Finset ℕ) (s ℓ t v : ℕ) :
    (V.filter (fun e => inEpoch e s ℓ t ∧ inYounger e s v)).card ≤
      min (t+s+ℓ) (v+s) - max (t+s) v := by
  calc
    _ ≤ (Finset.Ioc (max (t+s) v) (min (t+s+ℓ) (v+s))).card := by
      apply Finset.card_le_card; intro e he
      simp only [Finset.mem_filter,inEpoch,inYounger,Finset.mem_Ioc,max_lt_iff,le_min_iff] at he ⊢
      tauto
    _ = _ := Nat.card_Ioc _ _

private def incidence (s ℓ : ℕ) (uv : ℕ × ℕ) :=
  min (uv.1+s+ℓ) (uv.2+s) - max (uv.1+s) uv.2

theorem incidence_bound (s ℓ : ℕ) (uv : ℕ × ℕ) :
    incidence s ℓ uv ≤ min (min s ℓ) (min (uv.2-uv.1) (s+ℓ-(uv.2-uv.1))) := by
  unfold incidence; omega

/-- The incidence of one edge, normalized by the younger span, has bounded
sum along geometrically growing epochs. The gap-sensitive second bound
supports the induction after the first scale where the edge can cross. -/
private theorem geometric_incidence (uv : ℕ × ℕ) (r : ℕ) (hr : 0<r) (J : ℕ) (b : ℕ) (hb : 0<b) :
    let charge (s : ℕ) := (incidence s (r*s) uv : ℝ) / s
    let S := ∑ j ∈ Finset.range J, charge (b*(r+1)^j)
    S ≤ 3 ∧ S ≤ 2*((uv.2-uv.1:ℕ):ℝ)/b := by
  let charge (s : ℕ) := (incidence s (r*s) uv : ℝ) / s
  change (∑ j ∈ Finset.range J, charge (b*(r+1)^j)) ≤ 3 ∧ _
  induction J generalizing b with
  | zero => simp; positivity
  | succ J ih =>
    let B := b*(r+1)
    have bpos : (0:ℝ) < b := by exact_mod_cast hb
    have Bpos : 0<B := Nat.mul_pos hb (Nat.succ_pos _)
    have Bpos' : (0:ℝ)<B := by exact_mod_cast Bpos
    have twice : 2*b ≤ B := by dsimp [B]; nlinarith
    have twice' : 2*(b:ℝ) ≤ B := by exact_mod_cast twice
    have shift (j : ℕ) : b*(r+1)^(j+1) = B*(r+1)^j := by dsimp [B]; rw [pow_succ]; ring
    change (∑ j ∈ Finset.range (J+1), charge (b*(r+1)^j)) ≤ 3 ∧
      (∑ j ∈ Finset.range (J+1), charge (b*(r+1)^j)) ≤ _
    simp only [Finset.sum_range_succ',shift,pow_zero,mul_one]
    obtain ⟨h3,hgap⟩ := ih B Bpos
    change (∑ j ∈ Finset.range J, charge (B*(r+1)^j)) ≤ 2*((uv.2-uv.1:ℕ):ℝ)/B at hgap
    have inc := incidence_bound b (r*b) uv
    have a : charge b ≤ 1 := (div_le_one bpos).mpr (by exact_mod_cast (inc.trans (by omega : _ ≤ b)))
    have v : charge b ≤ ((uv.2-uv.1:ℕ):ℝ)/b := by
      apply div_le_div_of_nonneg_right _ bpos.le
      exact_mod_cast (inc.trans (by omega : _ ≤ uv.2-uv.1))
    constructor
    · by_cases far : B ≤ uv.2-uv.1
      · have eq : b+r*b=B := by dsimp [B]; ring
        have z : incidence b (r*b) uv=0 := by omega
        simpa [charge,z] using h3
      · have hnear : ((uv.2-uv.1:ℕ):ℝ) ≤ B := by exact_mod_cast (Nat.le_of_not_ge far)
        have bound : 2*((uv.2-uv.1:ℕ):ℝ)/B ≤ 2 := (div_le_iff₀ Bpos').mpr (by linarith)
        linarith
    · have bound : 2*((uv.2-uv.1:ℕ):ℝ)/B ≤ ((uv.2-uv.1:ℕ):ℝ)/b := by
        rw [div_le_div_iff₀ Bpos' bpos]; nlinarith [mul_le_mul_of_nonneg_left twice' (Nat.cast_nonneg (uv.2-uv.1) : (0:ℝ) ≤ _)]
      rw [mul_div_assoc,two_mul]; exact add_le_add (hgap.trans bound) v

theorem geometric_endpoint_charge (V : Finset ℕ) (t v r J b : ℕ) (hr : 0<r) (hb : 0<b) :
    ∑ j ∈ Finset.range J, (let s := b*(r+1)^j
      (((V.filter (fun e => inEpoch e s (r*s) t ∧ inYounger e s v)).card : ℝ) / (r*s : ℕ))) ≤
      3/(r:ℝ) := by
  have h := (geometric_incidence (t,v) r hr J b hb).1
  calc
    _ ≤ ∑ j ∈ Finset.range J, ((incidence (b*(r+1)^j) (r*(b*(r+1)^j)) (t,v) : ℝ) / (b*(r+1)^j:ℕ)) / r := by
      apply Finset.sum_le_sum; intro j _
      dsimp only
      rw [← div_mul_eq_div_div, Nat.cast_mul r, mul_comm (r:ℝ)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast endpoint_incidence V _ _ t v
    _ ≤ _ := by rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right h (by positivity)

private theorem crossing_sum (V : Finset ℕ) (s ℓ : ℕ) (L : List (ℕ × ℕ)) :
    ∑ e ∈ V, (L.filter (fun uv => decide (inEpoch e s ℓ uv.1 ∧ inYounger e s uv.2))).length ≤
      (L.map (incidence s ℓ)).sum := by
  induction L with
  | nil => simp
  | cons uv L ih =>
    have h (e : ℕ) :
        ((uv::L).filter (fun z => decide (inEpoch e s ℓ z.1 ∧ inYounger e s z.2))).length =
        (if inEpoch e s ℓ uv.1 ∧ inYounger e s uv.2 then 1 else 0) +
          (L.filter (fun z => decide (inEpoch e s ℓ z.1 ∧ inYounger e s z.2))).length := by
      rw [List.filter_cons]; simp only [decide_eq_true_eq]
      split <;> simp_all [Nat.add_comm]
    simp_rw [h]; rw [Finset.sum_add_distrib]
    simp only [Finset.sum_boole,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (endpoint_incidence V s ℓ uv.1 uv.2) ih

theorem younger_edge_budget {a w : ℕ} (V : Finset ℕ) (s ℓ : ℕ) (xs : List (StepRecord a w)) :
    ∑ e ∈ V, edgesE e s ℓ (traceOf xs) ≤ min s ℓ * totalProbes xs := by
  let L := depEdges (traceOf xs)
  have upper (l : List (ℕ × ℕ)) : (l.map (incidence s ℓ)).sum ≤ min s ℓ * l.length := by
    induction l with
    | nil => simp
    | cons uv l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      have := (incidence_bound s ℓ uv).trans (min_le_left _ _)
      omega
  have count : L.length ≤ totalProbes xs := by
    change (List.filterMap _ _).length ≤ _
    apply (List.length_filterMap_le _ _).trans
    rw [List.length_range]
    have H := suffix_count 0 0 (traceOf xs)
    simpa [tagged,indexedProbes,traceOf,totalProbes,List.map_map,Function.comp_def] using H.le
  exact (crossing_sum V s ℓ L).trans ((upper L).trans (Nat.mul_le_mul_left _ count))

private theorem early_edges {a : ℕ} (L R : List (ℕ × Probe a)) (e : ℕ)
    (late : ∀ x ∈ R, e ≤ x.1) (keep : ℕ × ℕ → Bool) (early : ∀ z, keep z = true → z.2 < e) :
    (((List.range (L++R).length).filterMap (edgeAt (L++R))).filter keep) =
      (((List.range L.length).filterMap (edgeAt L)).filter keep) := by
  rw [List.length_append,List.range_add,List.filterMap_append,List.filter_append]
  have prefEq : (List.range L.length).filterMap (edgeAt (L++R)) =
      (List.range L.length).filterMap (edgeAt L) := by
    apply List.filterMap_congr; intro i hi
    have h := List.mem_range.mp hi
    simp only [edgeAt,List.getElem?_append_left h,List.take_append_of_le_length h.le]
  rw [prefEq]; refine (congrArg (List.append _) (show _ = [] from ?_)).trans (List.append_nil _)
  rw [List.filter_eq_nil_iff]
  intro z hz
  obtain ⟨j,hj,hz⟩ := List.mem_filterMap.mp hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have lt := List.mem_range.mp hi
  simp only [edgeAt,List.getElem?_append_right (by omega : L.length ≤ L.length+i),
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem lt] at hz
  by_contra! hk
  have he := early z (by simpa using hk)
  have hlate := late R[i] (List.getElem_mem _)
  split at hz <;> simp_all
  obtain ⟨_,_,rfl⟩ := hz
  omega

/-- Appending requests after the endpoint preserves every epoch-to-younger edge. -/
theorem younger_prefix_invariant {a : ℕ} (pref tail : ReqTrace a) (s ℓ : ℕ) :
    edgesE pref.length s ℓ (pref++tail) = edgesE pref.length s ℓ pref := by
  have tags : indexedProbes (pref++tail) = indexedProbes pref ++ tagged pref.length tail := by
    simp [indexedProbes,tagged,List.zipIdx_append]
  unfold edgesE depEdges
  rw [tags]
  apply congrArg List.length
  apply early_edges _ _ pref.length
  · intro x hx
    obtain ⟨⟨ps,j⟩,h,hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp h).1
  · intro z hz; exact (of_decide_eq_true hz).2.2

section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
private abbrev Obs (n w a : ℕ) := ℕ → List (Request n w) → List (StepRecord a w) → ENNReal
local notation "T" => termExp I A₀ δ V G term
private theorem exp_mono {f g : Obs n w a} (h : ∀ e u r, f e u r ≤ g e u r) : T f ≤ T g := by
  unfold termExp; apply ENNReal.div_le_div_right; unfold termMass
  apply Finset.sum_le_sum; intro e he; gcongr with u
  split
  · gcongr with t r
    exact h _ _ _
  · exact le_rfl
private theorem exp_zero : T (fun _ _ _ => 0) = 0 := by
  simp [termExp,termMass]
private theorem exp_add (f g : Obs n w a) :
    T (fun e u r => f e u r + g e u r) = T f + T g := by
  unfold termExp termMass
  have branch (P : Prop) [Decidable P] (x y : ENNReal) :
      (if P then x+y else 0) = (if P then x else 0)+(if P then y else 0) := by split <;> simp_all
  simp only [mul_add,ENNReal.tsum_add,branch,Finset.sum_add_distrib,ENNReal.add_div]
private theorem exp_sum {ι : Type} (s : Finset ι) (f : ι → Obs n w a) :
    T (fun e u r => ∑ i ∈ s, f i e u r) = ∑ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exp_zero I A₀ δ V G term
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [exp_add,ih]

theorem expected_epoch_packing {ι : Type} [Fintype ι] (s len : ι → ℕ)
    (disj : ∀ e t i j, inEpoch e (s i) (len i) t → inEpoch e (s j) (len j) t → i=j) :
    ∑ i, T (fun e _ r => (edgesD e (s i) (len i) (traceOf r) : ENNReal)) ≤
      T (fun e _ r => (terminalProbes e r : ENNReal)) := by
  rw [← exp_sum]; apply exp_mono
  intro e u r
  exact_mod_cast terminal_epoch_packing e s len (disj e) r

theorem terminal_lower_of_epoch {c η d : ℝ} {ω base : ℕ} (fits : base ≤ ω)
    (epochs : ∀ s ℓ : ℕ, base ≤ ℓ → s+ℓ ≤ ω → ENNReal.ofReal c ≤
      T (fun e _ r => (edgesD e s ℓ (traceOf r) : ENNReal)) +
      T (fun e _ r => (edgesE e s ℓ (traceOf r) : ENNReal)) / ENNReal.ofReal (η*d*ℓ)) :
    ENNReal.ofReal c ≤ T (fun e _ r => (terminalProbes e r : ENNReal)) := by
  have z (e : ℕ) (r : List (StepRecord a w)) : edgesE e 0 base (traceOf r) = 0 := by
    simp [edgesE,inYounger]
  have h := epochs 0 base le_rfl (by simpa using fits)
  simp only [z,Nat.cast_zero,exp_zero,ENNReal.zero_div,add_zero] at h
  apply h.trans
  simpa using expected_epoch_packing I A₀ δ V G term (fun _ : Unit => 0) (fun _ => base)
    (fun _ _ _ _ _ _ => Subsingleton.elim _ _)

theorem epoch_family_tradeoff {ι : Type} [Fintype ι] (s len : ι → ℕ) (cost : ι → ENNReal) (C : ENNReal)
    (disj : ∀ e t i j, inEpoch e (s i) (len i) t → inEpoch e (s j) (len j) t → i=j)
    (localBound : ∀ i, C ≤ T (fun e _ r => (edgesD e (s i) (len i) (traceOf r) : ENNReal)) +
      T (fun e _ r => (edgesE e (s i) (len i) (traceOf r) : ENNReal)) / cost i) :
    Fintype.card ι * C ≤ T (fun e _ r => (terminalProbes e r : ENNReal)) +
      ∑ i, T (fun e _ r => (edgesE e (s i) (len i) (traceOf r) : ENNReal)) / cost i := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localBound i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib] at h
  exact h.trans (add_le_add_left (expected_epoch_packing I A₀ δ V G term s len disj) _)
end
end MixedORAM.PublicRead
end

set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
theorem runFrom_take {n w m a : ℕ} (I : Impl n w m a) (u v : List (Request n w))
    (s : Memory a w × ClientState m w) :
    (I.runFrom (u++v) s).map (List.take u.length) = I.runFrom u s := by
  induction u generalizing s with
  | nil => exact PMF.map_const _ _
  | cons r rs ih =>
    rcases s with ⟨M,st⟩
    simp only [List.cons_append,Impl.runFrom,PMF.map_bind,List.length_cons]
    congr 1; funext P
    rw [← ih (s:=((P.run M).2.2.2,(P.run M).2.2.1))]
    rw [PMF.map_comp,PMF.map_comp]; rfl

theorem exec_take_prefix {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w)
    (u v : List (Request n w)) :
    (I.exec A₀ (u++v)).map (List.take u.length) = I.exec A₀ u := by
  unfold Impl.exec Impl.run
  simp only [PMF.map_bind,PMF.map_comp]
  congr 1; funext x
  change ((I.runFrom (u++v) _).map (List.take u.length)) = (I.runFrom u _).map id
  rw [runFrom_take,PMF.map_id]

theorem iid_length {α : Type} (δ : PMF α) (e : ℕ) (u : List α)
    (h : u ∈ (iidList δ e).support) : u.length = e := by
  induction e generalizing u with
  | zero => have : u = [] := by simpa [iidList] using h
            simp [this]
  | succ e ih =>
    simp only [iidList,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
    obtain ⟨x,_,t,ht,rfl⟩ := h
    simp [ih t ht]

theorem iid_take_prefix {α : Type} (δ : PMF α) (e t : ℕ) :
    (iidList δ (e+t)).map (List.take e) = iidList δ e := by
  induction e with
  | zero => exact PMF.map_const _ _
  | succ e ih =>
    simp only [Nat.succ_add,iidList,PMF.map_bind]; congr 1; funext x
    rw [← ih,PMF.map_comp,PMF.map_comp]; rfl

private theorem bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext y; simp only [PMF.bind_apply]; apply tsum_congr; intro x
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · simp [(p.apply_eq_zero_iff x).mpr hx]

theorem workload_take_prefix {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w)
    (δ : PMF (Request n w)) (e t : ℕ) :
    (workExec I A₀ δ (e+t)).map (fun q => (q.1.take e,q.2.take e)) = workExec I A₀ δ e := by
  unfold workExec
  rw [PMF.map_bind,← iid_take_prefix δ e t,PMF.bind_map]
  apply bind_congr_support; intro u hu
  have hlen := iid_length _ _ _ hu
  have he : (u.take e).length = e := by simp [hlen]
  have h := exec_take_prefix I A₀ (u.take e) (u.drop e)
  rw [List.take_append_drop,he] at h
  change ((I.exec A₀ u).map _).map _ = (I.exec A₀ (u.take e)).map _
  rw [← h,PMF.map_comp,PMF.map_comp]; rfl
end MixedORAM.PublicRead
end
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
private theorem expBind {α β : Type} (p : PMF α) (q : α → PMF β) (f : β → ENNReal) :
    pexp (p.bind q) f = pexp p (fun x => pexp (q x) f) := by
  unfold pexp
  simp_rw [PMF.bind_apply,← ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
private theorem expMap {α β : Type} (p : PMF α) (g : α → β) (f : β → ENNReal) :
    pexp (p.map g) f = pexp p (fun x => f (g x)) := by
  classical
  unfold PMF.map
  rw [expBind]
  unfold pexp; congr 1; funext x
  simp [PMF.pure_apply,ite_mul]
private theorem expFinSum {α ι : Type} (p : PMF α) (J : Finset ι) (f : ι → α → ENNReal) :
    (∑ i ∈ J, pexp p (f i)) = pexp p (fun x => ∑ i ∈ J, f i x) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [pexp]
  | insert i J hi ih =>
    simp only [Finset.sum_insert hi]; rw [ih]; simp only [pexp,mul_add,ENNReal.tsum_add]
private def ecost {a w : ℕ} (e s ℓ : ℕ) (res : List (StepRecord a w)) : ENNReal :=
  edgesE e s ℓ (traceOf res)

private theorem ecost_take {a w : ℕ} (e s ℓ : ℕ) (res : List (StepRecord a w)) :
    ecost e s ℓ (res.take e) = ecost e s ℓ res := by
  by_cases h : res.length ≤ e
  · simp [List.take_of_length_le h]
  have le : e ≤ res.length := by omega
  have H := younger_prefix_invariant (traceOf (res.take e)) (traceOf (res.drop e)) s ℓ
  have len : (traceOf (res.take e)).length = e := by simp [traceOf,Nat.min_eq_left le]
  rw [len] at H
  simp only [traceOf,← List.map_append,List.take_append_drop] at H
  unfold ecost traceOf; exact_mod_cast H.symm

section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
private theorem ecost_suffix (e s ℓ : ℕ) (u v : List (Request n w)) (hu : u.length=e) :
    pexp (I.exec A₀ (u++v)) (ecost e s ℓ) = pexp (I.exec A₀ u) (ecost e s ℓ) := by
  have H := congrArg (fun p => pexp p (ecost e s ℓ)) (exec_take_prefix I A₀ u v)
  simpa only [hu,expMap,ecost_take] using H

private theorem same_work (N e s ℓ : ℕ) (he : e ≤ N) :
    pexp (workExec I A₀ δ e) (fun q => ecost e s ℓ q.2) =
      pexp (workExec I A₀ δ N) (fun q => ecost e s ℓ q.2) := by
  have H := workload_take_prefix I A₀ δ e (N-e)
  rw [Nat.add_sub_of_le he] at H
  rw [← H,expMap]; simp only [ecost_take]

theorem younger_mass_budget (N s ℓ : ℕ) (ends : ∀ e ∈ V, e ≤ N) :
    termMass I A₀ δ V G term (fun e _ r => (edgesE e s ℓ (traceOf r) : ENNReal)) ≤
      (V.card : ENNReal)⁻¹ * ((min s ℓ : ℕ) : ENNReal) *
        pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal)) := by
  classical
  let P := workExec I A₀ δ N
  have one (e : ℕ) (he : e ∈ V) :
      (∑' u, iidList δ e u *
        (if G e u then ∑' τ, term e u τ * pexp (I.exec A₀ (u++τ)) (ecost e s ℓ) else 0)) ≤
      pexp P (fun q => ecost e s ℓ q.2) := by
    rw [← same_work I A₀ δ N e s ℓ (ends e he)]
    unfold workExec; rw [expBind]; simp_rw [expMap]
    apply ENNReal.tsum_le_tsum; intro u
    by_cases hu : u ∈ (iidList δ e).support
    · apply mul_le_mul_of_nonneg_left _ bot_le
      split
      · simp_rw [ecost_suffix I A₀ e s ℓ u _ (iid_length δ e u hu),ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
        exact le_rfl
      · exact bot_le
    · simp [((iidList δ e).apply_eq_zero_iff u).mpr hu]
  calc
    _ ≤ ∑ e ∈ V, (V.card : ENNReal)⁻¹ * pexp P (fun q => ecost e s ℓ q.2) := by
      apply Finset.sum_le_sum; intro e he; exact mul_le_mul_of_nonneg_left (one e he) bot_le
    _ = (V.card : ENNReal)⁻¹ * pexp P (fun q => ∑ e ∈ V, ecost e s ℓ q.2) := by
      rw [← Finset.mul_sum,expFinSum]
    _ ≤ (V.card : ENNReal)⁻¹ * pexp P (fun q => ((min s ℓ : ℕ) : ENNReal) * (totalProbes q.2 : ENNReal)) := by
      gcongr with q
      apply ENNReal.tsum_le_tsum; intro q
      apply mul_le_mul_of_nonneg_left _ bot_le
      dsimp only [ecost]
      exact_mod_cast younger_edge_budget V s ℓ q.2
    _ = _ := by
      unfold pexp
      simp_rw [mul_left_comm (P _) ((min s ℓ : ℕ) : ENNReal),ENNReal.tsum_mul_left]
      rw [mul_assoc]

/-- Endpoint averaging and conditioning expressed in the normalization of Lemma A.6. -/
theorem younger_conditioned_budget (N s ℓ : ℕ) (g : ℝ) (hN : 0 < N)
    (ends : ∀ e ∈ V, e ≤ N) (dense : (N : ℝ) ≤ 4 * V.card)
    (good : ENNReal.ofReal g ≤ termProbG I A₀ δ V G term) :
    termExp I A₀ δ V G term (fun e _ r => (edgesE e s ℓ (traceOf r) : ENNReal)) ≤
      (4 * ((min s ℓ : ℕ) : ENNReal) * TN I A₀ δ N) / ENNReal.ofReal g := by
  have den : N ≤ 4*V.card := by exact_mod_cast dense
  have hv : V.card ≠ 0 := by omega
  have hratio : (V.card : ENNReal)⁻¹ * N ≤ 4 := by
    rw [mul_comm,← div_eq_mul_inv]
    apply (ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hv)) (Or.inl (ENNReal.natCast_ne_top _))).mpr
    exact_mod_cast den
  have norm : TN I A₀ δ N * N =
      pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal)) :=
    ENNReal.div_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)
  unfold termExp
  apply ENNReal.div_le_div _ good
  refine (younger_mass_budget I A₀ δ V G term N s ℓ ends).trans ?_
  rw [← norm]
  calc
    _ = ((V.card : ENNReal)⁻¹ * N) * ((min s ℓ : ℕ) : ENNReal) * TN I A₀ δ N := by ac_rfl
    _ ≤ _ := by gcongr
end
end MixedORAM.PublicRead
end
noncomputable section
namespace MixedORAM.PublicRead
private def span (b r j : ℕ) := b*(r+1)^j
private def width (b r j : ℕ) := r*span b r j
private theorem edgeCount {a w : ℕ} (xs : List (StepRecord a w)) :
    (depEdges (traceOf xs)).length ≤ totalProbes xs := by
  change (List.filterMap _ _).length ≤ _
  apply (List.length_filterMap_le _ _).trans
  rw [List.length_range]
  have H := suffix_count 0 0 (traceOf xs)
  simpa [tagged,indexedProbes,traceOf,totalProbes,List.map_map,Function.comp_def] using H.le

private theorem list_budget {ι : Type} (J : Finset ι) (V : Finset ℕ) (s ℓ : ι → ℕ)
    (C : ℝ) (bound : ∀ t v : ℕ, ∑ j ∈ J,
      (((V.filter (fun e => inEpoch e (s j) (ℓ j) t ∧ inYounger e (s j) v)).card : ℝ) / (ℓ j)) ≤ C)
    (L : List (ℕ × ℕ)) :
    ∑ j ∈ J, (∑ e ∈ V, (((L.filter fun z => decide (inEpoch e (s j) (ℓ j) z.1 ∧
      inYounger e (s j) z.2)).length : ℝ))) / ℓ j ≤ C * L.length := by
  induction L with
  | nil => simp
  | cons z L ih =>
    have one (j : ι) (e : ℕ) :
        (((z::L).filter (fun uv => decide (inEpoch e (s j) (ℓ j) uv.1 ∧ inYounger e (s j) uv.2))).length : ℝ) =
        (if inEpoch e (s j) (ℓ j) z.1 ∧ inYounger e (s j) z.2 then (1:ℝ) else 0) +
        ((L.filter (fun uv => decide (inEpoch e (s j) (ℓ j) uv.1 ∧ inYounger e (s j) uv.2))).length : ℝ) := by
      rw [List.filter_cons]; simp only [decide_eq_true_eq]; split <;> simp_all [add_comm]
    simp_rw [one,Finset.sum_add_distrib,Finset.sum_boole,add_div,Finset.sum_add_distrib]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    linarith [bound z.1 z.2]

theorem geometric_trace_budget {a w : ℕ} (xs : List (StepRecord a w)) (V : Finset ℕ)
    (r J b : ℕ) (hr : 0<r) (hb : 0<b) :
    ∑ j ∈ Finset.range J, (∑ e ∈ V, (edgesE e (span b r j) (width b r j) (traceOf xs) : ℝ)) /
      width b r j ≤ 3 / (r:ℝ) * totalProbes xs := by
  have H := list_budget (Finset.range J) V (span b r) (width b r) (3/(r:ℝ))
    (fun t v => geometric_endpoint_charge V t v r J b hr hb) (depEdges (traceOf xs))
  exact H.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast edgeCount xs) (by positivity))

section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
private theorem single_to_full (N s ℓ : ℕ) (ends : ∀ e ∈ V, e ≤ N) :
    termMass I A₀ δ V G term (fun e _ r => (edgesE e s ℓ (traceOf r) : ENNReal)) ≤
      (V.card : ENNReal)⁻¹ * pexp (workExec I A₀ δ N) (fun q => ∑ e ∈ V, ecost e s ℓ q.2) := by
  classical
  let P := workExec I A₀ δ N
  have one (e : ℕ) (he : e ∈ V) :
      (∑' u, iidList δ e u *
        (if G e u then ∑' τ, term e u τ * pexp (I.exec A₀ (u++τ)) (ecost e s ℓ) else 0)) ≤
      pexp P (fun q => ecost e s ℓ q.2) := by
    rw [← same_work I A₀ δ N e s ℓ (ends e he)]
    unfold workExec; rw [expBind]; simp_rw [expMap]
    apply ENNReal.tsum_le_tsum; intro u
    by_cases hu : u ∈ (iidList δ e).support
    · apply mul_le_mul_of_nonneg_left _ bot_le
      split
      · simp_rw [ecost_suffix I A₀ e s ℓ u _ (iid_length δ e u hu),ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
        exact le_rfl
      · exact bot_le
    · simp [((iidList δ e).apply_eq_zero_iff u).mpr hu]
  calc
    _ ≤ ∑ e ∈ V, (V.card : ENNReal)⁻¹ * pexp P (fun q => ecost e s ℓ q.2) := by
      apply Finset.sum_le_sum; intro e he; exact mul_le_mul_of_nonneg_left (one e he) bot_le
    _ = (V.card : ENNReal)⁻¹ * pexp P (fun q => ∑ e ∈ V, ecost e s ℓ q.2) := by
      rw [← Finset.mul_sum,expFinSum]

private theorem expScale {α : Type} (P : PMF α) (f : α → ENNReal) (x : ENNReal) :
    pexp P f * x = pexp P (fun q => f q * x) := by
  unfold pexp; rw [← ENNReal.tsum_mul_right]; simp only [mul_assoc]

theorem geometric_workload_budget (N r J b : ℕ) (hr : 0<r) (hb : 0<b)
    (ends : ∀ e ∈ V, e ≤ N) :
    ∑ j ∈ Finset.range J, termMass I A₀ δ V G term
      (fun e _ xs => ecost e (span b r j) (width b r j) xs) / width b r j ≤
      (V.card : ENNReal)⁻¹ * (3/r) * pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal)) := by
  let P := workExec I A₀ δ N
  let f (j : ℕ) (q : List (Request n w) × List (StepRecord a w)) :=
    ∑ e ∈ V, ecost e (span b r j) (width b r j) q.2
  have sample (q : List (Request n w) × List (StepRecord a w)) :
      ∑ j ∈ Finset.range J, f j q / width b r j ≤ (3 / (r:ENNReal)) * totalProbes q.2 := by
    have hw (j : ℕ) : 0 < ((width b r j):ℝ) := by dsimp [width,span]; positivity
    have H := ENNReal.ofReal_le_ofReal (geometric_trace_budget q.2 V r J b hr hb)
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),ENNReal.ofReal_mul (by positivity)] at H
    have castSum (j : ℕ) := ENNReal.ofReal_sum_of_nonneg (s:=V) (fun e _ =>
      (Nat.cast_nonneg (edgesE e (span b r j) (width b r j) (traceOf q.2)) : (0:ℝ) ≤ _))
    simp only [ENNReal.ofReal_div_of_pos (hw _),castSum] at H
    simpa only [ENNReal.ofReal_div_of_pos (by exact_mod_cast hr : (0:ℝ)<r),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast,f,ecost] using H
  calc
    _ ≤ ∑ j ∈ Finset.range J, ((V.card : ENNReal)⁻¹ * pexp P (f j)) / width b r j := by
      apply Finset.sum_le_sum; intro j _; apply ENNReal.div_le_div_right
      exact single_to_full I A₀ δ V G term N _ _ ends
    _ = (V.card : ENNReal)⁻¹ * pexp P (fun q => ∑ j ∈ Finset.range J, f j q / width b r j) := by
      simp only [div_eq_mul_inv,mul_assoc,expScale,← Finset.mul_sum,expFinSum]
    _ ≤ (V.card : ENNReal)⁻¹ * pexp P (fun q => (3 / (r:ENNReal)) * totalProbes q.2) := by
      apply mul_le_mul_of_nonneg_left _ bot_le; unfold pexp
      exact ENNReal.tsum_le_tsum fun q => mul_le_mul_of_nonneg_left (sample q) bot_le
    _ = _ := by
      simp_rw [mul_comm (3/(r:ENNReal)) (totalProbes _ : ENNReal),← expScale]; dsimp [P]; ac_rfl
end
end MixedORAM.PublicRead
end
noncomputable section
namespace MixedORAM.PublicRead
private theorem strip_incidence (uv : ℕ × ℕ) (r : ℕ) (hr : 0<r) (k : ℕ) (hk : k≤r) (J : ℕ) (b : ℕ) (hb : 0<b) :
    let charge (s : ℕ) := (incidence (k*s) s uv : ℝ) / s
    let S := ∑ j ∈ Finset.range J, charge (b*(r+1)^j)
    S ≤ 3 ∧ S ≤ 2*((uv.2-uv.1:ℕ):ℝ)/b := by
  let charge (s : ℕ) := (incidence (k*s) s uv : ℝ) / s
  change (∑ j ∈ Finset.range J, charge (b*(r+1)^j)) ≤ 3 ∧ _
  induction J generalizing b with
  | zero => simp; positivity
  | succ J ih =>
    let B := b*(r+1)
    have bpos : (0:ℝ) < b := by exact_mod_cast hb
    have Bpos : 0<B := Nat.mul_pos hb (Nat.succ_pos _)
    have Bpos' : (0:ℝ)<B := by exact_mod_cast Bpos
    have twice : 2*b ≤ B := by dsimp [B]; nlinarith
    have twice' : 2*(b:ℝ) ≤ B := by exact_mod_cast twice
    have shift (j : ℕ) : b*(r+1)^(j+1) = B*(r+1)^j := by dsimp [B]; rw [pow_succ]; ring
    change (∑ j ∈ Finset.range (J+1), charge (b*(r+1)^j)) ≤ 3 ∧
      (∑ j ∈ Finset.range (J+1), charge (b*(r+1)^j)) ≤ _
    simp only [Finset.sum_range_succ',shift,pow_zero,mul_one]
    obtain ⟨h3,hgap⟩ := ih B Bpos
    change (∑ j ∈ Finset.range J, charge (B*(r+1)^j)) ≤ 2*((uv.2-uv.1:ℕ):ℝ)/B at hgap
    have inc := incidence_bound (k*b) b uv
    have a : charge b ≤ 1 := (div_le_one bpos).mpr (by exact_mod_cast (inc.trans (by omega : _ ≤ b)))
    have v : charge b ≤ ((uv.2-uv.1:ℕ):ℝ)/b := by
      apply div_le_div_of_nonneg_right _ bpos.le
      exact_mod_cast (inc.trans (by omega : _ ≤ uv.2-uv.1))
    constructor
    · by_cases far : B ≤ uv.2-uv.1
      · have eq : k*b+b≤B := by dsimp [B]; nlinarith [Nat.mul_le_mul_right b hk]
        have z : incidence (k*b) b uv=0 := by omega
        simpa [charge,z] using h3
      · have hnear : ((uv.2-uv.1:ℕ):ℝ) ≤ B := by exact_mod_cast (Nat.le_of_not_ge far)
        have bound : 2*((uv.2-uv.1:ℕ):ℝ)/B ≤ 2 := (div_le_iff₀ Bpos').mpr (by linarith)
        linarith
    · have bound : 2*((uv.2-uv.1:ℕ):ℝ)/B ≤ ((uv.2-uv.1:ℕ):ℝ)/b := by
        rw [div_le_div_iff₀ Bpos' bpos]; nlinarith [mul_le_mul_of_nonneg_left twice' (Nat.cast_nonneg (uv.2-uv.1) : (0:ℝ) ≤ _)]
      rw [mul_div_assoc,two_mul]; exact add_le_add (hgap.trans bound) v


theorem strip_endpoint_charge (V : Finset ℕ) (t v r k J b : ℕ) (hr : 0<r) (hb : 0<b) (hk : k≤r) :
    ∑ j ∈ Finset.range J, (let s := span b r j
      (((V.filter (fun e => inEpoch e (k*s) s t ∧ inYounger e (k*s) v)).card : ℝ) / s)) ≤ 3 := by
  apply le_trans _ (strip_incidence (t,v) r hr k hk J b hb).1
  apply Finset.sum_le_sum; intro j _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast endpoint_incidence V _ _ t v
theorem strip_trace_budget {a w : ℕ} (xs : List (StepRecord a w)) (V : Finset ℕ)
    (r k J b : ℕ) (hr : 0<r) (hb : 0<b) (hk : k≤r) :
    ∑ j ∈ Finset.range J, (∑ e ∈ V, (edgesE e (k*span b r j) (span b r j) (traceOf xs) : ℝ)) /
      span b r j ≤ 3 * totalProbes xs := by
  have H := list_budget (Finset.range J) V (fun j => k*span b r j) (span b r) 3
    (fun t v => strip_endpoint_charge V t v r k J b hr hb hk) (depEdges (traceOf xs))
  exact H.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast edgeCount xs) (by positivity))

section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
theorem strip_workload_budget (N r k J b : ℕ) (hr : 0<r) (hb : 0<b) (hk : k≤r)
    (ends : ∀ e ∈ V, e ≤ N) :
    ∑ j ∈ Finset.range J, termMass I A₀ δ V G term
      (fun e _ xs => ecost e (k*span b r j) (span b r j) xs) / span b r j ≤
      (V.card : ENNReal)⁻¹ * 3 * pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal)) := by
  let P := workExec I A₀ δ N
  let f (j : ℕ) (q : List (Request n w) × List (StepRecord a w)) :=
    ∑ e ∈ V, ecost e (k*span b r j) (span b r j) q.2
  have sample (q : List (Request n w) × List (StepRecord a w)) :
      ∑ j ∈ Finset.range J, f j q / span b r j ≤ (3:ENNReal) * totalProbes q.2 := by
    have hw (j : ℕ) : 0 < ((span b r j):ℝ) := by dsimp [width,span]; positivity
    have H := ENNReal.ofReal_le_ofReal (strip_trace_budget q.2 V r k J b hr hb hk)
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)] at H
    have castSum (j : ℕ) := ENNReal.ofReal_sum_of_nonneg (s:=V) (fun e _ =>
      (Nat.cast_nonneg (edgesE e (k*span b r j) (span b r j) (traceOf q.2)) : (0:ℝ) ≤ _))
    simp only [ENNReal.ofReal_div_of_pos (hw _),castSum] at H
    simpa only [ENNReal.ofReal_div_of_pos (by exact_mod_cast hr : (0:ℝ)<r),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast,f,ecost] using H
  calc
    _ ≤ ∑ j ∈ Finset.range J, ((V.card : ENNReal)⁻¹ * pexp P (f j)) / span b r j := by
      apply Finset.sum_le_sum; intro j _; apply ENNReal.div_le_div_right
      exact single_to_full I A₀ δ V G term N _ _ ends
    _ = (V.card : ENNReal)⁻¹ * pexp P (fun q => ∑ j ∈ Finset.range J, f j q / span b r j) := by
      simp only [div_eq_mul_inv,mul_assoc,expScale,← Finset.mul_sum,expFinSum]
    _ ≤ (V.card : ENNReal)⁻¹ * pexp P (fun q => (3:ENNReal) * totalProbes q.2) := by
      apply mul_le_mul_of_nonneg_left _ bot_le; unfold pexp
      exact ENNReal.tsum_le_tsum fun q => mul_le_mul_of_nonneg_left (sample q) bot_le
    _ = _ := by
      simp_rw [mul_comm (3:ENNReal) (totalProbes _ : ENNReal),← expScale]; dsimp [P]; ac_rfl
end
end MixedORAM.PublicRead
end

set_option autoImplicit false
namespace MixedORAM.PublicRead
/-- Optimizing the integer branching factor and the number of complete scales. -/
theorem branching_log_tradeoff {c K : ℝ} (hc : 0<c) (hK : 0<K) :
    ∃ c₁ : ℝ, 0<c₁ ∧ ∀ (b ω : ℕ) (x y : ℝ), 0<b → 2*b≤ω → 0≤x → c≤y →
      (∀ r J : ℕ, 0<r → b*(r+1)^J ≤ ω → J*c ≤ y+K*x/r) →
      c₁*Real.logb 2 (2+(ω:ℝ)/b) ≤ y*Real.logb 2 (2+x/y) := by
  let F := 1+Real.logb 2 (K+2)
  have hF : 0<F := by dsimp [F]; have := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : 1≤K+2); linarith
  refine ⟨c/(6*F),by positivity,?_⟩
  intro b ω x y hb hω hx hy grid
  have hy' : 0<y := hc.trans_le hy
  let r := ⌊K*x/y⌋₊ + 1
  have hr : 0<r := Nat.succ_pos _
  have rlow : K*x/y ≤ (r:ℝ) := (Nat.lt_floor_add_one _).le.trans_eq (by simp [r])
  have rup : (r:ℝ)+1 ≤ K*(x/y)+2 := by
    have h := Nat.floor_le (by positivity : 0≤K*x/y)
    simp only [r,Nat.cast_add,Nat.cast_one]; linarith [show K*x/y=K*(x/y) by ring]
  let J := Nat.log (r+1) (ω/b)
  have hdiv : 0 < ω/b := Nat.div_pos (by omega) hb
  have fits : b*(r+1)^J ≤ ω :=
    (Nat.mul_le_mul_left b (Nat.pow_log_le_self _ hdiv.ne')).trans (Nat.mul_div_le ω b)
  have next : ω < b*(r+1)^(J+1) := by
    have h := Nat.lt_pow_succ_log_self (by omega : 1<r+1) (ω/b)
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hb).mp h
  have est := grid r J hr fits
  have rr : (0:ℝ)<r := by exact_mod_cast hr
  have jcost : (J:ℝ)*c ≤ 2*y := by
    have h1 := (div_le_iff₀ hy').mp rlow
    have h2 : K*x/r ≤ y := (div_le_iff₀ rr).mpr (by linarith)
    linarith
  let L := Real.logb 2 (2+x/y)
  have hL : 1 ≤ L := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by have := div_nonneg hx hy'.le; linarith)
  have baseBound : Real.logb 2 ((r:ℝ)+1) ≤ F*L := by
    have h : (r:ℝ)+1 ≤ (K+2)*(2+x/y) := by nlinarith [div_nonneg hx hy'.le]
    have H := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
    rw [Real.logb_mul (by positivity) (by positivity)] at H
    have hlog := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : 1≤K+2)
    change _ ≤ (1+Real.logb 2 (K+2))*L
    change _ ≤ Real.logb 2 (K+2)+L at H
    nlinarith [mul_nonneg hlog (sub_nonneg.mpr hL)]
  have bx : (0:ℝ)<b := by exact_mod_cast hb
  have ratio : (ω:ℝ)/b ≤ ((r:ℝ)+1)^(J+1) := by
    apply (div_le_iff₀ bx).mpr
    rw [mul_comm]; exact_mod_cast next.le
  have big : 1 ≤ ((r:ℝ)+1)^(J+1) := one_le_pow₀ (by linarith)
  have top : Real.logb 2 (2+(ω:ℝ)/b) ≤ 2+((J:ℝ)+1)*(F*L) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : 0<2+(ω:ℝ)/b)
      (by linarith : 2+(ω:ℝ)/b ≤ 4*((r:ℝ)+1)^(J+1))
    rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_pow] at h
    have four : Real.logb 2 4=2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [four,Nat.cast_add,Nat.cast_one] at h
    exact h.trans (by gcongr)
  have Fone : 1≤F := by dsimp [F]; have := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : 1≤K+2); linarith
  have FL : 1≤F*L := one_le_mul_of_one_le_of_one_le Fone hL
  have good : ((J:ℝ)+3)*c ≤ 5*y := by linarith
  have top' : Real.logb 2 (2+(ω:ℝ)/b) ≤ ((J:ℝ)+3)*(F*L) := by nlinarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ c*(((J:ℝ)+3)*(F*L)) := mul_le_mul_of_nonneg_left top' hc.le
    _ = (((J:ℝ)+3)*c)*(F*L) := by ring
    _ ≤ (5*y)*(F*L) := mul_le_mul_of_nonneg_right good (by positivity)
    _ ≤ _ := by change _ ≤ y*L*(6*F); nlinarith [mul_pos hy' (by positivity : 0<F*L)]
end MixedORAM.PublicRead
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
local notation "T" => termExp I A₀ δ V G term
local notation "Y" => T (fun e _ xs => (terminalProbes e xs : ENNReal))

private theorem strip_normalized {N b r k J : ℕ} {η d g : ℝ} (hb : 0<b) (hr : 0<r) (hk : k≤r)
    (hN : 0<N) (ends : ∀ e ∈ V, e≤N) (dense : (N:ℝ) ≤ 4*V.card)
    (hg : 0<g) (hη : 0<η) (hd : 0<d) (good : ENNReal.ofReal g ≤ termProbG I A₀ δ V G term) :
    ∑ j : Fin J, (let l := b*(r+1)^(j:ℕ)
      T (fun e _ xs => (edgesE e (k*l) l (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*d*l)) ≤
      ENNReal.ofReal (12/(g*η))*(TN I A₀ δ N/ENNReal.ofReal d) := by
  let l (i : ℕ) := b*(r+1)^i
  let s (i : ℕ) := k*l i
  change ∑ i : Fin J, T (fun e _ xs => (edgesE e (s i) (l i) (traceOf xs) : ENNReal)) /
      ENNReal.ofReal (η*d*l i) ≤ _
  let mass (j : ℕ) := termMass I A₀ δ V G term (fun e _ xs => (edgesE e (s j) (l j) (traceOf xs) : ENNReal))
  let p := termProbG I A₀ δ V G term
  let P := pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal))
  have geom : ∑ j ∈ Finset.range J, mass j / l j ≤ (V.card:ENNReal)⁻¹ * 3 * P :=
    strip_workload_budget I A₀ δ V G term N r k J b hr hb hk ends
  have invmul {a b : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : (a*b)⁻¹ = a⁻¹*b⁻¹ := ENNReal.mul_inv (Or.inr hb) (Or.inl ha)
  have prob (i : ℕ) : T (fun e _ xs => (edgesE e (s i) (l i) (traceOf xs) : ENNReal)) /
      ENNReal.ofReal (η*d*l i) = mass i / l i * (p⁻¹*(ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹) := by
    simp only [termExp,ENNReal.ofReal_mul (mul_pos hη hd).le,ENNReal.ofReal_mul hη.le,ENNReal.ofReal_natCast,
      div_eq_mul_inv, mass,p]
    rw [invmul (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _),
      invmul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    ring
  simp_rw [prob]; rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun i => mass i / l i)]
  have hv : V.card ≠ 0 := by
    have h : N≤4*V.card := by exact_mod_cast dense
    omega
  have hratio : (V.card:ENNReal)⁻¹*N ≤ 4 := by
    rw [mul_comm,← div_eq_mul_inv]
    apply (ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hv)) (Or.inl (ENNReal.natCast_ne_top _))).mpr
    exact_mod_cast dense
  have norm : TN I A₀ δ N * N=P := ENNReal.div_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)
  have massBound := mul_le_mul_of_nonneg_right geom (show 0≤p⁻¹*(ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹ from bot_le)
  refine massBound.trans ?_
  rw [← norm,ENNReal.ofReal_div_of_pos (mul_pos hg hη),ENNReal.ofReal_mul hg.le,ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv,invmul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  calc
    _ = ((V.card:ENNReal)⁻¹*N)*3*p⁻¹*((ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹*TN I A₀ δ N) := by ring
    _ ≤ 4*3*(ENNReal.ofReal g)⁻¹*((ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹*TN I A₀ δ N) := by
      gcongr
    _ = _ := by ring
set_option maxHeartbeats 350000 in
theorem strip_grid_bound {N ω b r J : ℕ} {c η d g : ℝ} (hb : 0<b) (hr : 0<r) (hN : 0<N)
    (fit : b*(r+1)^J ≤ ω) (ends : ∀ e ∈ V, e≤N) (dense : (N:ℝ) ≤ 4*V.card)
    (hg : 0<g) (hη : 0<η) (hd : 0<d) (good : ENNReal.ofReal g ≤ termProbG I A₀ δ V G term)
    (epochs : ∀ s ℓ : ℕ, b ≤ ℓ → s+ℓ ≤ ω → ENNReal.ofReal c ≤
      T (fun e _ xs => (edgesD e s ℓ (traceOf xs) : ENNReal)) +
      T (fun e _ xs => (edgesE e s ℓ (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*d*ℓ)) :
    r*J*ENNReal.ofReal c ≤ Y + r*(ENNReal.ofReal (12/(g*η))*(TN I A₀ δ N/ENNReal.ofReal d)) := by
  let B (i : ℕ) := b*(r+1)^i
  let s (i : Fin r × Fin J) := (i.1.val+1)*B i.2
  let l (i : Fin r × Fin J) := B i.2
  have mono : Monotone B := fun i j h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have low (i : Fin r × Fin J) : B i.2 ≤ s i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have endBound (i : Fin r × Fin J) : s i+l i ≤ B (i.2.val+1) := by
    have h : i.1.val+2 ≤ r+1 := by have := i.1.isLt; omega
    calc
      _ = (i.1.val+2)*B i.2 := by dsimp [s,l]; ring
      _ ≤ (r+1)*B i.2 := Nat.mul_le_mul_right _ h
      _ = _ := by dsimp [B]; rw [pow_succ]; ring
  have sep (i j : Fin r × Fin J) (lt : i.2<j.2) : s i+l i ≤ s j :=
    (endBound i).trans ((mono (Nat.succ_le_of_lt lt)).trans (low j))
  have same (i j : Fin r × Fin J) (eq : i.2=j.2) (lt : i.1<j.1) : s i+l i ≤ s j := by
    have h : i.1.val+2 ≤ j.1.val+1 := by change i.1.val<j.1.val at lt; omega
    calc
      _ = (i.1.val+2)*B j.2 := by dsimp [s,l]; rw [eq]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have disj (e t : ℕ) (i j : Fin r × Fin J) (hi : inEpoch e (s i) (l i) t)
      (hj : inEpoch e (s j) (l j) t) : i=j := by
    have ov1 : s i+l i > s j := by unfold inEpoch at *; omega
    have ov2 : s j+l j > s i := by unfold inEpoch at *; omega
    rcases lt_trichotomy i.2 j.2 with lt|eq|gt
    · exact False.elim ((not_lt_of_ge (sep i j lt)) ov1)
    · rcases lt_trichotomy i.1 j.1 with lt|eq'|gt
      · exact False.elim ((not_lt_of_ge (same i j eq lt)) ov1)
      · exact Prod.ext eq' eq
      · exact False.elim ((not_lt_of_ge (same j i eq.symm gt)) ov2)
    · exact False.elim ((not_lt_of_ge (sep j i gt)) ov2)
  have per (i : Fin r × Fin J) := epochs (s i) (l i)
    (show b ≤ l i by simpa [B,l] using (mono (Nat.zero_le i.2.val)))
    ((endBound i).trans ((mono (Nat.succ_le_of_lt i.2.isLt)).trans fit))
  have H := epoch_family_tradeoff (ι:=Fin r × Fin J) I A₀ δ V G term s l
    (fun i => ENNReal.ofReal (η*d*l i)) (ENNReal.ofReal c) disj per
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at H
  apply H.trans; apply add_le_add_right
  let f (i : Fin r × Fin J) := T (fun e _ xs => (edgesE e (s i) (l i) (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*d*l i)
  change ∑ i, f i ≤ _
  rw [Fintype.sum_prod_type f]
  calc
    _ ≤ ∑ _ : Fin r, ENNReal.ofReal (12/(g*η))*(TN I A₀ δ N/ENNReal.ofReal d) := by
      apply Finset.sum_le_sum; intro k _
      exact strip_normalized I A₀ δ V G term (N:=N) (b:=b) (r:=r) (k:=k.val+1) (J:=J)
        (η:=η) (d:=d) (g:=g) hb hr (Nat.succ_le_of_lt k.isLt) hN ends dense hg hη hd good
    _ = _ := by simp
end
end MixedORAM.PublicRead
end
set_option autoImplicit false
noncomputable section
namespace MixedORAM.PublicRead
section
variable {n w m a : ℕ} (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
    (V : Finset ℕ) (G : ℕ → List (Request n w) → Prop)
    (term : ℕ → List (Request n w) → PMF (List (Request n w)))
local notation "T" => termExp I A₀ δ V G term
local notation "Y" => T (fun e _ xs => (terminalProbes e xs : ENNReal))

theorem scale_grid_bound {N ω b r J : ℕ} {c η d g : ℝ} (hb : 0<b) (hr : 0<r) (hN : 0<N)
    (fit : b*(r+1)^J ≤ ω) (ends : ∀ e ∈ V, e≤N) (dense : (N:ℝ) ≤ 4*V.card)
    (hg : 0<g) (hη : 0<η) (hd : 0<d) (good : ENNReal.ofReal g ≤ termProbG I A₀ δ V G term)
    (epochs : ∀ s ℓ : ℕ, b ≤ ℓ → s+ℓ ≤ ω → ENNReal.ofReal c ≤
      T (fun e _ xs => (edgesD e s ℓ (traceOf xs) : ENNReal)) +
      T (fun e _ xs => (edgesE e s ℓ (traceOf xs) : ENNReal)) / ENNReal.ofReal (η*d*ℓ)) :
    J*ENNReal.ofReal c ≤ Y + ENNReal.ofReal (12/(g*η))*(TN I A₀ δ N/ENNReal.ofReal d)/r := by
  let s (i : ℕ) := b*(r+1)^i
  let l (i : ℕ) := r*s i
  have adjacent (i : ℕ) : s i+l i=s (i+1) := by dsimp [l,s]; rw [pow_succ]; ring
  have mono : Monotone s := fun i j h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have disj (e t : ℕ) (i j : Fin J) (hi : inEpoch e (s i) (l i) t) (hj : inEpoch e (s j) (l j) t) : i=j := by
    apply Fin.ext; by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have H := mono (Nat.succ_le_of_lt h)
      have H' : s i+l i ≤ s j := (adjacent i).le.trans H
      unfold inEpoch at *; omega
    · have H := mono (Nat.succ_le_of_lt h)
      have H' : s j+l j ≤ s i := (adjacent j).le.trans H
      unfold inEpoch at *; omega
  have low (i : Fin J) : b ≤ l i := by
    have h : s 0 ≤ s i := mono (Nat.zero_le _)
    simp only [s,pow_zero,mul_one] at h
    exact h.trans (Nat.le_mul_of_pos_left _ hr)
  have per (i : Fin J) := epochs (s i) (l i)
    (low i)
    ((adjacent i).le.trans ((mono (Nat.succ_le_of_lt i.isLt)).trans fit))
  have H := epoch_family_tradeoff I A₀ δ V G term (fun i : Fin J => s i) (fun i => l i)
    (fun i => ENNReal.ofReal (η*d*l i)) (ENNReal.ofReal c) disj per
  simp only [Fintype.card_fin] at H
  apply H.trans; apply add_le_add_right
  let mass (j : ℕ) := termMass I A₀ δ V G term (fun e _ xs => (edgesE e (s j) (l j) (traceOf xs) : ENNReal))
  let p := termProbG I A₀ δ V G term
  let P := pexp (workExec I A₀ δ N) (fun q => (totalProbes q.2 : ENNReal))
  have geom : ∑ j ∈ Finset.range J, mass j / l j ≤ (V.card:ENNReal)⁻¹ * (3/r) * P :=
    geometric_workload_budget I A₀ δ V G term N r J b hr hb ends
  have invmul {a b : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : (a*b)⁻¹ = a⁻¹*b⁻¹ := ENNReal.mul_inv (Or.inr hb) (Or.inl ha)
  have prob (i : ℕ) : T (fun e _ xs => (edgesE e (s i) (l i) (traceOf xs) : ENNReal)) /
      ENNReal.ofReal (η*d*l i) = mass i / l i * (p⁻¹*(ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹) := by
    simp only [termExp,ENNReal.ofReal_mul (mul_pos hη hd).le,ENNReal.ofReal_mul hη.le,ENNReal.ofReal_natCast,
      div_eq_mul_inv, mass,p]
    rw [invmul (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _),
      invmul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    ring
  simp_rw [prob]; rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun i => mass i / l i)]
  have hv : V.card ≠ 0 := by
    have h : N≤4*V.card := by exact_mod_cast dense
    omega
  have hratio : (V.card:ENNReal)⁻¹*N ≤ 4 := by
    rw [mul_comm,← div_eq_mul_inv]
    apply (ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hv)) (Or.inl (ENNReal.natCast_ne_top _))).mpr
    exact_mod_cast dense
  have norm : TN I A₀ δ N * N=P := ENNReal.div_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)
  have massBound := mul_le_mul_of_nonneg_right geom (show 0≤p⁻¹*(ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹ from bot_le)
  refine massBound.trans ?_
  rw [← norm,ENNReal.ofReal_div_of_pos (mul_pos hg hη),ENNReal.ofReal_mul hg.le,ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv,invmul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  calc
    _ = ((V.card:ENNReal)⁻¹*N)*3*p⁻¹*((ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹*(r:ENNReal)⁻¹*TN I A₀ δ N) := by ring
    _ ≤ 4*3*(ENNReal.ofReal g)⁻¹*((ENNReal.ofReal η)⁻¹*(ENNReal.ofReal d)⁻¹*(r:ENNReal)⁻¹*TN I A₀ δ N) := by
      gcongr
    _ = _ := by ring
end
end MixedORAM.PublicRead
end
set_option autoImplicit false
namespace MixedORAM.PublicRead

theorem lemma_A_6_first_tradeoff (c η g : ℝ) (hc : 0 < c) (hη : 0 < η) (hg : 0 < g) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ 
      ∀ (n w m a : ℕ) (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
        (N ω ℓ₀ : ℕ) (V : Finset ℕ) (G₀ : ℕ → List (Request n w) → Prop)
        (term : ℕ → List (Request n w) → PMF (List (Request n w))) (d : ℝ),
        1 ≤ ℓ₀ → 2 * ℓ₀ ≤ ω → (∀ e ∈ V, ω ≤ e ∧ e ≤ N) → (N : ℝ) ≤ 4 * V.card →
        ENNReal.ofReal g ≤ termProbG I A₀ δ V G₀ term →
        (∀ (e : ℕ) (u : List (Request n w)), ∀ τ ∈ (term e u).support, τ.length ≤ 2) →
        0 < d →
        (∀ s ℓ : ℕ, ℓ₀ ≤ ℓ → s + ℓ ≤ ω →
          ENNReal.ofReal c ≤
            termExp I A₀ δ V G₀ term (fun e _ res => (edgesD e s ℓ (traceOf res) : ENNReal)) +
              termExp I A₀ δ V G₀ term (fun e _ res => (edgesE e s ℓ (traceOf res) : ENNReal)) /
                ENNReal.ofReal (η * d * ℓ)) →
        let Y : ENNReal :=
          termExp I A₀ δ V G₀ term (fun e _ res => (terminalProbes e res : ENNReal))
        let X : ENNReal := TN I A₀ δ N / ENNReal.ofReal d
        let hstar : ℝ := Real.logb 2 (2 + (ω : ℝ) / ℓ₀)
        ENNReal.ofReal c ≤ Y ∧
          (Y = ⊤ ∨ X = ⊤ ∨ c₁ * hstar ≤ Y.toReal * Real.logb 2 (2 + X.toReal / Y.toReal)) := by
  let K := 12/(g*η)
  obtain ⟨c₁,hc₁,opt⟩ := branching_log_tradeoff hc (show 0<K by dsimp [K]; positivity)
  refine ⟨c₁,hc₁,?_⟩
  intro n w m a I A₀ δ N ω b V G term d hb hω ends dense good _ hd epochs
  let Y := termExp I A₀ δ V G term (fun e _ res => (terminalProbes e res : ENNReal))
  let X := TN I A₀ δ N / ENNReal.ofReal d
  have lower := terminal_lower_of_epoch I A₀ δ V G term (by omega : b≤ω) epochs
  refine ⟨lower,?_⟩
  by_cases hy : Y=⊤
  · exact Or.inl hy
  by_cases hx : X=⊤
  · exact Or.inr (Or.inl hx)
  refine Or.inr (Or.inr ?_)
  have den : N≤4*V.card := by exact_mod_cast dense
  have hN : 0<N := by
    by_contra! h
    have hempty : V = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro e he
      have := ends e he; omega
    have bad : termProbG I A₀ δ V G term = 0 := by simp [hempty,termProbG,termMass]
    rw [bad] at good
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hg)) good
  have ylb := ENNReal.toReal_mono hy lower
  rw [ENNReal.toReal_ofReal hc.le] at ylb
  apply opt b ω X.toReal Y.toReal hb hω ENNReal.toReal_nonneg ylb
  intro r J hr fits
  have grid := scale_grid_bound I A₀ δ V G term hb hr hN fits (fun e he => (ends e he).2) dense hg hη hd good epochs
  change (J:ENNReal)*ENNReal.ofReal c ≤ Y+ENNReal.ofReal K*X/r at grid
  have finite : Y+ENNReal.ofReal K*X/r ≠ ⊤ := by finiteness
  have h := ENNReal.toReal_mono finite grid
  rw [ENNReal.toReal_add hy (by finiteness)] at h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (show 0 ≤ K by dsimp [K]; positivity),ENNReal.toReal_natCast] using h
end MixedORAM.PublicRead
namespace MixedORAM.PublicRead

theorem lemma_A_6 (c η g : ℝ) (hc : 0 < c) (hη : 0 < η) (hg : 0 < g) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (n w m a : ℕ) (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
        (N ω ℓ₀ : ℕ) (V : Finset ℕ) (G₀ : ℕ → List (Request n w) → Prop)
        (term : ℕ → List (Request n w) → PMF (List (Request n w))) (d : ℝ),
        1 ≤ ℓ₀ → 2 * ℓ₀ ≤ ω → (∀ e ∈ V, ω ≤ e ∧ e ≤ N) → (N : ℝ) ≤ 4 * V.card →
        ENNReal.ofReal g ≤ termProbG I A₀ δ V G₀ term →
        (∀ (e : ℕ) (u : List (Request n w)), ∀ τ ∈ (term e u).support, τ.length ≤ 2) →
        0 < d →
        (∀ s ℓ : ℕ, ℓ₀ ≤ ℓ → s + ℓ ≤ ω →
          ENNReal.ofReal c ≤
            termExp I A₀ δ V G₀ term (fun e _ res => (edgesD e s ℓ (traceOf res) : ENNReal)) +
              termExp I A₀ δ V G₀ term (fun e _ res => (edgesE e s ℓ (traceOf res) : ENNReal)) /
                ENNReal.ofReal (η * d * ℓ)) →
        let Y : ENNReal :=
          termExp I A₀ δ V G₀ term (fun e _ res => (terminalProbes e res : ENNReal))
        let X : ENNReal := TN I A₀ δ N / ENNReal.ofReal d
        let hstar : ℝ := Real.logb 2 (2 + (ω : ℝ) / ℓ₀)
        ENNReal.ofReal c ≤ Y ∧
          (Y = ⊤ ∨ X = ⊤ ∨ c₁ * hstar ≤ Y.toReal * Real.logb 2 (2 + X.toReal / Y.toReal)) ∧
          (ENNReal.ofReal c₀ ≤ X → X = ⊤ ∨ Y = ⊤ ∨ c₂ * hstar ≤ Phi X.toReal Y.toReal) := by
  obtain ⟨c₁,hc₁,first⟩ := lemma_A_6_first_tradeoff c η g hc hη hg
  refine ⟨c₁,hc₁,?_⟩
  intro c₀ hc₀
  let K := 12/(g*η)
  have hK : 0<K := by dsimp [K]; positivity
  let A := K+c/c₀
  have hA : 0<A := by dsimp [A]; positivity
  have hAK : K ≤ A := by dsimp [A]; linarith [div_pos hc hc₀]
  have hAc : c/A ≤ c₀ := by
    apply (div_le_iff₀ hA).mpr
    have eq := div_mul_cancel₀ c hc₀.ne'
    dsimp [A]; nlinarith [mul_pos hc₀ hK]
  obtain ⟨c',hc',opt⟩ := branching_log_tradeoff (div_pos hc hA) (one_div_pos.mpr hA)
  refine ⟨min c₁ c',lt_min hc₁ hc',?_⟩
  intro n w m a I A₀ δ N ω b V G term d hb hω ends dense good short hd epochs
  obtain ⟨lower,one⟩ := first n w m a I A₀ δ N ω b V G term d hb hω ends dense good short hd epochs
  refine ⟨lower,one,?_⟩
  let Y := termExp I A₀ δ V G term (fun e _ res => (terminalProbes e res : ENNReal))
  let X := TN I A₀ δ N / ENNReal.ofReal d
  intro hstart
  by_cases hx : X=⊤
  · exact Or.inl hx
  by_cases hy : Y=⊤
  · exact Or.inr (Or.inl hy)
  refine Or.inr (Or.inr ?_)
  have xlb := ENNReal.toReal_mono hx hstart
  rw [ENNReal.toReal_ofReal hc₀.le] at xlb
  have ylb := ENNReal.toReal_mono hy lower
  rw [ENNReal.toReal_ofReal hc.le] at ylb
  change c ≤ Y.toReal at ylb
  change c₀ ≤ X.toReal at xlb
  have xpos := hc₀.trans_le xlb
  have ypos := hc.trans_le ylb
  let H := Real.logb 2 (2+(ω:ℝ)/b)
  change min c₁ c' * H ≤ Phi X.toReal Y.toReal
  have hH : 0≤H := Real.logb_nonneg (by norm_num) (by have := div_nonneg (Nat.cast_nonneg ω : (0:ℝ)≤_) (Nat.cast_nonneg b); linarith)
  by_cases order : Y.toReal ≤ X.toReal
  · rw [Phi,if_neg (not_or.mpr ⟨xpos.ne',ypos.ne'⟩),min_eq_right order,max_eq_left order]
    have bound := (one.resolve_left hy).resolve_left hx
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hH).trans bound
  have rev := le_of_not_ge order
  rw [Phi,if_neg (not_or.mpr ⟨xpos.ne',ypos.ne'⟩),min_eq_left rev,max_eq_right rev]
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hH).trans
  apply opt b ω Y.toReal X.toReal hb hω ENNReal.toReal_nonneg (hAc.trans xlb)
  intro r J hr fits
  have hN : 0<N := by
    by_contra! h
    have hempty : V = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro e he
      have := ends e he; omega
    have bad : termProbG I A₀ δ V G term = 0 := by simp [hempty,termProbG,termMass]
    rw [bad] at good
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hg)) good
  have grid := strip_grid_bound I A₀ δ V G term hb hr hN fits (fun e he => (ends e he).2) dense hg hη hd good epochs
  change (r:ENNReal)*J*ENNReal.ofReal c ≤ Y+r*(ENNReal.ofReal K*X) at grid
  have finite : Y+r*(ENNReal.ofReal K*X) ≠ ⊤ := by finiteness
  have h := ENNReal.toReal_mono finite grid
  rw [ENNReal.toReal_add hy (by finiteness)] at h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hc.le,ENNReal.toReal_ofReal hK.le] at h
  have rr : (0:ℝ)<r := by exact_mod_cast hr
  have hkx := mul_le_mul_of_nonneg_right hAK xpos.le
  field_simp [hA.ne',rr.ne']
  nlinarith [mul_le_mul_of_nonneg_left hkx rr.le]

end MixedORAM.PublicRead


open MixedORAM.PublicRead
noncomputable section
theorem solution (c η g : ℝ) (hc : 0 < c) (hη : 0 < η) (hg : 0 < g) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (n w m a : ℕ) (I : Impl n w m a) (A₀ : Fin n → BitVec w) (δ : PMF (Request n w))
        (N ω ℓ₀ : ℕ) (V : Finset ℕ) (G₀ : ℕ → List (Request n w) → Prop)
        (term : ℕ → List (Request n w) → PMF (List (Request n w))) (d : ℝ),
        1 ≤ ℓ₀ → 2 * ℓ₀ ≤ ω → (∀ e ∈ V, ω ≤ e ∧ e ≤ N) → (N : ℝ) ≤ 4 * V.card →
        ENNReal.ofReal g ≤ termProbG I A₀ δ V G₀ term →
        (∀ (e : ℕ) (u : List (Request n w)), ∀ τ ∈ (term e u).support, τ.length ≤ 2) →
        0 < d →
        (∀ s ℓ : ℕ, ℓ₀ ≤ ℓ → s + ℓ ≤ ω →
          ENNReal.ofReal c ≤
            termExp I A₀ δ V G₀ term (fun e _ res => (edgesD e s ℓ (traceOf res) : ENNReal)) +
              termExp I A₀ δ V G₀ term (fun e _ res => (edgesE e s ℓ (traceOf res) : ENNReal)) /
                ENNReal.ofReal (η * d * ℓ)) →
        let Y : ENNReal :=
          termExp I A₀ δ V G₀ term (fun e _ res => (terminalProbes e res : ENNReal))
        let X : ENNReal := TN I A₀ δ N / ENNReal.ofReal d
        let hstar : ℝ := Real.logb 2 (2 + (ω : ℝ) / ℓ₀)
        ENNReal.ofReal c ≤ Y ∧
          (Y = ⊤ ∨ X = ⊤ ∨ c₁ * hstar ≤ Y.toReal * Real.logb 2 (2 + X.toReal / Y.toReal)) ∧
          (ENNReal.ofReal c₀ ≤ X → X = ⊤ ∨ Y = ⊤ ∨ c₂ * hstar ≤ Phi X.toReal Y.toReal) := by
  apply MixedORAM.PublicRead.lemma_A_6 <;> assumption
end
#print axioms solution
