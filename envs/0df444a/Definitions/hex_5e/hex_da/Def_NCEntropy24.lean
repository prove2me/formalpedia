-- Prove2me | Definitions.hex_5e.hex_da.Def_NCEntropy24
-- name    : NCEntropy24
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:57:27.412785+00:00
-- url     : https://prove2.me/theorems/5eda2b65-0043-57ce-9004-83df40caf78b
-- title:
--   Entropy lost by comparing copies of uniform words
-- statement:
--   Fix a matching of independent uniform words with identical copies. The differences along an executed path determine all its words up to one common shift. The two outside observations determine how much of that shift remains hidden. A cycle leaves one whole word hidden. Summing these widths gives the comparison loss and allows for additional erasures at equality checks.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.LocalOrder, Noncomputability.TargetCredit, Noncomputability.PathCredit, Noncomputability.CopyGraph.

import Definitions.hex_61.hex_22.Def_NCEntropy23

/- Noncomputability.LocalOrder -/
section
/-! # From local pivot choices to a global ordering -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.Test
open Control Survival Sharing Switching Nomination Finset
open scoped Classical

variable {D : Type} {n Δ b : ℕ} (T : Test D b n Δ)

private theorem label_iff (π : Rule b n) (P : Policy n) (s : Aug D n) (i : Fin n) (k : Fin 6) :
    T.labelAt π P s i = some k ↔ T.rawLabel π P s i = some k ∧
      (if P.side k then T.right s.1 (T.σ π s.1.1 i) else T.left s.1 i) = none := by
  unfold labelAt
  cases T.rawLabel π P s i with
  | none => simp
  | some j =>
    by_cases eq : j = k
    · subst j
      simp
    · simp [eq]

variable [Fintype D] {q κ : ℝ} (v : T.Valid q κ)
include v

/-- Mutual nominations fix the opposite endpoint at either end of an arrow. -/
theorem simple (t : Noncomputability.Sampling.Nomination.Trial D n) : Simple (T.arrows t.2) := by
  constructor
  · intro e he f hf eq
    refine Prod.ext eq ?_
    have h := (v.executed t e he).2.2.1
    rw [eq] at h
    exact Sum.inr.inj (h.symm.trans (v.executed t f hf).2.2.1)
  · intro e he f hf eq
    refine Prod.ext ?_ eq
    have h := (v.executed t e he).2.2.2
    rw [eq] at h
    exact Sum.inr.inj (h.symm.trans (v.executed t f hf).2.2.2)

theorem vanished (t : Noncomputability.Sampling.Nomination.Trial D n) (e : Fin n × Fin n) (he : e ∈ T.arrows t.2) :
    T.left t e.1 = none ∧ T.right t e.2 = none := by
  have hx : e.1 ∈ erasedX T.G t := mem_filter.mpr ⟨mem_univ _, e.2, v.executed t e he⟩
  have hy : e.2 ∈ erasedY T.G t := mem_filter.mpr ⟨mem_univ _, e.1, v.executed t e he⟩
  exact ⟨if_pos hx, if_pos hy⟩

/-- A marked arrow lies in a short component. Both endpoints consult the
same policy there. Filtering out visible symbols preserves the pivot label
and can only remove a label from the earlier endpoint. -/
theorem local_order (π : Rule b n) (P : Policy n)
    (h : ∀ (σ : Equiv.Perm (Fin n)) (a c : Widths n) (C : Edges n),
      Simple C → Connected σ C → C.Nonempty → C.card ≤ 3 →
      (∀ e ∈ C, a e.1 = none ∧ c e.2 = none) →
      ∀ i j k, (i,j) ∈ C → P.mark σ a c C i = some k →
      if P.side k then P.label σ a c C (σ.symm j) = some k ∧ earlier (P.label σ a c C i) k
      else P.label σ a c C i = some k ∧ earlier (P.label σ a c C (σ.symm j)) k) :
    (T.experiment π P).valid := by
  intro s
  let σ := T.σ π s.1.1
  let E := T.arrows s.1.2
  change Ordered P.side σ (T.left s.1) (T.right s.1) E (T.labelAt π P s)
    (fun j => T.labelAt π P s (σ.symm j)) (T.tagAt π P s)
  constructor
  · intro i
    simp only [Equiv.symm_apply_apply]
  · intro i k hi hk
    simpa only [hk, Bool.false_eq_true, if_false] using
      ((T.label_iff π P s i k).mp hi).2
  · intro j k hj hk
    have hz := ((T.label_iff π P s (σ.symm j) k).mp hj).2
    change (if P.side k then T.right s.1 (σ (σ.symm j)) else T.left s.1 (σ.symm j)) = none at hz
    simpa only [hk, if_true, Equiv.apply_symm_apply] using hz
  · intro i j k he ht
    let C := T.piece π s.1 i
    have hi : i ∈ ends σ (i,j) := by simp [ends]
    have hv : i ∈ vertices σ E := mem_biUnion.mpr ⟨(i,j),he,hi⟩
    have hc : Component σ E C := cluster_component hv
    have edge : (i,j) ∈ C := hc.closed _ he i hi (cluster_mem hv)
    have hj : σ.symm j ∈ vertices σ C := mem_biUnion.mpr ⟨(i,j),edge,by simp [ends]⟩
    have same : T.piece π s.1 (σ.symm j) = C := component_cluster hc hj
    have hs := T.simple v s.1
    have sc : Simple C :=
      ⟨fun e he f hf => hs.tail e (hc.sub he) f (hc.sub hf),
       fun e he f hf => hs.head e (hc.sub he) f (hc.sub hf)⟩
    have gone : ∀ e ∈ C, T.left s.1 e.1 = none ∧ T.right s.1 e.2 = none :=
      fun e he => T.vanished v s.1 e (hc.sub he)
    change (if C.Nonempty ∧ C.card ≤ 3 then P.mark σ (T.left s.1) (T.right s.1) C i
      else none) = some k at ht
    split at ht
    next short =>
      have step := h σ _ _ C sc hc.conn hc.nonempty short.2 gone i j k edge ht
      have atLabel (u : Fin n) (hu : T.piece π s.1 u = C) (l : Fin 6) :
          T.labelAt π P s u = some l ↔ P.label σ (T.left s.1) (T.right s.1) C u = some l ∧
          (if P.side l then T.right s.1 (σ u) else T.left s.1 u) = none := by
        rw [T.label_iff]
        simp only [rawLabel, hu, if_pos short, σ]
      obtain ⟨hx,hy⟩ := gone (i,j) edge
      split at step
      next side =>
        rw [if_pos side]
        refine ⟨(atLabel _ same k).mpr ⟨step.1, ?_⟩, ?_⟩
        · rw [if_pos side, Equiv.apply_symm_apply]
          exact hy
        · exact fun l hl => step.2 l ((atLabel i rfl l).mp hl).1
      next side =>
        rw [if_neg side]
        refine ⟨(atLabel i rfl k).mpr ⟨step.1, ?_⟩, ?_⟩
        · rw [if_neg side]
          exact hx
        · exact fun l hl => step.2 l ((atLabel _ same l).mp hl).1
    next => contradiction

end Noncomputability.Sampling.Pivot.Test
end
end

/- Noncomputability.TargetCredit -/
section
/-! # The entropy targets summed over the six pivot classes -/

namespace Noncomputability.Sampling.Pivot.Experiment
open Nomination Finset

variable {Ω F : Type} {b n : ℕ}

private theorem missing_fraction (even : 2 ∣ b) (d : Draw b) :
    (missing b d : ℝ) = b * (1 - fraction d.1) := by
  rcases d with ⟨_|⟨_|_⟩,h⟩
  · simp [missing, fraction]
  · have half : 2 * ((b/2 : ℕ) : ℝ) = b := by exact_mod_cast Nat.mul_div_cancel' even
    simp only [missing, fraction, Nat.cast_sub (Nat.div_le_self b 2)]
    linarith only [half]
  · simp [missing, fraction]

variable (P : Experiment Ω F b n 6) (even : 2 ∣ b) (t : Ω) (simple : Simple (P.E t))
include even simple

/-- In each class the selected endpoint determines its edge, so summing
over those endpoints counts every tagged edge exactly once. -/
private theorem target_class (k : Fin 6) :
    P.target k t = ∑ e ∈ P.E t, if P.tag t e.1 = some k then
      (b:ℝ) * credit P.side (P.σ t) (P.a t) (P.c t) (P.tag t) e else 0 := by
  rw [target, I, subset, ← sum_filter]
  have inj : Set.InjOn (if P.side k then Prod.snd else Prod.fst : Fin n × Fin n → Fin n)
      ↑((P.E t).filter fun e => P.tag t e.1 = some k) := by
    intro e he f hf
    split
    · exact simple.head e (mem_filter.mp he).1 f (mem_filter.mp hf).1
    · exact simple.tail e (mem_filter.mp he).1 f (mem_filter.mp hf).1
  rw [sum_image inj]
  refine sum_congr rfl fun e he => ?_
  rw [missing_fraction even]
  cases hs : P.side k <;> simp [credit, (mem_filter.mp he).2, drawAt, draws, perm, hs]

/-- The total target is exactly b times the normalized credit of all
tagged arrows. Untagged arrows contribute zero. -/
theorem target_credit :
    (∑ k, P.target k t) = (b:ℝ) * ∑ e ∈ P.E t,
      credit P.side (P.σ t) (P.a t) (P.c t) (P.tag t) e := by
  simp_rw [P.target_class even t simple]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  cases h : P.tag t e.1 <;> simp [credit, h]

end Noncomputability.Sampling.Pivot.Experiment
end

/- Noncomputability.PathCredit -/
section
/-! # Counting the actual pivot widths on every supported trial -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

theorem credit_nonneg (side : Fin 6 → Bool) (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (tag : Ranks n 6) (e : Fin n × Fin n) : 0 ≤ credit side σ a c tag e := by
  have le (p : Option Bool) : fraction p ≤ 1 := by
    rcases p with _|(_|_) <;> norm_num [fraction]
  unfold credit
  split
  · exact le_rfl
  · exact sub_nonneg.mpr (le _)

theorem Simple.restrict {E C : Edges n} (simple : Simple E) (sub : C ⊆ E) : Simple C :=
  ⟨fun e he f hf => simple.tail e (sub he) f (sub hf),
   fun e he f hf => simple.head e (sub he) f (sub hf)⟩

namespace Test
variable {D : Type} [Fintype D] {Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) (binary : T.BinarySecond) (π : Rule b n)
    (s : Aug D n) (hs : T.w s.1 ≠ 0)
include v binary hs

/-- The actual tags on a short component agree with its trace, including
the absent tag on the closing edge. -/
theorem short_credit (C : Edges n)
    (hc : Component (T.σ π s.1.1) (T.arrows s.1.2) C) (small : C.card ≤ 3) :
    (∑ e ∈ C, credit secondSide (T.σ π s.1.1) (T.left s.1) (T.right s.1)
      (T.tagAt π (pathPolicy n) s) e) =
      (C.card : ℝ) - toll (T.σ π s.1.1) (T.left s.1) (T.right s.1) C := by
  have sc := (T.simple v s.1).restrict hc.sub
  have ex := trace_exists sc hc.conn hc.nonempty
  let L := Classical.choice ex
  rw [toll,dif_pos ex]
  apply L.total_credit _ _ small (binary s.1 hs)
  · intro i
    exact T.vanished v s.1 (L.order i).val (hc.sub (L.order i).property)
  · intro i
    have mem : L.src i ∈ vertices (T.σ π s.1.1) C :=
      mem_biUnion.mpr ⟨(L.order i).val,(L.order i).property,by simp [ends,Trace.src]⟩
    have hit : T.piece π s.1 (L.src i) = C := component_cluster hc mem
    simp only [tagAt,hit,if_pos (And.intro hc.nonempty small),pathPolicy,dif_pos ex]
    exact L.tag_tail sc (T.right s.1) i

/-- Long components can cost at most four symbols per run. -/
theorem path_credit :
    (b:ℝ) * (T.net π s.1 - 4 * ((runs (T.σ π s.1.1) (T.arrows s.1.2)).card : ℝ)) ≤
      ∑ k, (T.experiment π (pathPolicy n)).target k s := by
  have sc := T.simple v s.1
  rw [(T.experiment π (pathPolicy n)).target_credit v.even s sc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact net_le_credit sc (T.left s.1) (T.right s.1)
    (credit secondSide (T.σ π s.1.1) (T.left s.1) (T.right s.1) (T.tagAt π (pathPolicy n) s))
    (fun e _ => credit_nonneg _ _ _ _ _ e)
    (fun C hc len => (T.short_credit v binary π s hs C hc len).symm.le)

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CopyGraph -/
section
/-! # Exact entropy loss for differences of paired copies -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- The shifts of the components are independent, so their logarithmic
cardinalities add. An open path can have a partially visible endpoint. -/
theorem shifts_count {b n : ℕ} (even : 2 ∣ b) (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (binary : ∀ j, c j ≠ some false) (h : Tables b n) (E : Edges n) (simple : Simple E) :
    QIT.log2 (Fintype.card (Shifts σ a c h E)) = b * graphLoss σ a c E := by
  let V (C : ↥(pieces σ E)) := FreeShift σ a c h C.val
  have nonempty (C : ↥(pieces σ E)) : Nonempty (V C) :=
    ⟨⟨0,fun _ _ _ => map_zero _,fun _ _ _ => map_zero _⟩⟩
  change QIT.log2 (Fintype.card (∀ C, V C)) = _
  rw [Fintype.card_pi,Nat.cast_prod,QIT.log2,
    Real.log_prod (fun C _ => (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty C))).ne'),
    sum_div,graphLoss,mul_sum]
  conv_rhs => rw [← sum_coe_sort]
  apply Finset.sum_congr rfl
  intro C _
  have hc := piece_component C.property
  have sc := simple.restrict hc.sub
  exact free_count even σ a c binary h C.val sc (trace_exists sc hc.conn hc.nonempty)

/-- For a fixed matching and fixed flags, the differences lose exactly
the graph term in (10). The formula includes cycles of length one. -/
theorem copy_graph_loss {b n : ℕ} (even : 2 ∣ b) (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (binary : ∀ j, c j ≠ some false) (h : Tables b n) (E : Edges n) (simple : Simple E)
    (full : ∀ e ∈ E, a e.1 = some true ∧ c e.2 = some true) :
    copyBits (copyReports σ a c h) - copyBits (copyAfter σ a c h E) = b * graphLoss σ a c E := by
  let f := AddMonoidHom.mk' (copyReports σ a c h) (copy_reports_add σ a c h)
  let g := AddMonoidHom.mk' (copyAfter σ a c h E) (copy_after_add σ a c h E)
  obtain ⟨t,hidden,separate,onPiece⟩ := copy_shifts σ a c h E (fun e he => (full e he).1)
  letI : Nonempty (Shifts σ a c h E) :=
    ⟨fun _ => ⟨0,fun _ _ _ => map_zero _,fun _ _ _ => map_zero _⟩⟩
  have eq := shift_entropy_eq f g (copy_refines σ a c h E full) t hidden separate
    (copy_cover σ a c h E t hidden onPiece)
  exact eq.symm.trans (shifts_count even σ a c binary h E simple)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CopyFlags -/
section
/-! # Feasible records on a supported flag of a paired input -/

namespace Noncomputability.Sampling.Pivot.Test
open Nomination Finset
open scoped Classical

/-- At supported flags every executed comparison consumes two full words.
The same nomination cannot serve an ordinary arrow and a diagonal check. -/
theorem copy_flags {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ)
    {q κ : ℝ} (v : T.Valid q κ) (binary : T.BinarySecond)
    {S : Masks n} (h : T.ExactChecks S q) (w : Flags n) (hw : T.flagMass w ≠ 0) :
    let a := fun i => width (w.1 i)
    let c := fun j => width (w.2 j)
    let E := T.arrows w
    let C := checks S w
    (∀ j, c j ≠ some false) ∧ Simple E ∧
    (∀ e ∈ E, a e.1 = some true ∧ c e.2 = some true) ∧
    (∀ i ∈ C, a i = some true ∧ c i = some true) ∧
    Disjoint (E.image Prod.fst) C ∧ Disjoint (E.image Prod.snd) C := by
  have support : ∃ d, T.base d ≠ 0 := by
    by_contra! zero
    have one := v.one
    simp [zero] at one
  obtain ⟨d,hd⟩ := support
  have mass : T.w (d,w) ≠ 0 := mul_ne_zero hd hw
  have edge (e : Fin n × Fin n) (he : e ∈ T.arrows w) :
      w.1 e.1 = .inr e.2 ∧ w.2 e.2 = .inr e.1 :=
    (v.executed (d,w) e he).2.2
  have check (i : Fin n) (hi : i ∈ checks S w) :
      w.1 i = .inr i ∧ w.2 i = .inr i := (mem_filter.mp hi).2
  dsimp only
  refine ⟨?_,T.simple v (d,w),?_,?_,?_,?_⟩
  · intro j
    by_cases hj : j ∈ erasedY T.G (d,w)
    · obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
      have eq : w.2 j = .inr i := hi.2.2.2
      simp [eq,width]
    · simpa only [right,post,if_neg hj,secondW] using binary (d,w) mass j
  · intro e he
    rw [(edge e he).1,(edge e he).2]
    exact ⟨rfl,rfl⟩
  · intro i hi
    rw [(check i hi).1,(check i hi).2]
    exact ⟨rfl,rfl⟩
  · apply disjoint_left.mpr
    intro i hi hc
    obtain ⟨⟨i,j⟩,he,rfl⟩ := mem_image.mp hi
    have eq : j = i := Sum.inr.inj ((edge _ he).1.symm.trans (check i hc).1)
    subst j
    exact h.separate w i hc he
  · apply disjoint_left.mpr
    intro j hj hc
    obtain ⟨⟨i,j⟩,he,rfl⟩ := mem_image.mp hj
    have eq : i = j := Sum.inr.inj ((edge _ he).2.symm.trans (check j hc).2)
    subst i
    exact h.separate w j hc he

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.CopyCheckWidth -/
section
/-! # Cost of erasing checked ports of two matched copies -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset

/-- Charge the first port for a fixed pair. On a moved pair each port
charges only the part not visible at its partner before erasure. -/
theorem copy_check_width {n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n) (C : Masks n)
    (full : ∀ i ∈ C, a i = some true ∧ c i = some true) :
    (∑ i ∈ C, checkCost σ (fraction ∘ a) (fraction ∘ c) i) ≤
      ∑ i, (Repair.jointWidth (fraction (a i)) (fraction (c (σ i))) -
        Repair.jointWidth (fraction (post a C i)) (fraction (post c C (σ i)))) := by
  let left (i : Fin n) : ℝ :=
    if i ∈ C then (if σ i = i then 1 else 1 - fraction (c (σ i))) else 0
  let right (i : Fin n) : ℝ :=
    if i ∈ C then 1 - fraction (a (σ.symm i)) else 0
  have split : (∑ i ∈ C, checkCost σ (fraction ∘ a) (fraction ∘ c) i) =
      ∑ i, (left i + right (σ i)) := by
    rw [sum_add_distrib, Equiv.sum_comp σ right, ← sum_add_distrib]
    rw [← sum_subset (subset_univ C) (show ∀ i ∈ univ, i ∉ C → left i + right i = 0 from
      fun i _ hi => by simp [left,right,hi])]
    refine sum_congr rfl fun i hi => ?_
    by_cases fix : σ i = i
    · have inv : σ.symm i = i := σ.symm_apply_eq.mpr fix.symm
      simp [checkCost,left,right,hi,fix,inv,(full i hi).1,fraction]
    · simp only [checkCost,left,right,if_pos hi,if_neg fix,Function.comp_apply]
      ring
  rw [split]
  refine sum_le_sum fun i _ => ?_
  simp only [left,right,σ.symm_apply_apply,Repair.jointWidth,post]
  by_cases fix : σ i = i
  · by_cases hi : i ∈ C
    · simp [fix,hi,(full i hi).1,(full i hi).2,fraction]
    · simp [fix,hi]
  rw [if_neg fix]
  by_cases hi : i ∈ C <;> by_cases hj : σ i ∈ C
  · norm_num [hi,hj,(full i hi).1,(full _ hj).2,fraction]
  · simp [hi,hj,(full i hi).1,fraction]
  · simp [hi,hj,(full _ hj).2,fraction]
  · simp [hi,hj]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ExteriorMean -/
section
/-! # Independent exterior observations for a fixed list of nominations -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset

/-- Prescribe the nominations on A and average the unobserved fractions
on disjoint ports B. Every remaining coordinate contributes unit mass. -/
theorem exterior_mean {n : ℕ} (p : Fin n → Port n → ℝ)
    (one : ∀ i, ∑ u, p i u = 1) (A B : Masks n) (f : Fin n → Fin n)
    (dis : Disjoint A B) :
    (∑ s : Fin n → Port n, (∏ i, p i (s i)) *
      (if ∀ i ∈ A, s i = .inr (f i) then ∏ j ∈ B, (1 - fraction (width (s j))) else 0)) =
      (∏ i ∈ A, p i (.inr (f i))) * ∏ j ∈ B, ∑ u, p j u * (1 - fraction (width u)) := by
  let q (i : Fin n) (u : Port n) := p i u *
    ((if i ∈ A then if u = .inr (f i) then 1 else 0 else 1) *
     (if i ∈ B then 1 - fraction (width u) else 1))
  have term (s : Fin n → Port n) :
      (∏ i, p i (s i)) * (if ∀ i ∈ A, s i = .inr (f i) then
        ∏ j ∈ B, (1 - fraction (width (s j))) else 0) = ∏ i, q i (s i) := by
    simp only [q, prod_mul_distrib, Fintype.prod_ite_mem]
    split
    · next all =>
      have ha : (∏ i ∈ A, if s i = .inr (f i) then (1:ℝ) else 0) = 1 :=
        prod_eq_one fun i hi => if_pos (all i hi)
      rw [ha, one_mul]
    · next fail =>
      push Not at fail
      obtain ⟨i,hi,ne⟩ := fail
      have ha : (∏ j ∈ A, if s j = .inr (f j) then (1:ℝ) else 0) = 0 :=
        prod_eq_zero hi (if_neg ne)
      rw [ha, zero_mul]
  have row (i : Fin n) : (∑ u, q i u) =
      (if i ∈ A then p i (.inr (f i)) else 1) *
      (if i ∈ B then ∑ u, p i u * (1 - fraction (width u)) else 1) := by
    by_cases ha : i ∈ A
    · have hb := disjoint_left.mp dis ha
      simp [q,ha,hb,mul_ite]
    · by_cases hb : i ∈ B <;> simp [q,ha,hb,one]
  simp_rw [term, ← Fintype.prod_sum q, row]
  rw [prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.WalkPorts -/
section
/-! # Nominations and the unused exterior ports of a path -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

/-- Simplicity makes the nomination at each incident port unique.
Off the image any total extension suffices. -/
theorem required_nominee (C : Edges n) (src dst : Fin n × Fin n → Fin n)
    (inj : ∀ e ∈ C, ∀ f ∈ C, src e = src f → e = f) :
    ∃ g : Fin n → Fin n, ∀ e ∈ C, g (src e) = dst e := by
  let member (i : Fin n) := ∃ e ∈ C, src e = i
  refine ⟨fun i => if h : member i then dst h.choose else i, ?_⟩
  intro e he
  have h : member (src e) := ⟨e,he,rfl⟩
  simp only [dif_pos h,inj _ h.choose_spec.1 e he h.choose_spec.2]

/-- One side of the comparison experiment, with a common nomination
rate on the specified arrows and separate exterior widths. -/
theorem required_mean (p : Fin n → Noncomputability.Sampling.Nomination.Port n → ℝ) (one : ∀ i, ∑ u, p i u = 1)
    (A B : Masks n) (f : Fin n → Fin n) (q : ℝ)
    (rate : ∀ i ∈ A, p i (.inr (f i)) = q) :
    (∑ s : Fin n → Noncomputability.Sampling.Nomination.Port n, (∏ i, p i (s i)) *
      (if ∀ i ∈ A, s i = .inr (f i) then
        ∏ j ∈ B \ A, (1 - fraction (width (s j))) else 0)) =
      q^A.card * ∏ j ∈ B \ A, (1 - meanFraction p j) := by
  rw [exterior_mean p one A (B \ A) f (disjoint_left.mpr fun _ ha h => (mem_sdiff.mp h).2 ha)]
  congr 1
  · exact (prod_congr rfl rate).trans (prod_const _)
  · refine prod_congr rfl fun j _ => ?_
    simp only [mul_sub,mul_one,sum_sub_distrib,one,meanFraction]

namespace Test
variable {D : Type} {b Δ : ℕ} (T : Test D b n Δ) {G : Edges n} {q : ℝ}
    (exactA : T.ExactArrows G q)
include exactA

theorem forces (C : Edges n) (sub : C ⊆ G) (f g : Fin n → Fin n)
    (hf : ∀ e ∈ C, f e.1 = e.2) (hg : ∀ e ∈ C, g e.2 = e.1)
    (z : Flags n) :
    C ⊆ T.arrows z ↔
      (∀ i ∈ C.image Prod.fst, z.1 i = .inr (f i)) ∧
      (∀ j ∈ C.image Prod.snd, z.2 j = .inr (g j)) := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      rw [hf e he]
      exact ((exactA.rule z e).mp (h he)).2.1
    · intro j hj
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      rw [hg e he]
      exact ((exactA.rule z e).mp (h he)).2.2
  · rintro ⟨x,y⟩ e he
    apply (exactA.rule z e).mpr
    exact ⟨sub he,(x e.1 (mem_image_of_mem _ he)).trans (congrArg _ (hf e he)),
      (y e.2 (mem_image_of_mem _ he)).trans (congrArg _ (hg e he))⟩

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RunProbabilityFixed -/
section
/-! # Cost of requiring fixed arrows in a nomination trial -/

namespace Noncomputability.Sampling.Pivot.Test
open Nomination Finset

variable {n Δ : ℕ} {q κ : ℝ}

/-- Restrict the independent draws to agree with a nominated list on S.
Every coordinate outside S retains its entire unit mass. -/
private theorem restrict_ports (p : Fin n → Port n → ℝ) (hp : Bounds p q κ)
    (one : ∀ i, ∑ x, p i x = 1) (s : Fin n → Port n) (S : Masks n)
    (hit : ∀ i ∈ S, ∃ j, s i = .inr j) :
    ∃ g : (Fin n → Port n) → ℝ, (∀ z, 0 ≤ g z) ∧
      (∀ z, (∀ i ∈ S, z i = s i) → g z = ∏ i, p i (z i)) ∧
      (∑ z, g z) ≤ q ^ S.card := by
  let f (i) (x : Port n) := if i ∈ S then if x = s i then p i x else 0 else p i x
  have pos (i x) : 0 ≤ f i x := by
    unfold f
    split_ifs; exacts [hp.nonneg i x,le_rfl,hp.nonneg i x]
  refine ⟨fun z => ∏ i, f i (z i), fun z => prod_nonneg fun i _ => pos i _, ?_, ?_⟩
  · intro z hz
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [f,hi,hz i hi]
    · simp [f,hi]
  · rw [← Fintype.prod_sum f]
    calc
      _ ≤ ∏ i : Fin n, if i ∈ S then q else 1 := by
        refine prod_le_prod (fun i _ => sum_nonneg fun x _ => pos i x) ?_
        intro i _
        by_cases hi : i ∈ S
        · obtain ⟨j,hj⟩ := hit i hi
          simpa [f,hi,hj] using hp.nominate i j
        · simp [f,hi,one]
      _ = _ := by rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

/-- Any event forcing the execution of C costs at most two nomination
probabilities per edge. Conflicting nominations give the empty event. -/
theorem fixed_mass {D : Type} [Fintype D] {b : ℕ}
    (T : Test D b n Δ) (v : T.Valid q κ) (d : D) (C : Edges n)
    (P : Flags n → Prop) [DecidablePred P]
    (forced : ∀ z, P z → ∀ e ∈ C, executes T.G (d,z) e.1 e.2) :
    (∑ z : Flags n, if P z then T.w (d,z) else 0) ≤ T.base d * q^(2*C.card) := by
  by_cases hit : ∃ z, P z
  · obtain ⟨s,hs⟩ := hit
    have h := forced s hs
    have fst : (C.image Prod.fst).card = C.card := by
      refine card_image_of_injOn fun e he f hf eq => Prod.ext eq ?_
      have a := (h e he).2.2.1
      rw [eq] at a
      exact Sum.inr.inj (a.symm.trans (h f hf).2.2.1)
    have snd : (C.image Prod.snd).card = C.card := by
      refine card_image_of_injOn fun e he f hf eq => Prod.ext ?_ eq
      have a := (h e he).2.2.2
      rw [eq] at a
      exact Sum.inr.inj (a.symm.trans (h f hf).2.2.2)
    obtain ⟨g, gp, ge, gb⟩ := restrict_ports T.p v.hp v.pp s.1 (C.image Prod.fst) (by
      intro i hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      exact ⟨e.2,(h e he).2.2.1⟩)
    obtain ⟨k, kp, ke, kb⟩ := restrict_ports T.r v.hr v.rr s.2 (C.image Prod.snd) (by
      intro j hj
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      exact ⟨e.1,(h e he).2.2.2⟩)
    rw [fst] at gb
    rw [snd] at kb
    calc
      _ ≤ ∑ z : Flags n, T.base d * (g z.1 * k z.2) := by
        refine sum_le_sum fun z _ => ?_
        split
        · next hz =>
          have gx : ∀ i ∈ C.image Prod.fst, z.1 i = s.1 i := by
            intro i hi
            obtain ⟨e,he,rfl⟩ := mem_image.mp hi
            exact (forced z hz e he).2.2.1.trans (h e he).2.2.1.symm
          have ky : ∀ j ∈ C.image Prod.snd, z.2 j = s.2 j := by
            intro j hj
            obtain ⟨e,he,rfl⟩ := mem_image.mp hj
            exact (forced z hz e he).2.2.2.trans (h e he).2.2.2.symm
          rw [ge _ gx, ke _ ky]
          exact le_rfl
        · exact mul_nonneg (v.pos d) (mul_nonneg (gp _) (kp _))
      _ = T.base d * ((∑ x, g x) * ∑ y, k y) := by
        rw [← mul_sum, Fintype.sum_prod_type]
        simp only [← mul_sum, ← sum_mul]
      _ ≤ _ := by
        rw [two_mul, pow_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul gb kb (sum_nonneg fun y _ => kp _)
          ((sum_nonneg fun x _ => gp x).trans gb)) (v.pos d)
  · simp only [not_exists.mp hit, if_false, sum_const_zero]
    rw [pow_mul]
    exact mul_nonneg (v.pos d) (pow_nonneg (sq_nonneg _) _)

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.Affected -/
section
/-! # Expected number of touched vertices in a fixed subset -/

namespace Noncomputability.Sampling.Pivot.Test
open Nomination Finset

variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ)
    {q κ : ℝ} (v : T.Valid q κ)
include v

private theorem positive_base : ∃ d, 0 < T.base d := by
  by_contra! h
  have zero (d) := le_antisymm (h d) (v.pos d)
  have one := v.one
  simp [zero] at one

theorem simple_flags (z : Flags n) : Simple (T.arrows z) := by
  obtain ⟨d,_⟩ := T.positive_base v
  exact T.simple v (d,z)

theorem flagMass_nonneg (z : Flags n) : 0 ≤ T.flagMass z :=
  mul_nonneg (prod_nonneg fun i _ => v.hp.nonneg i _) (prod_nonneg fun i _ => v.hr.nonneg i _)

/-- An ordinary arrow requires two specified nominations. -/
theorem arrow_mass (e : Fin n × Fin n) :
    (∑ z, if e ∈ T.arrows z then T.flagMass z else 0) ≤ q^2 := by
  obtain ⟨d,hd⟩ := T.positive_base v
  have bound := T.fixed_mass v d {e} (fun z => e ∈ T.arrows z) (by
    intro z hz f hf
    obtain rfl := mem_singleton.mp hf
    exact v.executed (d,z) f hz)
  apply le_of_mul_le_mul_left _ hd
  rw [mul_sum]
  simpa only [mul_ite, mul_zero, card_singleton, mul_one, w, mass, flagMass] using bound

private theorem hit_list (σ : Equiv.Perm (Fin n)) (i : Fin n) (z : Flags n)
    (hi : i ∈ vertices σ (T.arrows z)) :
    ∃ e ∈ incidentList T.G σ i, e ∈ T.arrows z := by
  obtain ⟨d,_⟩ := T.positive_base v
  obtain ⟨⟨j,k⟩,he,hi⟩ := mem_biUnion.mp hi
  have ex := v.executed (d,z) (j,k) he
  refine ⟨(j,k), ?_, he⟩
  rcases mem_insert.mp hi with rfl | hi
  · exact mem_union_left _ (mem_image.mpr ⟨k,ex.1,rfl⟩)
  · obtain rfl := mem_singleton.mp hi
    apply mem_union_right
    simp only [σ.apply_symm_apply]
    exact mem_image.mpr ⟨j,ex.2.1,rfl⟩

/-- Union bound over at most Δ outgoing and Δ incoming arrows. -/
theorem vertex_mass (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (∑ z, if i ∈ vertices σ (T.arrows z) then T.flagMass z else 0) ≤ 2*Δ*q^2 := by
  let C := incidentList T.G σ i
  have size : C.card ≤ 2*Δ := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (T.G.first_degree i))
      (card_image_le.trans (T.G.second_degree (σ i))))
  calc
    _ ≤ ∑ z, ∑ e ∈ C, if e ∈ T.arrows z then T.flagMass z else 0 := by
      refine sum_le_sum fun z _ => ?_
      have nn (e) (_ : e ∈ C) : 0 ≤ if e ∈ T.arrows z then T.flagMass z else 0 :=
        ite_nonneg (T.flagMass_nonneg v z) le_rfl
      split
      · next hi =>
        obtain ⟨e,he,hit⟩ := T.hit_list v σ i z hi
        simpa only [if_pos hit] using single_le_sum nn he
      · exact sum_nonneg nn
    _ ≤ ∑ _e ∈ C, q^2 := by
      rw [sum_comm]
      exact sum_le_sum fun e _ => T.arrow_mass v e
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (sq_nonneg _)

/-- Only the touched vertices can contribute to the effect of changing
a matching on S. The matching and S are fixed before the flags are drawn. -/
theorem affected (σ : Equiv.Perm (Fin n)) (S : Masks n) :
    (∑ z, T.flagMass z * ((S ∩ vertices σ (T.arrows z)).card : ℝ)) ≤
      2 * Δ * q^2 * S.card := by
  have count (z) : T.flagMass z * ((S ∩ vertices σ (T.arrows z)).card : ℝ) =
      ∑ i ∈ S, if i ∈ vertices σ (T.arrows z) then T.flagMass z else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [count]
  rw [sum_comm]
  refine (sum_le_sum (s := S) fun i _ => T.vertex_mass v σ i).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.CheckInterference -/
section
/-! # The joint probability of a check and another operation -/

/-! ## Interference between an equality check and another comparison -/

namespace Noncomputability.Sampling.Pivot.Test
open Nomination Finset

variable {n : ℕ}

/-- Prescribing two distinct nominations on one side leaves every
other port unrestricted. -/
private theorem two_nominations (p : Fin n → Port n → ℝ)
    (one : ∀ i, ∑ u, p i u = 1) (i j k : Fin n) (ne : j ≠ i) :
    (∑ s : Fin n → Port n, if s i = .inr i ∧ s j = .inr k then
      ∏ a, p a (s a) else 0) = p i (.inr i) * p j (.inr k) := by
  let f (a : Fin n) := if a = i then i else k
  have hit (s : Fin n → Port n) :
      (∀ a ∈ ({i,j} : Masks n), s a = .inr (f a)) ↔ s i = .inr i ∧ s j = .inr k := by
    rw [forall_mem_insert]
    simp [f,ne]
  have fresh : i ∉ ({j} : Masks n) := fun h => ne (mem_singleton.mp h).symm
  have mean := exterior_mean p one {i,j} ∅ f (by simp)
  simp only [prod_empty, prod_insert fresh, prod_singleton, mul_one] at mean
  calc
    _ = ∑ s : Fin n → Port n, (∏ a, p a (s a)) *
        (if ∀ a ∈ ({i,j} : Masks n), s a = .inr (f a) then (1:ℝ) else 0) := by
      refine sum_congr rfl fun s _ => ?_
      rw [mul_ite, mul_one, mul_zero]
      exact if_congr (hit s).symm rfl rfl
    _ = _ := by simpa [f,ne] using mean

variable {D : Type} [Fintype D] {Δ b : ℕ} (T : Test D b n Δ)
    {q κ : ℝ} (v : T.Valid q κ)
include v

/-- A comparison sharing a physical port with the check is impossible.
Otherwise the two check nominations each cost q³ and the other two
nominations each cost at most q. -/
theorem joint_check_mass (i j k : Fin n) (different : (j,k) ≠ (i,i))
    (x : T.p i (.inr i) = q^3) (y : T.r i (.inr i) = q^3) :
    (∑ w : Flags n, if w.1 i = .inr i ∧ w.2 i = .inr i ∧
      w.1 j = .inr k ∧ w.2 k = .inr j then T.flagMass w else 0) ≤ q^8 := by
  have hq : 0 ≤ q := (v.hp.nonneg i _).trans (v.hp.nominate i i)
  by_cases shared : j = i ∨ k = i
  · have impossible (w : Flags n) : ¬ (w.1 i = .inr i ∧ w.2 i = .inr i ∧
        w.1 j = .inr k ∧ w.2 k = .inr j) := by
      rintro ⟨hi,hi',hj,hk⟩
      apply different
      rcases shared with eq | eq
      · rw [eq] at hj
        exact Prod.ext eq (Sum.inr.inj (hj.symm.trans hi))
      · rw [eq] at hk
        exact Prod.ext (Sum.inr.inj (hk.symm.trans hi')) eq
    rw [sum_eq_zero]
    · exact pow_nonneg hq 8
    · exact fun w _ => if_neg (impossible w)
  obtain ⟨hj,hk⟩ := not_or.mp shared
  calc
    _ = (T.p i (.inr i) * T.p j (.inr k)) * (T.r i (.inr i) * T.r k (.inr j)) := by
      rw [← two_nominations T.p v.pp i j k hj, ← two_nominations T.r v.rr i k j hk,
        Fintype.sum_prod_type, sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp only [flagMass]
      split
      · next h =>
        rw [if_pos (And.intro h.1 h.2.2.1), if_pos (And.intro h.2.1 h.2.2.2)]
      · next h =>
        by_cases hs : s i = .inr i ∧ s j = .inr k
        · have ht : ¬ (t i = .inr i ∧ t k = .inr j) :=
            fun ht => h ⟨hs.1,ht.1,hs.2,ht.2⟩
          rw [if_neg ht, mul_zero]
        · rw [if_neg hs, zero_mul]
    _ ≤ (q^3*q) * (q^3*q) := by
      rw [x,y]
      have h3 := pow_nonneg hq 3
      exact mul_le_mul (mul_le_mul_of_nonneg_left (v.hp.nominate j k) h3)
        (mul_le_mul_of_nonneg_left (v.hr.nominate k j) h3)
        (mul_nonneg h3 (v.hr.nonneg k _)) (mul_nonneg h3 hq)
    _ = _ := by ring

end Noncomputability.Sampling.Pivot.Test

/-! ## Joint cost of a check and the erasure of a different port -/

namespace Noncomputability.Sampling.Pivot.Test
open Nomination Finset
open scoped Classical

variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) {S : Masks n} (h : T.ExactChecks S q)
include v h

/-- Cover the second event by at most Δ possible comparisons. The bound
on each joint event includes the case of an incompatible nomination. -/
private theorem interference_bound (i : Fin n) (hi : i ∈ S)
    (C : Masks n) (size : C.card ≤ Δ) (u r : Fin n → Fin n)
    (different : ∀ k, (u k,r k) ≠ (i,i))
    (A : Flags n → Prop) [DecidablePred A]
    (cover : ∀ w, A w → ∃ k ∈ C, w.1 (u k) = .inr (r k) ∧ w.2 (r k) = .inr (u k)) :
    (∑ w : Flags n, if i ∈ checks S w ∧ A w then T.flagMass w else 0) ≤ Δ*q^8 := by
  calc
    _ ≤ ∑ w : Flags n, ∑ k ∈ C, if w.1 i = .inr i ∧ w.2 i = .inr i ∧
        w.1 (u k) = .inr (r k) ∧ w.2 (r k) = .inr (u k) then T.flagMass w else 0 := by
      refine sum_le_sum fun w _ => ?_
      have nn (k) (_ : k ∈ C) : 0 ≤ if w.1 i = .inr i ∧ w.2 i = .inr i ∧
          w.1 (u k) = .inr (r k) ∧ w.2 (r k) = .inr (u k) then T.flagMass w else 0 :=
        ite_nonneg (T.flagMass_nonneg v w) le_rfl
      split
      · next both =>
        obtain ⟨x,y⟩ := (mem_filter.mp both.1).2
        obtain ⟨k,hk,pair⟩ := cover w both.2
        have hit := And.intro x (And.intro y pair)
        simpa only [if_pos hit] using single_le_sum nn hk
      · exact sum_nonneg nn
    _ ≤ ∑ _k ∈ C, q^8 := by
      rw [sum_comm]
      exact sum_le_sum fun k _ =>
        T.joint_check_mass v i (u k) (r k) (different k) (h.first i hi) (h.second i hi)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

/-- A second erasure on the first side requires a partner from the
first port's list. -/
theorem interference_X (d : D) (i j : Fin n) (hi : i ∈ S) (ne : j ≠ i) :
    (∑ w : Flags n, if i ∈ checks S w ∧ j ∈ erasedX T.G (d,w) then T.flagMass w else 0) ≤
      Δ*q^8 := by
  refine T.interference_bound v h i hi (T.G.first j) (T.G.first_degree j)
    (fun _ => j) id (fun _ eq => ne (Prod.mk.inj eq).1)
    (fun w => j ∈ erasedX T.G (d,w)) ?_
  intro w erased
  obtain ⟨k,ex⟩ := (mem_filter.mp erased).2
  exact ⟨k,ex.1,ex.2.2⟩

/-- On the second side the partner instead comes from the second list. -/
theorem interference_Y (d : D) (i j : Fin n) (hi : i ∈ S) (ne : j ≠ i) :
    (∑ w : Flags n, if i ∈ checks S w ∧ j ∈ erasedY T.G (d,w) then T.flagMass w else 0) ≤
      Δ*q^8 := by
  refine T.interference_bound v h i hi (T.G.second j) (T.G.second_degree j)
    id (fun _ => j) (fun _ eq => ne (Prod.mk.inj eq).2)
    (fun w => j ∈ erasedY T.G (d,w)) ?_
  intro w erased
  obtain ⟨k,ex⟩ := (mem_filter.mp erased).2
  exact ⟨k,ex.2.1,ex.2.2⟩

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.MeanLoss -/
section
/-! # The average of the fixed-matching losses in (10) -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ) (π : Rule b n)

/-- Average over public choices first. Only the law of the two arrays is
needed to evaluate the outer expectation of the resulting function. -/
theorem mean_loss :
    (∑ t, T.w t * T.pathLoss π t) =
      ∑ z, law T.base (fun d => (T.X d,T.Y d)) z * T.meanLoss (π z) := by
  calc
    _ = ∑ d, T.base d * T.meanLoss (T.σ π d) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun d _ => ?_
      rw [meanLoss,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_assoc]
      rfl
    _ = _ := by
      simp only [law,sum_mul,ite_mul,zero_mul]
      rw [sum_comm (s := (univ : Finset (Arrays b n)))]
      simp [Test.σ]

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.AllArrows -/
section
/-! # Erasure and overlap by component when every comparison retains a difference -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset
open scoped Classical

variable {n : ℕ}

/-- The components partition the touched vertices, including loops. -/
theorem sum_piece_vertices {M : Type} [AddCommMonoid M] (σ : Equiv.Perm (Fin n))
    (E : Edges n) (f : Fin n → M) :
    (∑ C ∈ pieces σ E, ∑ i ∈ vertices σ C, f i) = ∑ i ∈ vertices σ E, f i := by
  have into (i) (hi : i ∈ vertices σ E) : cluster σ E i ∈ pieces σ E := by
    have hc := cluster_component hi
    obtain ⟨e,he⟩ := hc.nonempty
    exact mem_image.mpr ⟨e, hc.sub he,
      component_cluster hc (mem_biUnion.mpr ⟨e,he,by simp [ends]⟩)⟩
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to into f)
  refine sum_congr rfl fun C hC => ?_
  have hc := piece_component hC
  have fiber : (vertices σ E).filter (fun i => cluster σ E i = C) = vertices σ C := by
    ext i
    constructor
    · intro hi
      obtain ⟨hit,eq⟩ := mem_filter.mp hi
      rw [← eq]
      exact cluster_mem hit
    · exact fun hi => mem_filter.mpr ⟨vertices_mono hc.sub hi, component_cluster hc hi⟩
  rw [fiber]

private theorem vertices_images (σ : Equiv.Perm (Fin n)) (E : Edges n) :
    E.image Prod.fst ∪ (E.image Prod.snd).image σ.symm = vertices σ E := by
  rw [image_image]
  ext i
  constructor
  · intro hi
    rcases mem_union.mp hi with hi | hi <;>
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi <;>
      exact mem_biUnion.mpr ⟨e,he,by simp [ends]⟩
  · intro hi
    obtain ⟨e,he,inc⟩ := mem_biUnion.mp hi
    rcases mem_insert.mp inc with front | back
    · exact mem_union_left _ (mem_image.mpr ⟨e,he,front.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e,he,(mem_singleton.mp back).symm⟩)

namespace Test
variable {D : Type} {b Δ : ℕ} (T : Test D b n Δ) (h : T.AllArrows)
include h

theorem all_local : T.LocalArrows := by
  refine ⟨univ, fun t e => ?_⟩
  simp only [mem_univ, true_and, h t e]

theorem erased_images (t : Noncomputability.Sampling.Nomination.Trial D n) :
    erasedX T.G t = (T.arrows t.2).image Prod.fst ∧
    erasedY T.G t = (T.arrows t.2).image Prod.snd := by
  constructor
  · ext i
    constructor
    · intro hi
      obtain ⟨j,ex⟩ := (mem_filter.mp hi).2
      exact mem_image.mpr ⟨(i,j),(h t _).mpr ex,rfl⟩
    · intro hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _,e.2,(h t e).mp he⟩
  · ext j
    constructor
    · intro hj
      obtain ⟨i,ex⟩ := (mem_filter.mp hj).2
      exact mem_image.mpr ⟨(i,j),(h t _).mpr ex,rfl⟩
    · intro hj
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,e.1,(h t e).mp he⟩

/-- Each arrow erases two symbols. The overlap is charged only once per
touched vertex, even when that vertex has two incident arrows. -/
theorem erased_pieces (π : Rule b n) (t : Noncomputability.Sampling.Nomination.Trial D n) :
    erasedWidth T.G (T.σ π) t = 2 * ((T.arrows t.2).card : ℝ) -
      ∑ C ∈ pieces (T.σ π t.1) (T.arrows t.2), ∑ i ∈ vertices (T.σ π t.1) C,
        fraction (firstW t i) * fraction (secondW t (T.σ π t.1 i)) := by
  have card : ((T.arrows t.2).image Prod.fst).card = (T.arrows t.2).card := by
    refine card_image_of_injOn fun e he f hf eq => Prod.ext eq ?_
    have same := ((h t e).mp he).2.2.1
    rw [eq] at same
    exact Sum.inr.inj (same.symm.trans ((h t f).mp hf).2.2.1)
  obtain ⟨left,right⟩ := T.erased_images h t
  rw [erasedWidth, touchedLoss, left, right, card, vertices_images, sum_piece_vertices]

end Test
end Noncomputability.Sampling.Pivot
end

/- Noncomputability.TraceSavings -/
section
/-! # Width saved on a path or cycle of comparisons -/

namespace Noncomputability.Sampling.Pivot.Trace
open Nomination Finset
open scoped Classical

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {C : Edges n}
    (L : Trace σ C) (a c : Widths n)

/-- Equation (B10). Every source after the first contributes a full
unit of overlap. In a cycle the first source does as well. On a path
the first and last vertices contribute their exterior widths. -/
theorem trace_overlap (simple : Simple C)
    (full : ∀ i, a (L.src i) = some true ∧ c (L.dst i) = some true) :
    (∑ v ∈ vertices σ C, fraction (a v) * fraction (c (σ v))) =
      if L.closed then (C.card : ℝ) else
        C.card - 1 + fraction (c (σ (L.src L.start))) + fraction (a (σ.symm (L.dst L.last))) := by
  let f (v) := fraction (a v) * fraction (c (σ v))
  have term (i) : f (L.src i) =
      1 - (if i = L.start then 1 - fraction (c (σ (L.src L.start))) else 0) := by
    by_cases h : i = L.start
    · subst i
      rw [if_pos rfl, sub_sub_cancel]
      simp [f,(full L.start).1,fraction]
    · obtain ⟨j,_,prev⟩ := L.prior_arrow h
      simp [f,h,(full i).1,← prev,(full j).2,fraction]
  have sources : (∑ v ∈ univ.image L.src, f v) =
      C.card - (1 - fraction (c (σ (L.src L.start)))) := by
    rw [sum_image (L.src_inj simple).injOn]
    simp only [term,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,sum_ite_eq',mem_univ,if_true]
  rw [L.vertex_list]
  change (∑ v ∈ insert (σ.symm (L.dst L.last)) (univ.image L.src), f v) = _
  split
  · next cycle =>
    have eq : L.dst L.last = σ (L.src L.start) := cycle
    have seen : σ.symm (L.dst L.last) ∈ univ.image L.src := by
      rw [eq,σ.symm_apply_apply]
      exact mem_image_of_mem _ (mem_univ _)
    rw [insert_eq_of_mem seen,sources,← eq,(full L.last).2]
    simp [fraction]
  · next path =>
    rw [sum_insert (L.exterior_free simple path).2,sources]
    simp only [f,σ.apply_symm_apply,(full L.last).2,fraction,mul_one]
    ring

variable (a' c' : Widths n) (simple : Simple C)
    (full : ∀ i, a (L.src i) = some true ∧ c (L.dst i) = some true)
    (fixed : ¬ L.closed → c' (σ (L.src L.start)) = c (σ (L.src L.start)) ∧
      a' (σ.symm (L.dst L.last)) = a (σ.symm (L.dst L.last)))
include simple full fixed

/-- The contribution to (B11) when all executions retain differences.
Only the exterior widths after erasure are needed in the penalty. -/
theorem trace_savings :
    (C.card : ℝ) - (∑ v ∈ vertices σ C, fraction (a v) * fraction (c (σ v))) +
      L.penalty a' c' =
      if L.closed then 1 else
        (1 - fraction (c (σ (L.src L.start)))) * (1 - fraction (a (σ.symm (L.dst L.last)))) := by
  rw [L.trace_overlap a c simple full,penalty]
  by_cases cycle : L.closed
  · simp [cycle]
  · obtain ⟨start_eq,end_eq⟩ := fixed cycle
    simp only [if_neg cycle,start_eq,end_eq]
    ring

/-- Every component, regardless of length, contributes between zero
and one unit. This includes a loop, which contributes one. -/
theorem trace_savings_bounds :
    (C.card : ℝ) - (∑ v ∈ vertices σ C, fraction (a v) * fraction (c (σ v))) +
      L.penalty a' c' ∈ Set.Icc (0 : ℝ) 1 := by
  rw [L.trace_savings a c a' c' simple full fixed]
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · have unit (x) : 1 - fraction x ∈ Set.Icc (0 : ℝ) 1 := by
      rcases x with _ | ⟨_|_⟩ <;> norm_num [fraction]
    exact ⟨mul_nonneg (unit _).1 (unit _).1,
      (mul_le_of_le_one_right (unit _).1 (unit _).2).trans (unit _).2⟩

end Noncomputability.Sampling.Pivot.Trace
end

/- Noncomputability.EndpointLoss -/
section
/-! # The exact contribution of paths and cycles -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) (all : T.AllArrows) (π : Rule b n) (t : Noncomputability.Sampling.Nomination.Trial D n)
include v all

/-- All arrows carry full words on both ports. No other comparison
touches the two exterior ports of a path. -/
theorem piece_loss (C : Edges n) (hc : Component (T.σ π t.1) (T.arrows t.2) C) :
    (C.card : ℝ) - (∑ i ∈ vertices (T.σ π t.1) C,
      fraction (firstW t i) * fraction (secondW t (T.σ π t.1 i))) +
      toll (T.σ π t.1) (T.left t) (T.right t) C =
      endpointLoss (T.σ π t.1) (firstW t) (secondW t) C := by
  have sc := (T.simple v t).restrict hc.sub
  have ex := trace_exists sc hc.conn hc.nonempty
  let L := Classical.choice ex
  simp only [toll,endpointLoss,dif_pos ex]
  apply L.trace_savings _ _ _ _ sc
  · intro i
    have h := v.executed t (L.order i).val (hc.sub (L.order i).property)
    simp [Trace.src,Trace.dst,firstW,secondW,h.2.2.1,h.2.2.2,Noncomputability.Sampling.Nomination.width]
  · obtain ⟨hx,hy⟩ := T.erased_images all t
    rw [Test.left,Test.right,hx,hy]
    exact L.exterior_post _ _ sc hc

/-- The leading term of the comparison bound on an individual trial. -/
theorem loss_eq :
    erasedWidth T.G (T.σ π) t - T.net π t = T.pathLoss π t := by
  have card := sum_pieces (T.σ π t.1) (T.arrows t.2) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at card
  rw [T.erased_pieces all π t,net,netWidth,pathLoss]
  have eq := sum_congr (rfl : pieces (T.σ π t.1) (T.arrows t.2) = _)
    (fun C hC => T.piece_loss v all π t C (piece_component hC))
  rw [sum_add_distrib,sum_sub_distrib,card] at eq
  rw [← eq]
  ring

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CheckedComparison -/
section
/-! # Ordinary differences and diagonal checks in a single trial -/

/-! ## Overlap saved when the equality checks are erased -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset

variable {n : ℕ}

private theorem overlap_union (U V : Masks n) (f : Fin n → ℝ) :
    (∑ i ∈ U ∪ V, f i) =
      (∑ i ∈ U, f i) + ∑ i ∈ V, if i ∉ U then f i else 0 := by
  rw [Finset.union_comm, ← sdiff_union_self_eq_union, sum_union sdiff_disjoint,
    sdiff_eq_filter, sum_filter, add_comm]

/-- Add all first ports of the checks, then their second ports. The first
sum of savings uses the second widths before the checks. The second sum
uses the first widths after the checks, so a double hit is counted once. -/
theorem check_overlap_exact (a c : Widths n) (I J C : Masks n) (σ : Equiv.Perm (Fin n))
    (disX : Disjoint I C) (disY : Disjoint J C)
    (full : ∀ i ∈ C, a i = some true ∧ c i = some true) :
    touchedLoss a c (I ∪ C) (J ∪ C) σ =
      touchedLoss a c I J σ + ∑ i ∈ C,
        (2 - fraction (post c J (σ i)) - fraction (post a (I ∪ C) (σ.symm i))) := by
  let f (i : Fin n) := fraction (a i) * fraction (c (σ i))
  let U := I ∪ J.image σ.symm
  have first : (∑ i ∈ C, if i ∉ U then f i else 0) =
      ∑ i ∈ C, fraction (post c J (σ i)) := by
    refine sum_congr rfl fun i hi => ?_
    have free := disjoint_left.mp disX.symm hi
    have hit : i ∈ J.image σ.symm ↔ σ i ∈ J := by simp [Equiv.symm_apply_eq]
    by_cases hj : σ i ∈ J <;> simp [U, free, hit, hj, f, post, (full i hi).1, fraction]
  have second : (∑ i ∈ C.image σ.symm, if i ∉ U ∪ C then f i else 0) =
      ∑ i ∈ C, fraction (post a (I ∪ C) (σ.symm i)) := by
    rw [sum_image σ.symm.injective.injOn]
    refine sum_congr rfl fun i hi => ?_
    have free : σ.symm i ∉ J.image σ.symm := by
      intro hit
      obtain ⟨j,hj,eq⟩ := mem_image.mp hit
      exact disjoint_left.mp disY.symm hi (σ.symm.injective eq ▸ hj)
    have hit : σ.symm i ∈ U ∪ C ↔ σ.symm i ∈ I ∪ C := by
      simp only [U, mem_union, free, or_false]
    by_cases hx : σ.symm i ∈ I ∪ C <;>
      simp only [hit, hx, post, f, σ.apply_symm_apply, (full i hi).2] <;> simp [fraction]
  have parts : (I ∪ C) ∪ (J ∪ C).image σ.symm = (U ∪ C) ∪ C.image σ.symm := by
    unfold U
    rw [image_union, ← Finset.union_assoc (I ∪ C), Finset.union_assoc I C,
      Finset.union_comm C (J.image σ.symm), ← Finset.union_assoc I (J.image σ.symm)]
  have saved : (∑ i ∈ (I ∪ C) ∪ (J ∪ C).image σ.symm, f i) =
      (∑ i ∈ U, f i) + (∑ i ∈ C, fraction (post c J (σ i))) +
        ∑ i ∈ C, fraction (post a (I ∪ C) (σ.symm i)) := by
    rw [parts, overlap_union (U ∪ C) _ f, overlap_union U C f, first, second]
  change 2 * ((I ∪ C).card : ℝ) - (∑ i ∈ (I ∪ C) ∪ (J ∪ C).image σ.symm, f i) =
    (2 * (I.card : ℝ) - ∑ i ∈ U, f i) + _
  rw [card_union_of_disjoint disX, Nat.cast_add, saved,
    sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

/-- A fixed pair costs one symbol. At a moved point, both surviving
exterior widths may be deducted from the two erased symbols. -/
theorem check_overlap (a c : Widths n) (I J C : Masks n) (σ : Equiv.Perm (Fin n))
    (disX : Disjoint I C) (disY : Disjoint J C)
    (full : ∀ i ∈ C, a i = some true ∧ c i = some true) :
    touchedLoss a c (I ∪ C) (J ∪ C) σ ≤
      touchedLoss a c I J σ + ∑ i ∈ C, if σ i = i then (1:ℝ) else
        2 - fraction (post c (J ∪ C) (σ i)) - fraction (post a (I ∪ C) (σ.symm i)) := by
  rw [check_overlap_exact a c I J C σ disX disY full]
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  by_cases fixed : σ i = i
  · have back : σ.symm i = i := σ.symm_apply_eq.mpr fixed.symm
    have free := disjoint_left.mp disY.symm hi
    rw [if_pos fixed, fixed, back]
    norm_num [post, free, hi, (full i hi).2, fraction]
  · rw [if_neg fixed]
    refine sub_le_sub (sub_le_sub_left ?_ _) le_rfl
    by_cases hit : σ i ∈ C
    · by_cases old : σ i ∈ J <;> simp [post, hit, old, (full _ hit).2, fraction]
    · simp [post, hit]

end Noncomputability.Sampling.Pivot

/-! ## Ordinary comparisons in the presence of equality checks -/

namespace Noncomputability.Sampling.Pivot.Test
open Nomination Finset
open scoped Classical

section
variable {n : ℕ}

private theorem ordinary_vertices (σ : Equiv.Perm (Fin n)) (E : Edges n) :
    E.image Prod.fst ∪ (E.image Prod.snd).image σ.symm = vertices σ E := by
  rw [image_image]
  ext i
  constructor
  · intro hi
    rcases mem_union.mp hi with hi | hi <;>
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi <;>
      exact mem_biUnion.mpr ⟨e,he,by simp [ends]⟩
  · intro hi
    obtain ⟨e,he,inc⟩ := mem_biUnion.mp hi
    rcases mem_insert.mp inc with front | back
    · exact mem_union_left _ (mem_image.mpr ⟨e,he,front.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e,he,(mem_singleton.mp back).symm⟩)

/-- A further erasure can only decrease a path's exterior penalty. The
penalty on a cycle is independent of the observations. -/
private theorem penalty_post {σ : Equiv.Perm (Fin n)} {C : Edges n}
    (L : Trace σ C) (a c : Widths n) (I J : Masks n) :
    L.penalty (post a I) (post c J) ≤ L.penalty a c := by
  have nn (x : Option Bool) : 0 ≤ fraction x := by
    rcases x with _ | ⟨_|_⟩ <;> norm_num [fraction]
  have le (u : Widths n) (S : Masks n) (i : Fin n) :
      fraction (post u S i) ≤ fraction (u i) := by
    rw [post]
    split
    · exact nn _
    · exact le_rfl
  unfold Trace.penalty
  split
  · exact le_rfl
  · exact mul_le_mul (le c J _) (le a I _) (nn _) (nn _)

end

variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) (π : Rule b n) (t : Noncomputability.Sampling.Nomination.Trial D n)
include v

private theorem ordinary_piece (C : Edges n)
    (hc : Component (T.σ π t.1) (T.arrows t.2) C) :
    (C.card : ℝ) - (∑ i ∈ vertices (T.σ π t.1) C,
      fraction (firstW t i) * fraction (secondW t (T.σ π t.1 i))) +
      toll (T.σ π t.1) (T.left t) (T.right t) C ≤
      endpointLoss (T.σ π t.1) (firstW t) (secondW t) C := by
  have sc := (T.simple v t).restrict hc.sub
  have ex := trace_exists sc hc.conn hc.nonempty
  let L := Classical.choice ex
  have full (i) : firstW t (L.src i) = some true ∧ secondW t (L.dst i) = some true := by
    have he := v.executed t (L.order i).val (hc.sub (L.order i).property)
    simp [Trace.src,Trace.dst,firstW,secondW,he.2.2.1,he.2.2.2,width]
  simp only [toll,endpointLoss,dif_pos ex]
  refine (add_le_add le_rfl (penalty_post L (firstW t) (secondW t)
    (erasedX T.G t) (erasedY T.G t))).trans_eq ?_
  exact L.trace_savings (firstW t) (secondW t) (firstW t) (secondW t) sc full
    (fun _ => ⟨rfl,rfl⟩)

/-- Only ordinary comparisons enter the overlap. The net width still uses
the observations left after every erasure, including the equality checks. -/
theorem ordinary_part :
    touchedLoss (firstW t) (secondW t) ((T.arrows t.2).image Prod.fst)
      ((T.arrows t.2).image Prod.snd) (T.σ π t.1) - T.net π t ≤ T.pathLoss π t := by
  have tails : ((T.arrows t.2).image Prod.fst).card = (T.arrows t.2).card :=
    card_image_of_injOn fun e he f hf eq => (T.simple v t).tail e he f hf eq
  have count := sum_pieces (T.σ π t.1) (T.arrows t.2) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at count
  have bound := sum_le_sum (s := pieces (T.σ π t.1) (T.arrows t.2))
    fun C hC => T.ordinary_piece v π t C (piece_component hC)
  rw [sum_add_distrib,sum_sub_distrib,count,sum_piece_vertices] at bound
  rw [touchedLoss,tails,ordinary_vertices,net,netWidth,pathLoss]
  refine (le_of_eq ?_).trans bound
  ring

end Noncomputability.Sampling.Pivot.Test

/-! ## Separating the two kinds of erasure -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) {S : Masks n} (h : T.ExactChecks S q)
include v h

/-- The loss on a single trial, before the fresh strings are added. -/
theorem checked_comparison (π : Rule b n) (t : Noncomputability.Sampling.Nomination.Trial D n) :
    erasedWidth T.G (T.σ π) t - T.net π t ≤
      T.pathLoss π t + T.checkTotal S (T.σ π t.1) t := by
  let I := (T.arrows t.2).image Prod.fst
  let J := (T.arrows t.2).image Prod.snd
  let C := checks S t.2
  have X : erasedX T.G t = I ∪ C := by
    ext i
    constructor
    · intro hX
      obtain ⟨j,ex⟩ := (mem_filter.mp hX).2
      rcases (h.rule t i j).mp ex with he|⟨_,hc⟩
      · exact mem_union_left _ (mem_image.mpr ⟨(i,j),he,rfl⟩)
      · exact mem_union_right _ hc
    · intro hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hi
        exact ⟨e.2,(h.rule t _ _).mpr (.inl he)⟩
      · exact ⟨i,(h.rule t i i).mpr (.inr ⟨rfl,hi⟩)⟩
  have Y : erasedY T.G t = J ∪ C := by
    ext j
    constructor
    · intro hY
      obtain ⟨i,ex⟩ := (mem_filter.mp hY).2
      rcases (h.rule t i j).mp ex with he|⟨rfl,hc⟩
      · exact mem_union_left _ (mem_image.mpr ⟨(i,j),he,rfl⟩)
      · exact mem_union_right _ hc
    · intro hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hj with hj|hj
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hj
        exact ⟨e.1,(h.rule t _ _).mpr (.inl he)⟩
      · exact ⟨j,(h.rule t j j).mpr (.inr ⟨rfl,hj⟩)⟩
  have dx : Disjoint I C := by
    refine disjoint_left.mpr fun i hi hc => ?_
    obtain ⟨⟨i,j⟩,he,rfl⟩ := mem_image.mp hi
    have eq : j = i := Sum.inr.inj ((v.executed t (i,j) he).2.2.1.symm.trans
      (mem_filter.mp hc).2.1)
    exact h.separate t.2 i hc (eq ▸ he)
  have dy : Disjoint J C := by
    refine disjoint_left.mpr fun j hj hc => ?_
    obtain ⟨⟨i,j⟩,he,rfl⟩ := mem_image.mp hj
    have eq : i = j := Sum.inr.inj ((v.executed t (i,j) he).2.2.2.symm.trans
      (mem_filter.mp hc).2.2)
    exact h.separate t.2 j hc (eq ▸ he)
  have full (i) (hi : i ∈ C) : firstW t i = some true ∧ secondW t i = some true := by
    obtain ⟨_,x,y⟩ := mem_filter.mp hi
    simp [firstW,secondW,x,y,Noncomputability.Sampling.Nomination.width]
  have cost : erasedWidth T.G (T.σ π) t ≤
      touchedLoss (firstW t) (secondW t) I J (T.σ π t.1) + T.checkTotal S (T.σ π t.1) t := by
    rw [erasedWidth,checkTotal,Test.left,Test.right,X,Y]
    exact check_overlap _ _ I J C _ dx dy full
  calc
    _ ≤ (touchedLoss (firstW t) (secondW t) I J (T.σ π t.1) - T.net π t) +
        T.checkTotal S (T.σ π t.1) t := by linarith only [cost]
    _ ≤ _ := add_le_add (T.ordinary_part v π t) le_rfl

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CheckAverage -/
section
/-! # Averaging the contribution of the checked positions -/

/-! ## Mean erasure cost at a checked representative -/

namespace Noncomputability.Sampling.Pivot.Test
open Nomination Finset

variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) {S : Masks n} (h : T.ExactChecks S q)
include v h

/-- Checking i prescribes its two nominations. Products of missing
fractions on the remaining ports retain their unconditional means. -/
theorem check_miss (i : Fin n) (hi : i ∈ S) (A B : Masks n) :
    (∑ w : Flags n, if i ∈ checks S w then T.flagMass w *
      ((∏ j ∈ A \ {i}, (1 - fraction (width (w.1 j)))) *
       ∏ j ∈ B \ {i}, (1 - fraction (width (w.2 j)))) else 0) =
      q^6 * ((∏ j ∈ A \ {i}, (1 - meanFraction T.p j)) *
        ∏ j ∈ B \ {i}, (1 - meanFraction T.r j)) := by
  have hx := required_mean T.p v.pp {i} A id (q^3) (by simpa using h.first i hi)
  have hy := required_mean T.r v.rr {i} B id (q^3) (by simpa using h.second i hi)
  simp only [card_singleton, pow_one] at hx hy
  conv_rhs => rw [show q^6 = q^3*q^3 by ring, mul_mul_mul_comm, ← hx, ← hy]
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases hs : s i = .inr i <;> by_cases ht : t i = .inr i <;>
    simp [checks, hi, hs, ht, flagMass]
  ring

/-- On a moved vertex the unobserved fractions at the two exterior
ports add. At a fixed vertex there is only one symbol to erase. -/
theorem check_exterior (σ : Equiv.Perm (Fin n)) (i : Fin n) (hi : i ∈ S) :
    (∑ w : Flags n, if i ∈ checks S w then
      T.flagMass w * checkCost σ (fun j => fraction (width (w.1 j)))
        (fun j => fraction (width (w.2 j))) i else 0) =
      q^6 * checkCost σ (meanFraction T.p) (meanFraction T.r) i := by
  by_cases fixed : σ i = i
  · simpa [checkCost, fixed] using T.check_miss v h i hi ∅ ∅
  have moved : σ.symm i ≠ i := fun eq =>
    fixed ((congrArg σ eq.symm).trans (σ.apply_symm_apply i))
  have hx := T.check_miss v h i hi {σ.symm i} ∅
  have hy := T.check_miss v h i hi ∅ {σ i}
  have ax := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.mpr moved)
  have ay := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.mpr fixed)
  simp only [ax, ay, empty_sdiff, prod_empty, prod_singleton, one_mul, mul_one] at hx hy
  simp only [checkCost, if_neg fixed]
  rw [show 2 - meanFraction T.r (σ i) - meanFraction T.p (σ.symm i) =
      (1 - meanFraction T.p (σ.symm i)) + (1 - meanFraction T.r (σ i)) by ring,
    mul_add, ← hx, ← hy, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : i ∈ checks S w
  · simp only [if_pos hw]
    ring
  · simp only [if_neg hw, add_zero]

end Noncomputability.Sampling.Pivot.Test

/-! ## Averaging the cost of all equality checks -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) {S : Masks n} (h : T.ExactChecks S q)
include v h

private theorem one_check (d : D) (σ : Equiv.Perm (Fin n)) (i : Fin n) (hi : i ∈ S) :
    (∑ w : Flags n, if i ∈ checks S w then T.flagMass w *
      checkCost σ (fraction ∘ T.left (d,w)) (fraction ∘ T.right (d,w)) i else 0) ≤
      q^6 * checkCost σ (meanFraction T.p) (meanFraction T.r) i + 2 * (Δ:ℝ) * q^8 := by
  have ex := T.check_exterior v h σ i hi
  rw [← ex]
  by_cases fixed : σ i = i
  · simp only [checkCost,if_pos fixed]
    exact le_add_of_nonneg_right (by positivity)
  have back : σ.symm i ≠ i := fun e => fixed (σ.symm_apply_eq.mp e).symm
  have x := T.interference_X v h d i (σ.symm i) hi back
  have y := T.interference_Y v h d i (σ i) hi fixed
  have budget := add_le_add x y
  rw [show (2:ℝ)*Δ*q^8 = Δ*q^8 + Δ*q^8 by ring]
  refine le_trans ?_ (add_le_add le_rfl budget)
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  by_cases hit : i ∈ checks S w
  · simp only [hit, true_and, if_true, checkCost, if_neg fixed, Function.comp_apply,
      Test.left, Test.right]
    have missed (a : Widths n) (I : Masks n) (j : Fin n) :
        T.flagMass w * (fraction (a j) - fraction (post a I j)) ≤
          if j ∈ I then T.flagMass w else 0 := by
      by_cases hj : j ∈ I
      · rw [if_pos hj,post,if_pos hj]
        refine mul_le_of_le_one_right (T.flagMass_nonneg v w) ?_
        rcases a j with _|(_|_) <;> norm_num [fraction]
      · simp [post,hj]
    have right := missed (secondW (d,w)) (erasedY T.G (d,w)) (σ i)
    have left := missed (firstW (d,w)) (erasedX T.G (d,w)) (σ.symm i)
    simp only [firstW,secondW] at left right
    linarith only [left,right]
  · simp [hit]

/-- Each of the two exterior ports can be affected by at most Δ
other operations, each requiring two further nominations. -/
theorem mean_checks (d : D) (σ : Equiv.Perm (Fin n)) :
    (∑ w : Flags n, T.flagMass w * T.checkTotal S σ (d,w)) ≤
      q^6 * (∑ i ∈ S, checkCost σ (meanFraction T.p) (meanFraction T.r) i) +
        S.card * (2 * (Δ:ℝ) * q^8) := by
  simp only [checkTotal,checks,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  have bound := sum_le_sum (s := S) fun i hi => T.one_check v h d σ i hi
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at bound
  refine le_trans ?_ bound
  refine sum_le_sum fun i hi => le_of_eq ?_
  simp only [checks,mem_filter,hi,true_and]

end Test

end Noncomputability.Sampling.Pivot

/-! ## Averaging ordinary comparisons and equality checks -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {n Δ b : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) {S : Masks n} (h : T.ExactChecks S q)
include v h

/-- The joint bound for erasures and ordinary differences, averaged
over flags and data with a data-dependent matching. -/
theorem checked_loss (π : Rule b n) :
    (∑ t, T.w t * (erasedWidth T.G (T.σ π) t - T.net π t)) ≤
      (∑ z, law T.base (fun d => (T.X d,T.Y d)) z *
        (T.meanLoss (π z) +
          q^6 * ∑ i ∈ S, checkCost (π z) (meanFraction T.p) (meanFraction T.r) i)) +
        S.card * (2 * (Δ:ℝ) * q^8) := by
  let F (σ : Equiv.Perm (Fin n)) := T.meanLoss σ +
    q^6 * ∑ i ∈ S, checkCost σ (meanFraction T.p) (meanFraction T.r) i
  let err := (S.card : ℝ) * (2 * (Δ:ℝ) * q^8)
  have atBase (d : D) :
      (∑ u : Flags n, T.flagMass u *
        (T.pathLoss π (d,u) + T.checkTotal S (T.σ π d) (d,u))) ≤ F (T.σ π d) + err := by
    simp only [mul_add, sum_add_distrib]
    unfold F
    rw [add_assoc]
    exact add_le_add le_rfl (T.mean_checks v h d (T.σ π d))
  calc
    _ ≤ ∑ d, T.base d * (F (T.σ π d) + err) := by
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun d _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (atBase d) (v.pos d))
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (T.checked_comparison v h π (d,u))
        (mul_nonneg (v.pos d) (T.flagMass_nonneg v u))
    _ = (∑ d, T.base d * F (T.σ π d)) + err := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, v.one, one_mul]
    _ = _ := by
      refine congrArg (fun r : ℝ => r + err) ?_
      simp only [law, sum_mul, ite_mul, zero_mul]
      rw [sum_comm (s := (univ : Finset (Arrays b n)))]
      simp [Test.σ, F]

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.GraphLossPost -/
section
/-! # Endpoint losses under additional erasures and the mean cost of checks -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset
open scoped Classical

/-- Erasing more port reports can only increase the loss at open ends. -/
theorem graph_loss_post {n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (E : Edges n) (I J : Masks n) :
    graphLoss σ a c E ≤ graphLoss σ (post a I) (post c J) E := by
  have nn (x : Option Bool) : 0 ≤ 1 - fraction x := by
    rcases x with _ | (_ | _) <;> norm_num [fraction]
  have mono (d : Widths n) (S : Masks n) (i : Fin n) :
      1 - fraction (d i) ≤ 1 - fraction (post d S i) := by
    by_cases hi : i ∈ S
    · rcases hx : d i with _ | (_ | _) <;> norm_num [post, hi, fraction]
    · simp [post, hi]
  unfold graphLoss
  refine sum_le_sum fun C _ => ?_
  unfold endpointLoss
  split
  · dsimp only
    split
    · exact le_rfl
    · exact mul_le_mul (mono _ _ _) (mono _ _ _) (nn _) (nn _)
  · exact le_rfl

/-- Average the exterior cost of each check before other comparisons erase reports. -/
theorem check_cost_mean {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ)
    {q κ : ℝ} (v : T.Valid q κ) {S : Masks n} (h : T.ExactChecks S q)
    (σ : Equiv.Perm (Fin n)) :
    (∑ w : Flags n, T.flagMass w * ∑ i ∈ checks S w,
      checkCost σ (fun j => fraction (width (w.1 j)))
        (fun j => fraction (width (w.2 j))) i) =
      q^6 * ∑ i ∈ S, checkCost σ (meanFraction T.p) (meanFraction T.r) i := by
  simp only [checks,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simpa only [checks,mem_filter,hi,true_and] using T.check_exterior v h σ i hi

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CopyComparisons -/
section
/-! # Entropy after the ordinary comparisons and the diagonal erasures -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Erase the checked pairs first. This can only increase the loss on
the ordinary arrows, and none of their full endpoints is erased. -/
theorem copy_comparisons {b n : ℕ} (even : 2 ∣ b) (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (binary : ∀ j, c j ≠ some false) (h : Tables b n) (E : Edges n) (C : Masks n)
    (simple : Simple E) (ordinary : ∀ e ∈ E, a e.1 = some true ∧ c e.2 = some true)
    (full : ∀ i ∈ C, a i = some true ∧ c i = some true)
    (left : Disjoint (E.image Prod.fst) C) (right : Disjoint (E.image Prod.snd) C) :
    copyBits (copyAfter σ (post a C) (post c C) h E) ≤
      (b:ℝ) * ((∑ i, Repair.jointWidth (fraction (a i)) (fraction (c (σ i)))) -
        graphLoss σ a c E - ∑ i ∈ C, checkCost σ (fraction ∘ a) (fraction ∘ c) i) := by
  have bin (j) : post c C j ≠ some false := by
    by_cases hj : j ∈ C <;> simp [post,hj,binary j]
  have kept (e) (he : e ∈ E) : post a C e.1 = some true ∧ post c C e.2 = some true := by
    have x := disjoint_left.mp left (mem_image_of_mem Prod.fst he)
    have y := disjoint_left.mp right (mem_image_of_mem Prod.snd he)
    simpa only [post,if_neg x,if_neg y] using ordinary e he
  have del := copy_delete_bits even σ a c binary h C C
  rw [copy_report_bits even σ a c binary h] at del
  have g := copy_graph_loss even σ _ _ bin h E simple kept
  have hn : 0 ≤ (b:ℝ) := by positivity
  have first := mul_le_mul_of_nonneg_left (copy_check_width σ a c C full) hn
  have second := mul_le_mul_of_nonneg_left (graph_loss_post σ a c E C C) hn
  linarith only [del,g,first,second]

namespace Test

/-- The exterior ports at a moved check retain their unconditional
means. Thus the expected cost is computed from the mean widths. -/
theorem copy_mean {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ)
    {q κ : ℝ} (v : T.Valid q κ) (even : 2 ∣ b) (binary : T.BinarySecond)
    {S : Masks n} (checked : T.ExactChecks S q) (σ : Equiv.Perm (Fin n))
    (h : Flags n → Tables b n) :
    T.copyMean S σ h ≤ (b:ℝ) *
      ((∑ w : Flags n, T.flagMass w * ∑ i,
        Repair.jointWidth (fraction (width (w.1 i))) (fraction (width (w.2 (σ i))))) -
        T.meanLoss σ - q^6 * ∑ i ∈ S, checkCost σ (meanFraction T.p) (meanFraction T.r) i) := by
  rw [← check_cost_mean T v checked σ,meanLoss,← sum_sub_distrib,← sum_sub_distrib,
    mul_sum,copyMean]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : T.flagMass w = 0
  · simp [hw]
  obtain ⟨bin,simple,ordinary,full,left,right⟩ := T.copy_flags v binary checked w hw
  rw [← mul_sub,← mul_sub,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (copy_comparisons even σ _ _ bin (h w) _ _ simple ordinary full left right)
    (T.flagMass_nonneg v w)

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.CopyWidthMean -/
section
/-! # Mean joint width of matched copies before comparisons -/

namespace Noncomputability.Sampling.Pivot.Test
open Nomination Finset

private theorem independent_width {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (x : I → ℝ) (y : J → ℝ) :
    (∑ z : I × J, (p z.1 * q z.2) * Repair.jointWidth (x z.1) (y z.2)) =
      Repair.jointWidth (∑ i, p i * x i) (∑ j, q j * y j) := by
  calc
    _ = (∑ i, p i * x i) * (∑ j, q j) + (∑ i, p i) * (∑ j, q j * y j) -
        (∑ i, p i * x i) * (∑ j, q j * y j) := by
      rw [Fintype.sum_prod_type]
      simp only [sum_mul]
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      refine sum_congr rfl fun j _ => ?_
      unfold Repair.jointWidth
      ring
    _ = _ := by rw [hp,hq,mul_one,one_mul,Repair.jointWidth]

variable {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) (σ : Equiv.Perm (Fin n))
include v

/-- Even for a fixed point of the matching, the two public choices are
independent. Their mean widths therefore determine the mean joint width. -/
theorem copy_width_mean :
    (∑ w : Flags n, T.flagMass w *
      (∑ i, Repair.jointWidth (fraction (width (w.1 i))) (fraction (width (w.2 (σ i)))))) =
      ∑ i, Repair.jointWidth (meanFraction T.p i) (meanFraction T.r (σ i)) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact (independent_width _ _ (product_mass T.p v.pp) (product_mass T.r v.rr)
    (fun s => fraction (width (s i))) (fun t => fraction (width (t (σ i))))).trans
    (congrArg₂ Repair.jointWidth (product_coordinate T.p v.pp i (fun x => fraction (width x)))
      (product_coordinate T.r v.rr (σ i) (fun y => fraction (width y))))

/-- When the matching preserves types, each site contributes the same
sum of widths, namely the undeleted width minus the baseline deletion cost. -/
theorem copy_width_typed {m k : ℕ} (e : Repair.Port m (Fin k) ≃ Fin n)
    (typed : ∀ i, (e.symm (σ (e i))).2 = i.2) (x a p : ℝ) (δ : Fin k → ℝ)
    (first : ∀ i, meanFraction T.p (e i) = Repair.firstWidth x a (δ i.2))
    (second : ∀ i, meanFraction T.r (e i) = Repair.secondWidth p (δ i.2)) :
    (∑ w : Flags n, T.flagMass w *
      (∑ i, Repair.jointWidth (fraction (width (w.1 i))) (fraction (width (w.2 (σ i)))))) =
      (m+1 : ℝ) * ((k:ℝ) * Repair.jointWidth x p - Repair.Tdel x a p δ) := by
  have partner (i) : meanFraction T.r (σ (e i)) = Repair.secondWidth p (δ i.2) := by
    simpa only [e.apply_symm_apply,typed] using second (e.symm (σ (e i)))
  rw [T.copy_width_mean v σ, ← Equiv.sum_comp e (fun i =>
    Repair.jointWidth (meanFraction T.p i) (meanFraction T.r (σ i))), Fintype.sum_prod_type]
  simp only [first, partner, sum_const, card_univ, PermutationTest.Site, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
  rw [Repair.Tdel,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_sub_cancel]

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.RootedModel -/
section
/-! # Rooted contributions of length at most three -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {k : ℕ}

/-- The second port matched to vertex b is π b. -/
def link (π : Equiv.Perm (Fin k)) (G : Edges k) (a b : Fin k) := (a,π b) ∈ G

def pathWeight (x y : Fin k → ℝ) (s t : Fin k) := (1 - y s) * (1 - x t)

/-- Use the physical first and second widths. For the start vertex the
second width is evaluated at its matched port. In a cycle the rooted
weight is divided by the number of possible starts. -/
def rootOne (π : Equiv.Perm (Fin k)) (G : Edges k) (x y : Fin k → ℝ) :=
  ∑ a, ∑ b, if link π G a b then pathWeight x (y ∘ π) a b else 0

def rootTwo (π : Equiv.Perm (Fin k)) (G : Edges k) (x y : Fin k → ℝ) :=
  ∑ a, ∑ b, ∑ c, if link π G a b ∧ link π G b c then
    (if a = c then (1:ℝ)/2 else pathWeight x (y ∘ π) a c) else 0

def rootThree (π : Equiv.Perm (Fin k)) (G : Edges k) (x y : Fin k → ℝ) :=
  ∑ a, ∑ b, ∑ c, ∑ d, if link π G a b ∧ link π G b c ∧ link π G c d ∧ a ≠ c ∧ b ≠ d then
    (if a = d then (1:ℝ)/3 else pathWeight x (y ∘ π) a d) else 0

def layer (π : Equiv.Perm (Fin k)) (G : Edges k) (x y : Fin k → ℝ) (z : ℝ) (j : ℕ) :=
  ∑ C ∈ (shortSets π G).filter (fun C => C.card = j), walkValue π x y z C

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.RootLiftModel -/
section
/-! # The site reached after each target in a type walk -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PermutationTest
variable {k n N : ℕ}

def matchLift (e : Repair.Port n (Fin k) ≃ Fin N) (σ : Fin k → Perm n) :=
  (e.symm.trans (Repair.typed σ)).trans e

def portLift (e : Repair.Port n (Fin k) ≃ Fin N) (x : Fin k → ℝ) (i : Fin N) :=
  x (e.symm i).2

/-- Starting at site v, follow two successive targets b and c. -/
def pairWeight (σ : Fin k → Perm n) (x y : Fin k → ℝ) (a b c : Fin k) (v : Site n) :=
  if a = c ∧ v = σ c (σ b v) then (1:ℝ)/2 else pathWeight x y a c

/-- A two-step return to the same type and site at either end repeats
a port. A three-step return closes a cycle. -/
def tripleWeight (σ : Fin k → Perm n) (x y : Fin k → ℝ) (a b c d : Fin k) (v : Site n) :=
  if (a ≠ c ∨ v ≠ σ c (σ b v)) ∧ (b ≠ d ∨ σ b v ≠ σ d (σ c (σ b v))) then
    (if a = d ∧ v = σ d (σ c (σ b v)) then (1:ℝ)/3 else pathWeight x y a d) else 0

def liftedTwo (H : Edges k) (σ : Fin k → Perm n) (x y : Fin k → ℝ) :=
  ∑ a, ∑ b, ∑ c, if (a,b) ∈ H ∧ (b,c) ∈ H then ∑ v, pairWeight σ x y a b c v else 0

def liftedThree (H : Edges k) (σ : Fin k → Perm n) (x y : Fin k → ℝ) :=
  ∑ a, ∑ b, ∑ c, ∑ d, if (a,b) ∈ H ∧ (b,c) ∈ H ∧ (c,d) ∈ H then
    ∑ v, tripleWeight σ x y a b c d v else 0

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.ReturnModel -/
section
/-! # Two-step and three-step failures in a type walk -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PermutationTest
variable {n k : ℕ}

def returnTwo (σ : Fin k → Perm n) (a b c : Fin k) : ℝ :=
  if a = c then dist ((σ b).trans (σ c)) (Equiv.refl _) else 0

def returnThree (σ : Fin k → Perm n) (a b c d : Fin k) : ℝ :=
  if a = d then dist (((σ b).trans (σ c)).trans (σ d)) (Equiv.refl _) else 0

/-- The three-step contribution for one starting site with all site
permutations trivial. A repeated port gives zero. -/
def baseThree (x y : Fin k → ℝ) (a b c d : Fin k) : ℝ :=
  if a ≠ c ∧ b ≠ d then (if a = d then (1:ℝ)/3 else pathWeight x y a d) else 0

/-- Sum over type walks of length three. -/
def typeSum (H : Edges k) (f : Fin k → Fin k → Fin k → Fin k → ℝ) :=
  ∑ a, ∑ b, ∑ c, ∑ d, if (a,b) ∈ H ∧ (b,c) ∈ H ∧ (c,d) ∈ H then f a b c d else 0

end Noncomputability.Sampling.Pivot
end
end


