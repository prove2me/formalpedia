-- Prove2me | solution 1 for TriFreeEst247.Aux.removal_from_tester
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:47.167938+00:00
-- url     : https://prove2.me/submissions/a547f2ed-b385-4eed-a838-44529573a23a

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_1b.hex_8d.Def_TriFreeEst247_Main_GraphModel

open Finset

namespace TriFreeEst247.FG

lemma exists_perm_ext {r n : ℕ} (ι e : Fin r ↪ Fin n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, τ (ι i) = e i := by
  classical
  let E : {x // x ∈ Set.range ι} ≃ {x // x ∈ Set.range e} :=
    ((Equiv.ofInjective ι ι.injective).symm.trans (Equiv.ofInjective e e.injective))
  refine ⟨E.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem E (ι i) ⟨i, rfl⟩]
  simp [E]

lemma card_fiber_const {r n : ℕ} (ι e : Fin r ↪ Fin n) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => ι.trans π.toEmbedding = e)).card =
    (univ.filter (fun π : Equiv.Perm (Fin n) => ι.trans π.toEmbedding = ι)).card := by
  classical
  obtain ⟨τ, hτ⟩ := exists_perm_ext ι e
  refine Finset.card_bij' (fun π _ => τ⁻¹ * π) (fun π _ => τ * π) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    ext i
    have := congrArg (fun f => f i) hπ
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this ⊢
    rw [Equiv.Perm.mul_apply, this, ← hτ i]; simp
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    ext i
    have := congrArg (fun f => f i) hπ
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this ⊢
    rw [Equiv.Perm.mul_apply, this, hτ i]
  · intro π _; simp
  · intro π _; simp

lemma perm_sum_eq {r n : ℕ} (ι : Fin r ↪ Fin n) {β : Type*} [AddCommMonoid β]
    (f : (Fin r ↪ Fin n) → β) :
    ∑ π : Equiv.Perm (Fin n), f (ι.trans π.toEmbedding) =
      (univ.filter (fun π : Equiv.Perm (Fin n) => ι.trans π.toEmbedding = ι)).card •
        ∑ e, f e := by
  classical
  rw [← Finset.sum_fiberwise (univ : Finset (Equiv.Perm (Fin n)))
    (fun π => ι.trans π.toEmbedding) (fun π => f (ι.trans π.toEmbedding)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f e), Finset.sum_const, card_fiber_const]
  intro π hπ
  simp only [mem_filter] at hπ
  rw [hπ.2]

lemma card_perm_eq {r n : ℕ} (ι : Fin r ↪ Fin n) :
    Fintype.card (Equiv.Perm (Fin n)) =
      (univ.filter (fun π : Equiv.Perm (Fin n) => ι.trans π.toEmbedding = ι)).card *
        Fintype.card (Fin r ↪ Fin n) := by
  have := perm_sum_eq ι (fun _ => (1 : ℕ))
  simpa [Finset.card_univ, mul_comm] using this

lemma perm_avg {r n : ℕ} (ι : Fin r ↪ Fin n) (f : (Fin r ↪ Fin n) → ℝ) :
    (Fintype.card (Fin r ↪ Fin n) : ℝ) * ∑ π : Equiv.Perm (Fin n), f (ι.trans π.toEmbedding) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ e, f e := by
  rw [perm_sum_eq ι f, card_perm_eq ι, nsmul_eq_mul]
  push_cast; ring

lemma perm_sum_indep {r n : ℕ} (ι ι' : Fin r ↪ Fin n) (f : (Fin r ↪ Fin n) → ℝ) :
    ∑ π : Equiv.Perm (Fin n), f (ι.trans π.toEmbedding) =
      ∑ π : Equiv.Perm (Fin n), f (ι'.trans π.toEmbedding) := by
  have h1 := perm_avg ι f
  have h2 := perm_avg ι' f
  have hpos : (0 : ℝ) < Fintype.card (Fin r ↪ Fin n) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨ι⟩
  have := h1.trans h2.symm
  exact mul_left_cancel₀ hpos.ne' this

end TriFreeEst247.FG

open Finset QAlgorithms

namespace TriFreeEst247.FG

variable {n : ℕ}

def addv (l : List (Fin n)) (x : Fin n) : List (Fin n) := if x ∈ l then l else l ++ [x]

def slotOf [NeZero n] (l : List (Fin n)) (x : Fin n) : Fin n := Fin.ofNat n (l.idxOf x)

def ren [NeZero n] {α : Type} (dflt : α) :
    DecisionTree (Fin n × Fin n) Bool α → List (Fin n) → ℕ → DecisionTree (Fin n × Fin n) Bool α
  | .leaf a, _, _ => .leaf a
  | .node _ _, _, 0 => .leaf dflt
  | .node p next, l, d+1 =>
      .node (slotOf (addv (addv l p.1) p.2) p.1, slotOf (addv (addv l p.1) p.2) p.2)
        (fun b => ren dflt (next b) (addv (addv l p.1) p.2) d)

def S (cs : List (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun π : Equiv.Perm (Fin n) => ∀ p ∈ cs, π p.1 = p.2)

def orc (a : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)) : Fin n × Fin n → Bool :=
  fun p => a (π p.1) (π p.2)

def rn [NeZero n] (l : List (Fin n)) (cs : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  cs.map (fun p => (slotOf l p.1, p.2))

lemma mem_addv (l : List (Fin n)) (x : Fin n) : x ∈ addv l x := by
  unfold addv; split_ifs with h <;> simp [h]

lemma sub_addv (l : List (Fin n)) (x : Fin n) {z : Fin n} (hz : z ∈ l) : z ∈ addv l x := by
  unfold addv; split_ifs <;> simp [hz]

lemma nodup_addv {l : List (Fin n)} (hl : l.Nodup) (x : Fin n) : (addv l x).Nodup := by
  unfold addv; split_ifs with h
  · exact hl
  · exact hl.append (List.nodup_singleton x) (by simpa using h)

lemma length_addv (l : List (Fin n)) (x : Fin n) : (addv l x).length ≤ l.length + 1 := by
  unfold addv; split_ifs <;> simp

lemma idxOf_addv (l : List (Fin n)) (x : Fin n) {z : Fin n} (hz : z ∈ l) :
    (addv l x).idxOf z = l.idxOf z := by
  unfold addv; split_ifs
  · rfl
  · exact List.idxOf_append_of_mem hz

lemma slotOf_addv [NeZero n] (l : List (Fin n)) (x : Fin n) {z : Fin n} (hz : z ∈ l) :
    slotOf (addv l x) z = slotOf l z := by
  unfold slotOf; rw [idxOf_addv l x hz]

lemma slotOf_val [NeZero n] {l : List (Fin n)} (hl : l.length ≤ n) {z : Fin n} (hz : z ∈ l) :
    (slotOf l z).val = l.idxOf z := by
  unfold slotOf
  rw [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (List.idxOf_lt_length_of_mem hz) hl)

lemma exists_perm_slot [NeZero n] {l : List (Fin n)} (hl : l.Nodup) (hln : l.length ≤ n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ z ∈ l, τ z = slotOf l z := by
  let ι : Fin l.length ↪ Fin n := ⟨fun i => l.get i, by intro i j h; exact (hl.get_inj_iff).1 h⟩
  let e : Fin l.length ↪ Fin n := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.2 hln⟩,
    fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  obtain ⟨τ, hτ⟩ := exists_perm_ext ι e
  refine ⟨τ, fun z hz => ?_⟩
  have hlt := List.idxOf_lt_length_of_mem hz
  have h1 := hτ ⟨l.idxOf z, hlt⟩
  change τ (l.get ⟨l.idxOf z, hlt⟩) = ⟨l.idxOf z, _⟩ at h1
  rw [List.idxOf_get hlt] at h1
  rw [h1]
  apply Fin.ext
  rw [slotOf_val hln hz]

lemma card_S_rn [NeZero n] {l : List (Fin n)} (hl : l.Nodup) (hln : l.length ≤ n)
    (cs : List (Fin n × Fin n)) (hcs : ∀ p ∈ cs, p.1 ∈ l) :
    (S (rn l cs)).card = (S cs).card := by
  obtain ⟨τ, hτ⟩ := exists_perm_slot hl hln
  refine Finset.card_bij' (fun π _ => π * τ) (fun σ _ => σ * τ⁻¹) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [S, rn, mem_filter, mem_univ, true_and, List.mem_map] at hπ ⊢
    intro p hp
    rw [Equiv.Perm.mul_apply, hτ p.1 (hcs p hp)]
    exact hπ _ ⟨p, hp, rfl⟩
  · intro σ hσ
    simp only [S, rn, mem_filter, mem_univ, true_and, List.mem_map] at hσ ⊢
    rintro _ ⟨p, hp, rfl⟩
    simp only [Equiv.Perm.mul_apply]
    rw [← hτ p.1 (hcs p hp)]
    simpa using hσ p hp
  · intro π _; simp
  · intro σ _; simp

lemma S_fiber (cs : List (Fin n × Fin n)) (x y : Fin n) (v : Fin n × Fin n) :
    (S cs).filter (fun π => (π x, π y) = v) = S ((x, v.1) :: (y, v.2) :: cs) := by
  ext π
  simp only [S, mem_filter, mem_univ, true_and, List.mem_cons, forall_eq_or_imp]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]; exact ⟨rfl, rfl, h1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h3, by rw [h1, h2]⟩

lemma sum_S_split {β : Type*} [AddCommMonoid β] (cs : List (Fin n × Fin n)) (x y : Fin n)
    (g : Fin n × Fin n → Equiv.Perm (Fin n) → β) :
    ∑ π ∈ S cs, g (π x, π y) π = ∑ v : Fin n × Fin n, ∑ π ∈ S ((x, v.1) :: (y, v.2) :: cs), g v π := by
  rw [← Finset.sum_fiberwise (S cs) (fun π => (π x, π y))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [S_fiber]
  refine Finset.sum_congr rfl fun π hπ => ?_
  rw [← S_fiber] at hπ
  simp only [mem_filter] at hπ
  rw [hπ.2]

theorem canon_sum [NeZero n] {α : Type} {β : Type*} [AddCommMonoid β]
    (a : Fin n → Fin n → Bool) (f : α → β) (dflt : α) (t : DecisionTree (Fin n × Fin n) Bool α) :
    ∀ (d : ℕ) (l : List (Fin n)) (cs : List (Fin n × Fin n)), l.Nodup → l.length + 2 * d ≤ n →
      (∀ p ∈ cs, p.1 ∈ l) → (∀ π ∈ S cs, t.queries (orc a π) ≤ d) →
      ∑ π ∈ S cs, f (t.eval (orc a π)) = ∑ π ∈ S (rn l cs), f ((ren dflt t l d).eval (orc a π)) := by
  induction t with
  | leaf a0 =>
    intro d l cs hl hln hcs _
    simp only [DecisionTree.eval, ren, Finset.sum_const]
    rw [card_S_rn hl (by omega) cs hcs]
  | node p next ih =>
    intro d l cs hl hln hcs hq
    cases d with
    | zero =>
      have hS : S cs = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro π hπ
        have := hq π hπ
        simp [DecisionTree.queries] at this
      have hS' : S (rn l cs) = ∅ := by
        rw [← Finset.card_eq_zero, card_S_rn hl (by omega) cs hcs, hS, Finset.card_empty]
      rw [hS, hS']; simp
    | succ d =>
      obtain ⟨x, y⟩ := p
      have hl'n : (addv (addv l x) y).Nodup := nodup_addv (nodup_addv hl x) y
      have hl'len : (addv (addv l x) y).length + 2 * d ≤ n := by
        have h1 : (addv (addv l x) y).length ≤ (addv l x).length + 1 := length_addv _ _
        have h2 : (addv l x).length ≤ l.length + 1 := length_addv _ _
        omega
      have hxl' : x ∈ addv (addv l x) y := sub_addv _ _ (mem_addv l x)
      have hyl' : y ∈ addv (addv l x) y := mem_addv _ _
      have hsub : ∀ z ∈ l, z ∈ addv (addv l x) y := fun z hz => sub_addv _ _ (sub_addv _ _ hz)
      have hslot : ∀ z ∈ l, slotOf (addv (addv l x) y) z = slotOf l z := by
        intro z hz
        rw [slotOf_addv _ _ (sub_addv _ _ hz), slotOf_addv _ _ hz]
      have hren : ren dflt (DecisionTree.node (x, y) next) l (d+1) =
          .node (slotOf (addv (addv l x) y) x, slotOf (addv (addv l x) y) y)
            (fun b => ren dflt (next b) (addv (addv l x) y) d) := rfl
      rw [hren]
      generalize addv (addv l x) y = l' at *

      have hL : ∑ π ∈ S cs, f ((DecisionTree.node (x, y) next).eval (orc a π)) =
          ∑ v : Fin n × Fin n, ∑ π ∈ S ((x, v.1) :: (y, v.2) :: cs),
            f ((next (a v.1 v.2)).eval (orc a π)) := by
        simp only [DecisionTree.eval]
        exact sum_S_split cs x y (fun v π => f ((next (a v.1 v.2)).eval (orc a π)))
      have hR : ∑ π ∈ S (rn l cs), f ((DecisionTree.node (slotOf l' x, slotOf l' y)
            (fun b => ren dflt (next b) l' d)).eval (orc a π)) =
          ∑ v : Fin n × Fin n, ∑ π ∈ S ((slotOf l' x, v.1) :: (slotOf l' y, v.2) :: rn l cs),
            f ((ren dflt (next (a v.1 v.2)) l' d).eval (orc a π)) := by
        simp only [DecisionTree.eval]
        exact sum_S_split (rn l cs) (slotOf l' x) (slotOf l' y)
          (fun v π => f ((ren dflt (next (a v.1 v.2)) l' d).eval (orc a π)))
      rw [hL, hR]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hrn : rn l' ((x, v.1) :: (y, v.2) :: cs) =
          (slotOf l' x, v.1) :: (slotOf l' y, v.2) :: rn l cs := by
        simp only [rn, List.map_cons, List.cons.injEq, true_and]
        refine List.map_congr_left fun p hp => ?_
        rw [hslot p.1 (hcs p hp)]
      rw [← hrn]
      refine ih (a v.1 v.2) d l' _ hl'n hl'len ?_ ?_
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact hxl'
        · exact hyl'
        · exact hsub _ (hcs p hp)
      · intro π hπ
        simp only [S, mem_filter, mem_univ, true_and, List.mem_cons, forall_eq_or_imp] at hπ
        have hπS : π ∈ S cs := by simp only [S, mem_filter, mem_univ, true_and]; exact hπ.2.2
        have h := hq π hπS
        simp only [DecisionTree.queries] at h
        have e : orc a π (x, y) = a v.1 v.2 := by simp [orc, hπ.1, hπ.2.1]
        rw [e] at h
        omega

lemma ren_local [NeZero n] {α : Type} (dflt : α) (t : DecisionTree (Fin n × Fin n) Bool α) :
    ∀ (d : ℕ) (l : List (Fin n)), l.length + 2 * d ≤ n →
      ∀ O O' : Fin n × Fin n → Bool,
      (∀ i j : Fin n, i.val < l.length + 2 * d → j.val < l.length + 2 * d → O (i, j) = O' (i, j)) →
      (ren dflt t l d).eval O = (ren dflt t l d).eval O' := by
  induction t with
  | leaf a0 => intro d l _ O O' _; simp [ren, DecisionTree.eval]
  | node p next ih =>
    intro d l hln O O' hO
    cases d with
    | zero => simp [ren, DecisionTree.eval]
    | succ d =>
      obtain ⟨x, y⟩ := p
      have hlen : (addv (addv l x) y).length ≤ l.length + 2 := by
        have h1 : (addv (addv l x) y).length ≤ (addv l x).length + 1 := length_addv _ _
        have h2 : (addv l x).length ≤ l.length + 1 := length_addv _ _
        omega
      have hxl' : x ∈ addv (addv l x) y := sub_addv _ _ (mem_addv l x)
      have hyl' : y ∈ addv (addv l x) y := mem_addv _ _
      have hren : ren dflt (DecisionTree.node (x, y) next) l (d+1) =
          .node (slotOf (addv (addv l x) y) x, slotOf (addv (addv l x) y) y)
            (fun b => ren dflt (next b) (addv (addv l x) y) d) := rfl
      rw [hren]
      generalize addv (addv l x) y = l' at *
      have hl'n : l'.length ≤ n := by omega
      have hx := slotOf_val hl'n hxl'
      have hy := slotOf_val hl'n hyl'
      have hx2 := List.idxOf_lt_length_of_mem hxl'
      have hy2 := List.idxOf_lt_length_of_mem hyl'
      simp only [DecisionTree.eval]
      rw [hO _ _ (by omega) (by omega)]
      exact ih _ d l' (by omega) O O' (fun i j hi hj => hO i j (by omega) (by omega))

end TriFreeEst247.FG

open Finset QAlgorithms TriFreeEst247.Main
open scoped ENNReal symmDiff

namespace TriFreeEst247.FG

variable {n : ℕ}

lemma op_true (A : RandDecisionTree (Fin n × Fin n) Bool Bool) (O : Fin n × Fin n → Bool) :
    outputProb A O (· = true) = ∑' t, A t * (if t.eval O = true then 1 else 0) := by
  unfold outputProb
  rw [PMF.map_comp, PMF.map_apply]
  refine tsum_congr fun t => ?_
  by_cases h : t.eval O = true <;> simp [h]

lemma op_false (A : RandDecisionTree (Fin n × Fin n) Bool Bool) (O : Fin n × Fin n → Bool) :
    outputProb A O (· = false) = ∑' t, A t * (if t.eval O = true then 0 else 1) := by
  unfold outputProb
  rw [PMF.map_comp, PMF.map_apply]
  refine tsum_congr fun t => ?_
  by_cases h : t.eval O = true <;> simp [h]

lemma op_sum (A : RandDecisionTree (Fin n × Fin n) Bool Bool) (O : Fin n × Fin n → Bool) :
    outputProb A O (· = true) + outputProb A O (· = false) = 1 := by
  rw [op_true, op_false, ← ENNReal.tsum_add]
  rw [← PMF.tsum_coe A]
  refine tsum_congr fun t => ?_
  by_cases h : t.eval O = true <;> simp [h]

lemma op_true_le_one (A : RandDecisionTree (Fin n × Fin n) Bool Bool) (O : Fin n × Fin n → Bool) :
    outputProb A O (· = true) ≤ 1 := by
  rw [← op_sum A O]; exact le_self_add

lemma acc_le_third (A : RandDecisionTree (Fin n × Fin n) Bool Bool) (O : Fin n × Fin n → Bool)
    (h : (2 / 3 : ℝ≥0∞) ≤ outputProb A O (· = false)) :
    (outputProb A O (· = true)).toReal ≤ 1 / 3 := by
  have hs := op_sum A O
  have hf : outputProb A O (· = false) ≠ ⊤ := by
    intro h'; rw [h'] at hs; simp at hs
  have ht : outputProb A O (· = true) ≠ ⊤ := by
    intro h'; rw [h'] at hs; simp at hs
  have := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add ht hf] at this
  have h2 : (2 / 3 : ℝ) ≤ (outputProb A O (· = false)).toReal := by
    have := (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num)) hf).2 h
    simpa [ENNReal.toReal_div] using this
  simp at this
  linarith

lemma acc_ge_two_third (A : RandDecisionTree (Fin n × Fin n) Bool Bool) (O : Fin n × Fin n → Bool)
    (h : (2 / 3 : ℝ≥0∞) ≤ outputProb A O (· = true)) :
    (2 / 3 : ℝ) ≤ (outputProb A O (· = true)).toReal := by
  have ht : outputProb A O (· = true) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (op_true_le_one A O)
  have := (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num)) ht).2 h
  simpa [ENNReal.toReal_div] using this

def viewE {s : ℕ} (a : Fin n → Fin n → Bool) (e : Fin s ↪ Fin n) : Fin s → Fin s → Bool :=
  fun i j => a (e i) (e j)

def extO {s : ℕ} (b : Fin s → Fin s → Bool) : Fin n × Fin n → Bool :=
  fun p => if h : p.1.val < s ∧ p.2.val < s then b ⟨p.1.val, h.1⟩ ⟨p.2.val, h.2⟩ else false

lemma S_nil : (S ([] : List (Fin n × Fin n))) = univ := by
  ext π; simp [S]

theorem canon_pmf [NeZero n] (A : RandDecisionTree (Fin n × Fin n) Bool Bool) (k : ℕ)
    (hA : RandMakesAtMost A k) (hs : 2 * k ≤ n) :
    ∃ F : (Fin (2 * k) → Fin (2 * k) → Bool) → ℝ, (∀ b, 0 ≤ F b ∧ F b ≤ 1) ∧
      ∀ a : Fin n → Fin n → Bool,
        ∑ π : Equiv.Perm (Fin n), (outputProb A (orc a π) (· = true)).toReal =
          ∑ π : Equiv.Perm (Fin n), F (viewE a ((Fin.castLEEmb hs).trans π.toEmbedding)) := by
  let FE : (Fin (2 * k) → Fin (2 * k) → Bool) → ℝ≥0∞ := fun b =>
    ∑' t, A t * (if (ren false t [] k).eval (extO b) = true then 1 else 0)
  have hFE : ∀ b, FE b ≤ 1 := by
    intro b
    calc FE b ≤ ∑' t, A t := ENNReal.tsum_le_tsum fun t => by
            split_ifs <;> simp
      _ = 1 := PMF.tsum_coe A
  refine ⟨fun b => (FE b).toReal, fun b => ⟨ENNReal.toReal_nonneg, ?_⟩, fun a => ?_⟩
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hFE b)
  have hne : ∀ b, FE b ≠ ⊤ := fun b => ne_top_of_le_ne_top ENNReal.one_ne_top (hFE b)
  have hne2 : ∀ π : Equiv.Perm (Fin n), outputProb A (orc a π) (· = true) ≠ ⊤ :=
    fun π => ne_top_of_le_ne_top ENNReal.one_ne_top (op_true_le_one A _)
  rw [← ENNReal.toReal_sum (fun π _ => hne2 π), ← ENNReal.toReal_sum (fun π _ => hne _)]
  congr 1
  simp only [op_true, FE]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
    ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun t => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  by_cases hAt : A t = 0
  · simp [hAt]
  congr 1
  have ht : t ∈ A.support := (PMF.mem_support_iff A t).2 hAt
  have hq := hA t ht
  have hc := canon_sum a (fun b : Bool => (if b = true then (1 : ℝ≥0∞) else 0)) false t k [] []
    List.nodup_nil (by simpa using hs) (by simp) (fun π _ => hq _)
  simp only [S_nil] at hc
  have hrn : rn ([] : List (Fin n)) ([] : List (Fin n × Fin n)) = [] := rfl
  rw [hrn, S_nil] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 2
  refine ren_local false t k [] (by simpa using hs) _ _ ?_
  intro i j hi hj
  simp only [List.length_nil, zero_add] at hi hj
  simp only [orc, extO, viewE, hi, hj, and_self, dite_true, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding]
  rfl

end TriFreeEst247.FG

open Finset QAlgorithms TriFreeEst247.Main
open scoped ENNReal symmDiff

namespace TriFreeEst247.FG

variable {n : ℕ}

lemma graphOracle_comap (K : Graph n) (π : Equiv.Perm (Fin n)) :
    graphOracle (K.comap π) = orc (fun x y => graphOracle K (x, y)) π := by
  funext p; rfl

lemma tf_comap (K : Graph n) (π : Equiv.Perm (Fin n)) (h : triangleFree K) :
    triangleFree (K.comap π) :=
  SimpleGraph.CliqueFree.comap ⟨(SimpleGraph.Embedding.comap π.toEmbedding K).toCopy⟩ h

lemma edges_map_coe (X : Graph n) (σ : Fin n ↪ Fin n) :
    (↑(edges (X.map σ)) : Set (Sym2 (Fin n))) = Sym2.map σ '' ↑(edges X) := by
  unfold edges
  simp [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_map]

lemma card_symm_map (K H : Graph n) (σ : Fin n ↪ Fin n) :
    (edges (K.map σ) ∆ edges (H.map σ)).card = (edges K ∆ edges H).card := by
  have hinj : Function.Injective (Sym2.map σ) := Sym2.map.injective σ.injective
  have : edges (K.map σ) ∆ edges (H.map σ) = (edges K ∆ edges H).image (Sym2.map σ) := by
    apply Finset.coe_injective
    rw [Finset.coe_symmDiff, Finset.coe_image, Finset.coe_symmDiff, edges_map_coe, edges_map_coe,
      Set.image_symmDiff hinj]
  rw [this, card_image_of_injective _ hinj]

lemma dist_set_bdd (K : Graph n) :
    BddBelow {r : ℝ | ∃ H : Graph n, triangleFree H ∧
      r = ((edges K ∆ edges H).card : ℝ) / (n : ℝ)^2} :=
  ⟨0, by rintro r ⟨H, _, rfl⟩; positivity⟩

lemma tf_bot (hn : 1 ≤ n) : triangleFree (⊥ : Graph n) :=
  SimpleGraph.cliqueFree_bot (by norm_num)

lemma comap_eq_map (K : Graph n) (π : Equiv.Perm (Fin n)) :
    K.comap π = K.map π.symm.toEmbedding := by
  ext x y
  have := @SimpleGraph.map_adj_apply _ _ K π.symm.toEmbedding (π x) (π y)
  simpa using this.symm

lemma dist_mono (hn : 1 ≤ n) (K : Graph n) (π : Equiv.Perm (Fin n)) :
    distance K ≤ distance (K.comap π) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc := comap_eq_map K π
  unfold distance
  apply le_csInf
  · exact ⟨_, ⊥, tf_bot hn, rfl⟩
  · rintro r ⟨H', hH', rfl⟩
    let H := H'.comap π.symm
    have hHH : H.map π.symm.toEmbedding = H' := by
      rw [← comap_eq_map]; ext x y; simp [H]
    have hH : triangleFree H := tf_comap H' π.symm hH'
    rw [hc, ← hHH, card_symm_map]
    exact csInf_le (dist_set_bdd K) ⟨H, hH, rfl⟩

lemma not_tf_of_far {ε : ℝ} (hε : 0 < ε) (K : Graph n) (h : ε ≤ distance K) : ¬ triangleFree K := by
  intro hK
  have : distance K ≤ 0 := by
    unfold distance
    exact csInf_le (dist_set_bdd K) ⟨K, hK, by simp⟩
  linarith

lemma one_le_triangles (K : Graph n) (h : ¬ triangleFree K) : 1 ≤ triangles K := by
  classical
  unfold triangleFree SimpleGraph.CliqueFree at h
  push Not at h
  obtain ⟨t, ht⟩ := h
  unfold triangles
  exact Finset.card_pos.2 ⟨t, (SimpleGraph.mem_cliqueFinset_iff).2 ht⟩

open Classical in
lemma ordered_tri_le (K : Graph n) :
    ((univ.filter (fun p : Fin n × Fin n × Fin n =>
      K.Adj p.1 p.2.1 ∧ K.Adj p.2.1 p.2.2 ∧ K.Adj p.2.2 p.1)).card : ℝ) ≤ 27 * triangles K := by
  classical
  set X := univ.filter (fun p : Fin n × Fin n × Fin n =>
      K.Adj p.1 p.2.1 ∧ K.Adj p.2.1 p.2.2 ∧ K.Adj p.2.2 p.1)
  let f : Fin n × Fin n × Fin n → Finset (Fin n) := fun p => {p.1, p.2.1, p.2.2}
  have himg : X.image f ⊆ K.cliqueFinset 3 := by
    intro b hb
    simp only [mem_image, X, mem_filter, mem_univ, true_and] at hb
    obtain ⟨p, ⟨h1, h2, h3⟩, rfl⟩ := hb
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    exact ⟨h1, h3.symm, h2⟩
  have hfib : ∀ b ∈ X.image f, (X.filter (fun p => f p = b)).card ≤ 27 := by
    intro b hb
    have hb3 : b.card = 3 := ((SimpleGraph.mem_cliqueFinset_iff).1 (himg hb)).card_eq
    calc (X.filter (fun p => f p = b)).card ≤ (b ×ˢ b ×ˢ b).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [mem_filter] at hp
          have := hp.2
          simp only [f] at this
          subst this
          simp
      _ = 27 := by simp [hb3]
  have h1 := Finset.card_le_mul_card_image X 27 hfib
  have h2 := Finset.card_le_card himg
  have : X.card ≤ 27 * triangles K := by
    unfold triangles
    calc X.card ≤ 27 * (X.image f).card := h1
      _ ≤ 27 * (K.cliqueFinset 3).card := Nat.mul_le_mul_left _ h2
  exact_mod_cast this

end TriFreeEst247.FG

open Finset QAlgorithms TriFreeEst247.Main
open scoped ENNReal symmDiff

namespace TriFreeEst247.FG

variable {n : ℕ}

lemma class_count (M : ℕ) (hM : 0 < M) (hn : 1 ≤ n) (r : ℕ) :
    (univ.filter (fun y : Fin n => y.val % M = r)).card ≤ (n - 1) / M + 1 := by
  have := Finset.card_le_card_of_injOn (s := univ.filter (fun y : Fin n => y.val % M = r))
    (t := range ((n - 1) / M + 1)) (fun y : Fin n => y.val / M)
    (by
      intro y _
      simp only [coe_range, Set.mem_Iio]
      have : y.val ≤ n - 1 := by omega
      have := Nat.div_le_div_right (c := M) this
      omega)
    (by
      intro y hy z hz hyz
      have hy' : y.val % M = r := by simpa using hy
      have hz' : z.val % M = r := by simpa using hz
      simp only at hyz
      apply Fin.ext
      rw [← Nat.div_add_mod y.val M, ← Nat.div_add_mod z.val M, hyz, hy', hz'])
  simpa using this

lemma pair_count (M : ℕ) (hM : 0 < M) (hn : 1 ≤ n) :
    ((univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ p.1.val % M = p.2.val % M)).card : ℝ) * M
      ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  have hinner : ∀ x : Fin n,
      (univ.filter (fun y : Fin n => x ≠ y ∧ x.val % M = y.val % M)).card ≤ (n - 1) / M := by
    intro x
    have hsub : insert x (univ.filter (fun y : Fin n => x ≠ y ∧ x.val % M = y.val % M)) ⊆
        univ.filter (fun y : Fin n => y.val % M = x.val % M) := by
      intro y hy
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hy ⊢
      rcases hy with rfl | ⟨_, h⟩
      · rfl
      · exact h.symm
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp)] at h1
    have h2 := class_count M hM hn (x.val % M)
    omega
  have hcard : (univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ p.1.val % M = p.2.val % M)).card
      = ∑ x : Fin n, (univ.filter (fun y : Fin n => x ≠ y ∧ x.val % M = y.val % M)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hle : (univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ p.1.val % M = p.2.val % M)).card * M
      ≤ n * (n - 1) := by
    rw [hcard]
    calc (∑ x : Fin n, (univ.filter (fun y : Fin n => x ≠ y ∧ x.val % M = y.val % M)).card) * M
        ≤ (∑ _x : Fin n, (n - 1) / M) * M := Nat.mul_le_mul_right _ (Finset.sum_le_sum fun x _ => hinner x)
      _ = n * ((n - 1) / M * M) := by simp [Finset.sum_const, mul_assoc]
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have : (((univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ p.1.val % M = p.2.val % M)).card * M
      : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast [Nat.cast_sub hn] at this
  exact this

end TriFreeEst247.FG

open Finset QAlgorithms TriFreeEst247.Main
open scoped ENNReal symmDiff

namespace TriFreeEst247.FG

variable {n : ℕ}

lemma card_emb2 (hn : 1 ≤ n) : (Fintype.card (Fin 2 ↪ Fin n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [Fintype.card_embedding_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Nat.descFactorial_succ]
  ring

lemma card_emb3 (hn : 3 ≤ n) :
    (Fintype.card (Fin 3 ↪ Fin n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rw [Fintype.card_embedding_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp [Nat.descFactorial_succ]
  ring

open Classical in
lemma pair_perm_bound (M : ℕ) (hM : 0 < M) (hn : 2 ≤ n) (u v : Fin n) (huv : u ≠ v) :
    ∑ π : Equiv.Perm (Fin n), (if (π u).val % M = (π v).val % M then (1 : ℝ) else 0)
      ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / M := by
  let ι2 : Fin 2 ↪ Fin n := ⟨![u, v], by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  let g : (Fin 2 ↪ Fin n) → ℝ := fun e => if (e 0).val % M = (e 1).val % M then 1 else 0
  have h1 := perm_avg ι2 g
  have hL : ∑ π : Equiv.Perm (Fin n), g (ι2.trans π.toEmbedding) =
      ∑ π : Equiv.Perm (Fin n), (if (π u).val % M = (π v).val % M then (1 : ℝ) else 0) := by
    rfl
  rw [hL] at h1
  set P2 := univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ p.1.val % M = p.2.val % M)
  have hg : ∑ e, g e ≤ (P2.card : ℝ) := by
    have : ∑ e, g e = ((univ.filter (fun e : Fin 2 ↪ Fin n =>
        (e 0).val % M = (e 1).val % M)).card : ℝ) := by
      simp [g, Finset.sum_boole]
    rw [this]
    have hc := Finset.card_le_card_of_injOn (s := univ.filter (fun e : Fin 2 ↪ Fin n =>
        (e 0).val % M = (e 1).val % M)) (t := P2) (fun e : Fin 2 ↪ Fin n => (e 0, e 1))
      (by
        intro e he
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, P2] at he ⊢
        exact ⟨fun h => absurd (e.injective h) (by decide), he⟩)
      (by
        intro e _ e' _ h
        simp only [Prod.mk.injEq] at h
        ext i; fin_cases i
        · simp [h.1]
        · simp [h.2])
    exact_mod_cast hc
  have hP2 := pair_count M hM (by omega : 1 ≤ n)
  have he2 := card_emb2 (by omega : 1 ≤ n)
  rw [← he2] at hP2
  have hpos : (0 : ℝ) < Fintype.card (Fin 2 ↪ Fin n) := by
    rw [he2]; have : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hN : (0 : ℝ) ≤ Fintype.card (Equiv.Perm (Fin n)) := by positivity
  rw [le_div_iff₀ hMpos]
  have key : (Fintype.card (Fin 2 ↪ Fin n) : ℝ) *
      (∑ π : Equiv.Perm (Fin n), (if (π u).val % M = (π v).val % M then (1 : ℝ) else 0)) * M ≤
      (Fintype.card (Fin 2 ↪ Fin n) : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    rw [h1]
    calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (∑ e, g e) * M
        = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((∑ e, g e) * M) := by ring
      _ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (P2.card * M) := by
          apply mul_le_mul_of_nonneg_left _ hN
          exact mul_le_mul_of_nonneg_right hg hMpos.le
      _ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (Fintype.card (Fin 2 ↪ Fin n) : ℝ) :=
          mul_le_mul_of_nonneg_left hP2 hN
      _ = _ := mul_comm _ _
  rw [mul_assoc] at key
  exact le_of_mul_le_mul_left key hpos

open Classical in
lemma tri_perm_bound (hn : 3 ≤ n) (G : Graph n) (i j l : Fin n) :
    ∑ ρ : Equiv.Perm (Fin n),
      (if G.Adj (ρ i) (ρ j) ∧ G.Adj (ρ j) (ρ l) ∧ G.Adj (ρ l) (ρ i) then (1 : ℝ) else 0)
      ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (27 * triangles G) /
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  have he3 := card_emb3 hn
  have hpos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (0:ℝ) < (n:ℝ) - 2 := by linarith
    have h2 : (0:ℝ) < (n:ℝ) - 1 := by linarith
    positivity
  have hN : (0 : ℝ) ≤ Fintype.card (Equiv.Perm (Fin n)) := by positivity
  by_cases hd : i ≠ j ∧ j ≠ l ∧ l ≠ i
  · obtain ⟨hij, hjl, hli⟩ := hd
    let ι3 : Fin 3 ↪ Fin n := ⟨![i, j, l], by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
    let g : (Fin 3 ↪ Fin n) → ℝ := fun e =>
      if G.Adj (e 0) (e 1) ∧ G.Adj (e 1) (e 2) ∧ G.Adj (e 2) (e 0) then 1 else 0
    have h1 := perm_avg ι3 g
    have hL : ∑ π : Equiv.Perm (Fin n), g (ι3.trans π.toEmbedding) =
        ∑ ρ : Equiv.Perm (Fin n),
          (if G.Adj (ρ i) (ρ j) ∧ G.Adj (ρ j) (ρ l) ∧ G.Adj (ρ l) (ρ i) then (1 : ℝ) else 0) := by
      rfl
    rw [hL, he3] at h1
    have hg : ∑ e, g e ≤ 27 * (triangles G : ℝ) := by
      have : ∑ e, g e = ((univ.filter (fun e : Fin 3 ↪ Fin n =>
          G.Adj (e 0) (e 1) ∧ G.Adj (e 1) (e 2) ∧ G.Adj (e 2) (e 0))).card : ℝ) := by
        simp [g, Finset.sum_boole]
      rw [this]
      refine le_trans ?_ (ordered_tri_le G)
      have hc := Finset.card_le_card_of_injOn (s := univ.filter (fun e : Fin 3 ↪ Fin n =>
          G.Adj (e 0) (e 1) ∧ G.Adj (e 1) (e 2) ∧ G.Adj (e 2) (e 0)))
        (t := univ.filter (fun p : Fin n × Fin n × Fin n =>
          G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1))
        (fun e : Fin 3 ↪ Fin n => (e 0, e 1, e 2))
        (by
          intro e he
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at he ⊢
          exact he)
        (by
          intro e _ e' _ h
          simp only [Prod.mk.injEq] at h
          ext x; fin_cases x
          · simp [h.1]
          · simp [h.2.1]
          · simp [h.2.2])
      exact_mod_cast hc
    rw [le_div_iff₀ hpos, mul_comm]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hg hN
  · have : ∀ ρ : Equiv.Perm (Fin n),
        ¬ (G.Adj (ρ i) (ρ j) ∧ G.Adj (ρ j) (ρ l) ∧ G.Adj (ρ l) (ρ i)) := by
      intro ρ ⟨h1, h2, h3⟩
      apply hd
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · subst h; exact G.loopless.irrefl _ h1
      · subst h; exact G.loopless.irrefl _ h2
      · subst h; exact G.loopless.irrefl _ h3
    simp only [this, if_false, Finset.sum_const_zero]
    positivity

end TriFreeEst247.FG

open Finset QAlgorithms TriFreeEst247.Main
open scoped ENNReal symmDiff

namespace TriFreeEst247.FG

open Classical in
theorem core_bound (ε : ℝ) (hε : 0 < ε) (k : ℕ) (A : GraphAlgorithm Bool)
    (hA : hasQueryBound A k) (hT : isTester ε A) (n : ℕ) (hn : 1 ≤ n) (G : Graph n)
    (hG : ε ≤ distance G) :
    (n : ℝ) ^ 3 / (10 ^ 7 * ((k : ℝ) + 1) ^ 6) ≤ triangles G := by
  have hk6 : (0 : ℝ) < 10 ^ 7 * ((k : ℝ) + 1) ^ 6 := by positivity
  set M : ℕ := 6 * ((2 * k) ^ 2 + 1) with hMdef
  have hMR : (M : ℝ) ≤ 24 * ((k : ℝ) + 1) ^ 2 := by
    simp only [hMdef]; push_cast; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hsM : 2 * k ≤ M := by
    have : 2 * k ≤ (2 * k) ^ 2 + 1 := by nlinarith
    omega
  have hM6 : 6 ≤ M := by
    have : 1 ≤ (2 * k) ^ 2 + 1 := by omega
    omega
  have hfinal : ∀ T : ℝ, (n : ℝ) ^ 3 ≤ 486 * (M : ℝ) ^ 3 * T →
      (n : ℝ) ^ 3 / (10 ^ 7 * ((k : ℝ) + 1) ^ 6) ≤ T := by
    intro T hT'
    rw [div_le_iff₀ hk6]
    have hM0 : (0 : ℝ) ≤ M := by positivity
    have h3 : (M : ℝ) ^ 3 ≤ (24 * ((k : ℝ) + 1) ^ 2) ^ 3 := pow_le_pow_left₀ hM0 hMR 3
    have hTnn : 0 ≤ T := by
      by_contra hneg; push Not at hneg
      have : 486 * (M : ℝ) ^ 3 * T ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
      have : (n : ℝ) ^ 3 ≤ 0 := hT'.trans this
      have : (0 : ℝ) < (n : ℝ) ^ 3 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      linarith
    have : 486 * (M : ℝ) ^ 3 * T ≤ 486 * (24 * ((k : ℝ) + 1) ^ 2) ^ 3 * T := by
      apply mul_le_mul_of_nonneg_right _ hTnn
      linarith
    nlinarith [pow_nonneg (show (0:ℝ) ≤ (k:ℝ) + 1 by positivity) 6]
  by_cases hnM : n < M
  · have hT1 : (1 : ℝ) ≤ triangles G := by
      exact_mod_cast one_le_triangles G (not_tf_of_far hε G hG)
    apply hfinal
    have h1 : (n : ℝ) ≤ M := by exact_mod_cast hnM.le
    have h0 : (0 : ℝ) ≤ n := by positivity
    have : (n : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ h0 h1 3
    nlinarith [pow_nonneg (show (0:ℝ) ≤ M by positivity) 3]
  push Not at hnM
  apply hfinal
  have hn3 : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hs : 2 * k ≤ n := le_trans hsM hnM
  have hM0 : 0 < M := by omega
  obtain ⟨F, hF01, hFeq⟩ := canon_pmf (A n) k (hA n) hs
  set ι := Fin.castLEEmb hs with hι
  set aG : Fin n → Fin n → Bool := fun x y => graphOracle G (x, y) with haG
  let Φ : (Fin n → Fin n → Bool) → ℝ := fun b =>
    ∑ π : Equiv.Perm (Fin n), F (viewE b (ι.trans π.toEmbedding))
  have hΦ : ∀ K : Graph n, ∑ π : Equiv.Perm (Fin n),
      (outputProb (A n) (graphOracle (K.comap π)) (· = true)).toReal =
        Φ (fun x y => graphOracle K (x, y)) := by
    intro K; simp only [graphOracle_comap]; exact hFeq _
  set N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) with hNdef
  have hN : 0 < N := by
    simp only [hNdef]; exact_mod_cast Fintype.card_pos
  have hΦnn : ∀ b, 0 ≤ Φ b := fun b => Finset.sum_nonneg fun π _ => (hF01 _).1

  have hfar : Φ aG ≤ N / 3 := by
    rw [← hΦ G]
    calc ∑ π : Equiv.Perm (Fin n), (outputProb (A n) (graphOracle (G.comap π)) (· = true)).toReal
        ≤ ∑ _π : Equiv.Perm (Fin n), (1 / 3 : ℝ) :=
          Finset.sum_le_sum fun π _ =>
            acc_le_third _ _ ((hT n hn (G.comap π)).2 (hG.trans (dist_mono hn G π)))
      _ = N / 3 := by simp [N]; ring

  let cm : Fin n → Fin n := fun x => ⟨x.val % M, lt_of_lt_of_le (Nat.mod_lt _ hM0) hnM⟩
  let B : Equiv.Perm (Fin n) → Graph n := fun ρ =>
    { Adj := fun x y => cm x ≠ cm y ∧ G.Adj (ρ (cm x)) (ρ (cm y))
      symm := ⟨fun x y h => ⟨Ne.symm h.1, h.2.symm⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }

  have hlow : ∀ ρ, (2 / 3) * N * (if triangleFree (B ρ) then (1 : ℝ) else 0) ≤
      Φ (fun x y => graphOracle (B ρ) (x, y)) := by
    intro ρ
    split_ifs with h
    · rw [← hΦ]
      calc (2 / 3) * N * 1 = ∑ _π : Equiv.Perm (Fin n), (2 / 3 : ℝ) := by simp [N]; ring
        _ ≤ _ := Finset.sum_le_sum fun π _ =>
            acc_ge_two_third _ _ ((hT n hn _).1 (tf_comap _ π h))
    · simp only [mul_zero]; exact hΦnn _

  let good : Equiv.Perm (Fin n) → Prop := fun π =>
    ∀ i j : Fin (2 * k), i ≠ j → cm (π (ι i)) ≠ cm (π (ι j))
  have hper : ∀ π : Equiv.Perm (Fin n),
      ∑ ρ : Equiv.Perm (Fin n), F (viewE (fun x y => graphOracle (B ρ) (x, y)) (ι.trans π.toEmbedding))
        ≤ Φ aG + N * (if good π then 0 else 1) := by
    intro π
    by_cases hg : good π
    · simp only [hg, if_true, mul_zero, add_zero]
      let e : Fin (2 * k) ↪ Fin n := ⟨fun i => cm (π (ι i)), by
        intro i j h; by_contra hne; exact hg i j hne h⟩
      have hv : ∀ ρ : Equiv.Perm (Fin n),
          viewE (fun x y => graphOracle (B ρ) (x, y)) (ι.trans π.toEmbedding) =
            viewE aG (e.trans ρ.toEmbedding) := by
        intro ρ
        funext i j
        simp only [viewE, haG, graphOracle, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        by_cases hij : i = j
        · subst hij
          rw [decide_eq_decide]
          constructor
          · intro h; exact absurd h ((B ρ).loopless.irrefl _)
          · intro h; exact absurd h (G.loopless.irrefl _)
        · rw [decide_eq_decide]
          have hne := hg i j hij
          constructor
          · intro h; exact h.2
          · intro h; exact ⟨hne, h⟩
      calc ∑ ρ : Equiv.Perm (Fin n),
            F (viewE (fun x y => graphOracle (B ρ) (x, y)) (ι.trans π.toEmbedding))
          = ∑ ρ : Equiv.Perm (Fin n), F (viewE aG (e.trans ρ.toEmbedding)) := by
            refine Finset.sum_congr rfl fun ρ _ => ?_; rw [hv]
        _ = Φ aG := perm_sum_indep e ι (fun e' => F (viewE aG e'))
        _ ≤ Φ aG := le_rfl
    · simp only [hg, if_false, mul_one]
      calc ∑ ρ : Equiv.Perm (Fin n),
            F (viewE (fun x y => graphOracle (B ρ) (x, y)) (ι.trans π.toEmbedding))
          ≤ ∑ _ρ : Equiv.Perm (Fin n), (1 : ℝ) := Finset.sum_le_sum fun ρ _ => (hF01 _).2
        _ = N := by simp [N]
        _ ≤ Φ aG + N := by linarith [hΦnn aG]

  have hbad : ∑ π : Equiv.Perm (Fin n), (if good π then (0 : ℝ) else 1) ≤ N / 6 := by
    have hpt : ∀ π : Equiv.Perm (Fin n), (if good π then (0 : ℝ) else 1) ≤
        ∑ p : Fin (2 * k) × Fin (2 * k),
          (if p.1 ≠ p.2 ∧ (π (ι p.1)).val % M = (π (ι p.2)).val % M then (1 : ℝ) else 0) := by
      intro π
      by_cases hg : good π
      · simp only [hg, if_true]
        exact Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
      · simp only [hg, if_false]
        simp only [good, not_forall, not_not, exists_prop] at hg
        obtain ⟨i, j, hij, hc⟩ := hg
        have hc' : (π (ι i)).val % M = (π (ι j)).val % M := by
          have := congrArg Fin.val hc; simpa [cm] using this
        have := Finset.single_le_sum (f := fun p : Fin (2 * k) × Fin (2 * k) =>
          (if p.1 ≠ p.2 ∧ (π (ι p.1)).val % M = (π (ι p.2)).val % M then (1 : ℝ) else 0))
          (fun p _ => by split_ifs <;> norm_num) (Finset.mem_univ (i, j))
        simpa [hij, hc'] using this
    calc ∑ π : Equiv.Perm (Fin n), (if good π then (0 : ℝ) else 1)
        ≤ ∑ π : Equiv.Perm (Fin n), ∑ p : Fin (2 * k) × Fin (2 * k),
          (if p.1 ≠ p.2 ∧ (π (ι p.1)).val % M = (π (ι p.2)).val % M then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun π _ => hpt π
      _ = ∑ p : Fin (2 * k) × Fin (2 * k), ∑ π : Equiv.Perm (Fin n),
          (if p.1 ≠ p.2 ∧ (π (ι p.1)).val % M = (π (ι p.2)).val % M then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ ≤ ∑ _p : Fin (2 * k) × Fin (2 * k), N / M := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hp : p.1 = p.2
          · simp only [hp, ne_eq, not_true_eq_false, false_and, if_false, Finset.sum_const_zero]
            positivity
          · have hne : ι p.1 ≠ ι p.2 := fun h => hp (ι.injective h)
            have := pair_perm_bound M hM0 (by omega) (ι p.1) (ι p.2) hne
            simpa [hp] using this
      _ = (2 * k : ℝ) ^ 2 * (N / M) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
      _ ≤ N / 6 := by
          have hMR' : (6 : ℝ) * ((2 * k : ℝ) ^ 2 + 1) = M := by simp only [hMdef]; push_cast; ring
          have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
          rw [mul_div_assoc', div_le_div_iff₀ hMpos (by norm_num)]
          nlinarith

  have hsumΦ_up : ∑ ρ : Equiv.Perm (Fin n), Φ (fun x y => graphOracle (B ρ) (x, y)) ≤
      N * Φ aG + N * (N / 6) := by
    calc ∑ ρ : Equiv.Perm (Fin n), Φ (fun x y => graphOracle (B ρ) (x, y))
        = ∑ π : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n),
            F (viewE (fun x y => graphOracle (B ρ) (x, y)) (ι.trans π.toEmbedding)) :=
          Finset.sum_comm
      _ ≤ ∑ π : Equiv.Perm (Fin n), (Φ aG + N * (if good π then 0 else 1)) :=
          Finset.sum_le_sum fun π _ => hper π
      _ = N * Φ aG + N * ∑ π : Equiv.Perm (Fin n), (if good π then (0 : ℝ) else 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [N]
      _ ≤ N * Φ aG + N * (N / 6) := by
          have := mul_le_mul_of_nonneg_left hbad hN.le; linarith
  have hsumΦ_low : (2 / 3) * N * ∑ ρ : Equiv.Perm (Fin n),
      (if triangleFree (B ρ) then (1 : ℝ) else 0) ≤
      ∑ ρ : Equiv.Perm (Fin n), Φ (fun x y => graphOracle (B ρ) (x, y)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ρ _ => hlow ρ
  have hsplit : ∑ ρ : Equiv.Perm (Fin n), (if triangleFree (B ρ) then (1 : ℝ) else 0) +
      ∑ ρ : Equiv.Perm (Fin n), (if triangleFree (B ρ) then (0 : ℝ) else 1) = N := by
    rw [← Finset.sum_add_distrib]
    simp only [N]
    rw [Finset.card_univ.symm, Finset.cast_card]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    split_ifs <;> norm_num
  have hntf : N / 4 ≤ ∑ ρ : Equiv.Perm (Fin n), (if triangleFree (B ρ) then (0 : ℝ) else 1) := by
    have h1 := hsumΦ_low.trans hsumΦ_up
    have h2 : N * Φ aG ≤ N * (N / 3) := mul_le_mul_of_nonneg_left hfar hN.le
    have h3 : (2 / 3) * N * ∑ ρ : Equiv.Perm (Fin n), (if triangleFree (B ρ) then (1 : ℝ) else 0)
        ≤ N * (3 / 4 * N) := by nlinarith
    have h4 : ∑ ρ : Equiv.Perm (Fin n), (if triangleFree (B ρ) then (1 : ℝ) else 0) ≤ 3 / 4 * N := by
      have : N * ((2 / 3) * ∑ ρ : Equiv.Perm (Fin n), (if triangleFree (B ρ) then (1 : ℝ) else 0))
          ≤ N * ((2 / 3) * (3 / 4 * N)) := by nlinarith
      have := le_of_mul_le_mul_left this hN
      linarith
    linarith

  set D3 : ℝ := (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) with hD3
  have hD3pos : 0 < D3 := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn3
    have h1 : (0:ℝ) < (n:ℝ) - 2 := by linarith
    have h2 : (0:ℝ) < (n:ℝ) - 1 := by linarith
    positivity
  let cl : Fin M → Fin n := fun i => Fin.castLE hnM i
  have hntf_up : ∑ ρ : Equiv.Perm (Fin n), (if triangleFree (B ρ) then (0 : ℝ) else 1) ≤
      (M : ℝ) ^ 3 * (N * (27 * triangles G) / D3) := by
    have hpt : ∀ ρ : Equiv.Perm (Fin n), (if triangleFree (B ρ) then (0 : ℝ) else 1) ≤
        ∑ q : Fin M × Fin M × Fin M,
          (if G.Adj (ρ (cl q.1)) (ρ (cl q.2.1)) ∧ G.Adj (ρ (cl q.2.1)) (ρ (cl q.2.2)) ∧
            G.Adj (ρ (cl q.2.2)) (ρ (cl q.1)) then (1 : ℝ) else 0) := by
      intro ρ
      by_cases htf : triangleFree (B ρ)
      · simp only [htf, if_true]
        exact Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
      · simp only [htf, if_false]
        unfold triangleFree SimpleGraph.CliqueFree at htf
        push Not at htf
        obtain ⟨t, ht⟩ := htf
        rw [SimpleGraph.is3Clique_iff] at ht
        obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
        let q : Fin M × Fin M × Fin M :=
          (⟨a.val % M, Nat.mod_lt _ hM0⟩, ⟨b.val % M, Nat.mod_lt _ hM0⟩, ⟨c.val % M, Nat.mod_lt _ hM0⟩)
        have hcl : ∀ x : Fin n, cl ⟨x.val % M, Nat.mod_lt _ hM0⟩ = cm x := fun x => rfl
        have hq : G.Adj (ρ (cl q.1)) (ρ (cl q.2.1)) ∧ G.Adj (ρ (cl q.2.1)) (ρ (cl q.2.2)) ∧
            G.Adj (ρ (cl q.2.2)) (ρ (cl q.1)) := by
          simp only [q, hcl]
          exact ⟨hab.2, hbc.2, hac.2.symm⟩
        have := Finset.single_le_sum (f := fun q : Fin M × Fin M × Fin M =>
          (if G.Adj (ρ (cl q.1)) (ρ (cl q.2.1)) ∧ G.Adj (ρ (cl q.2.1)) (ρ (cl q.2.2)) ∧
            G.Adj (ρ (cl q.2.2)) (ρ (cl q.1)) then (1 : ℝ) else 0))
          (fun p _ => by split_ifs <;> norm_num) (Finset.mem_univ q)
        simpa [hq] using this
    calc ∑ ρ : Equiv.Perm (Fin n), (if triangleFree (B ρ) then (0 : ℝ) else 1)
        ≤ ∑ ρ : Equiv.Perm (Fin n), ∑ q : Fin M × Fin M × Fin M,
          (if G.Adj (ρ (cl q.1)) (ρ (cl q.2.1)) ∧ G.Adj (ρ (cl q.2.1)) (ρ (cl q.2.2)) ∧
            G.Adj (ρ (cl q.2.2)) (ρ (cl q.1)) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun ρ _ => hpt ρ
      _ = ∑ q : Fin M × Fin M × Fin M, ∑ ρ : Equiv.Perm (Fin n),
          (if G.Adj (ρ (cl q.1)) (ρ (cl q.2.1)) ∧ G.Adj (ρ (cl q.2.1)) (ρ (cl q.2.2)) ∧
            G.Adj (ρ (cl q.2.2)) (ρ (cl q.1)) then (1 : ℝ) else 0) := Finset.sum_comm
      _ ≤ ∑ _q : Fin M × Fin M × Fin M, N * (27 * triangles G) / D3 :=
          Finset.sum_le_sum fun q _ => tri_perm_bound hn3 G _ _ _
      _ = (M : ℝ) ^ 3 * (N * (27 * triangles G) / D3) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  have hD3n : (n : ℝ) ^ 3 ≤ 9 / 2 * D3 := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn3
    simp only [hD3]
    have h0 : (0:ℝ) ≤ (n:ℝ) * ((n:ℝ) - 3) := by nlinarith
    nlinarith [mul_nonneg h0 (show (0:ℝ) ≤ 7 / 2 * n - 3 by linarith)]
  have hfin : D3 ≤ 108 * (M : ℝ) ^ 3 * triangles G := by
    have h := hntf.trans hntf_up
    have hT0 : (0 : ℝ) ≤ triangles G := by positivity
    rw [show (M : ℝ) ^ 3 * (N * (27 * triangles G) / D3) =
      N * (27 * (M : ℝ) ^ 3 * triangles G / D3) by ring] at h
    have h' : 1 / 4 ≤ 27 * (M : ℝ) ^ 3 * triangles G / D3 := by
      have : N * (1 / 4) ≤ N * (27 * (M : ℝ) ^ 3 * triangles G / D3) := by linarith
      exact le_of_mul_le_mul_left this hN
    rw [le_div_iff₀ hD3pos] at h'
    linarith
  nlinarith

theorem removal_from_tester_proof :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ (k : ℕ) (A : GraphAlgorithm Bool),
      hasQueryBound A k → isTester ε A → isRemovalBound ε (C * ((k : ℝ) + 1) ^ 6) := by
  refine ⟨10 ^ 7, by norm_num, fun ε hε k A hA hT => ⟨?_, fun n hn G hG => ?_⟩⟩
  · have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 6 := one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    nlinarith
  · exact core_bound ε hε k A hA hT n hn G hG

end TriFreeEst247.FG

open TriFreeEst247.Main in
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ (k : ℕ) (A : GraphAlgorithm Bool),
      hasQueryBound A k → isTester ε A → isRemovalBound ε (C * ((k : ℝ) + 1) ^ 6) :=
  TriFreeEst247.FG.removal_from_tester_proof
