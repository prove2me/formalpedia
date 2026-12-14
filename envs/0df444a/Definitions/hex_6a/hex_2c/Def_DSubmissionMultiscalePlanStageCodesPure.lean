-- Prove2me | Definitions.hex_6a.hex_2c.Def_DSubmissionMultiscalePlanStageCodesPure
-- name    : DSubmissionMultiscalePlanStageCodesPure
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:05:48.397212+00:00
-- url     : https://prove2.me/theorems/6a2c34d6-d1a9-5f35-8e4a-a8e2d7df2c30
-- title:
--   D module Submission.Multiscale.PlanStageCodesPure
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh

set_option autoImplicit false

/-! # Stage A1 (codes), pure part: greedy covers on codes, mixed-radix enumerations

* `greedy_map`: `Cover.greedy` commutes with encodings of candidates and items whenever the
  cover relation is read off the codes. No injectivity is needed: the tie-breaking of
  `Cover.best` (first candidate of maximal gain) only depends on the order of the candidate
  list, which `List.map` keeps.
* `gstep`/`gstep_iter`: the greedy cover as an iterated state update `(items, chosen)`, the
  shape of the RAM loop; `best_take_succ` gives `Cover.best` as a loop over the candidates.
* `sufN`: the codes of `Enum.allPi` under a weighted digit encoding (`map_allPi_sufN`),
  built position by position (`sufN_succ'`), with the tape of one step as a `Tape.tab`
  (`ofList_flatMap_map`) and size bounds (`sufN_bound`). -/

namespace Multiscale.PlanStageCodes
open OAI.PowerSaving Finset
open Multiscale.PlanCanList (ofList optEnc)

/-! ## The greedy cover on codes -/

section GreedyMap
variable {α ι : Type} [DecidableEq α]

/-- One step of the fold of `Cover.best`. -/
def bstep (covers : ι → α → Bool) (items : List α) (acc : Option ι) (c : ι) : Option ι :=
  match acc with
  | none => some c
  | some b => if Cover.gain covers items b < Cover.gain covers items c then some c else some b

omit [DecidableEq α] in
theorem best_eq (covers : ι → α → Bool) (cands : List ι) (items : List α) :
    Cover.best covers cands items = cands.foldl (bstep covers items) none := by
  unfold Cover.best
  exact congrArg (fun g => List.foldl g none cands)
    (funext fun acc => funext fun c => by cases acc <;> rfl)

omit [DecidableEq α] in
theorem gain_map (covers : ι → α → Bool) (cv : ℕ → ℕ → Bool) (ec : ι → ℕ) (ea : α → ℕ)
    (h : ∀ c x, cv (ec c) (ea x) = covers c x) (items : List α) (c : ι) :
    Cover.gain cv (items.map ea) (ec c) = Cover.gain covers items c := by
  unfold Cover.gain
  rw [List.filter_map, List.length_map]
  have : (cv (ec c) ∘ ea) = covers c := funext fun x => h c x
  rw [this]

theorem best_map (covers : ι → α → Bool) (cv : ℕ → ℕ → Bool) (ec : ι → ℕ) (ea : α → ℕ)
    (h : ∀ c x, cv (ec c) (ea x) = covers c x) (cands : List ι) (items : List α) :
    Cover.best cv (cands.map ec) (items.map ea) = (Cover.best covers cands items).map ec := by
  rw [best_eq, best_eq, List.foldl_map]
  suffices H : ∀ (l : List ι) (acc : Option ι),
      l.foldl (fun acc c => bstep cv (items.map ea) acc (ec c)) (acc.map ec) =
        (l.foldl (bstep covers items) acc).map ec from H cands none
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons c l ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    cases acc with
    | none => rfl
    | some b =>
      simp only [Option.map_some, bstep, gain_map covers cv ec ea h]
      split_ifs <;> rfl

theorem greedy_map (covers : ι → α → Bool) (cv : ℕ → ℕ → Bool) (ec : ι → ℕ) (ea : α → ℕ)
    (h : ∀ c x, cv (ec c) (ea x) = covers c x) (cands : List ι) :
    ∀ (fuel : ℕ) (items : List α),
      (Cover.greedy covers cands fuel items).map ec =
        Cover.greedy cv (cands.map ec) fuel (items.map ea)
  | 0, _ => rfl
  | fuel + 1, items => by
    rw [Cover.greedy, Cover.greedy]
    by_cases hi : items = []
    · subst hi; simp
    · have hi' : items.map ea ≠ [] := by simpa using hi
      rw [if_neg hi, if_neg hi', best_map covers cv ec ea h]
      cases hb : Cover.best covers cands items with
      | none => rfl
      | some c =>
        simp only [Option.map_some]
        rw [gain_map covers cv ec ea h]
        split_ifs with hg
        · rfl
        · rw [List.map_cons, greedy_map covers cv ec ea h cands fuel, List.filter_map]
          have : ((fun x => !cv (ec c) x) ∘ ea) = fun x => !covers c x :=
            funext fun x => by simp [h]
          rw [this]

end GreedyMap

/-! ## The greedy cover as a loop on code lists -/

section Loop

/-- One round of the greedy cover on the state `(remaining items, chosen candidates)`. -/
def gstep (cv : ℕ → ℕ → Bool) (cands : List ℕ) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  match Cover.best cv cands st.1 with
  | none => st
  | some c =>
    if st.1 = [] ∨ Cover.gain cv st.1 c = 0 then st
    else (st.1.filter fun x => !cv c x, st.2 ++ [c])

theorem gstep_iter (cv : ℕ → ℕ → Bool) (cands : List ℕ) :
    ∀ (n : ℕ) (items acc : List ℕ),
      ((gstep cv cands)^[n] (items, acc)).2 = acc ++ Cover.greedy cv cands n items
  | 0, items, acc => by simp [Cover.greedy]
  | n + 1, items, acc => by
    rw [Function.iterate_succ_apply]
    have fixed : gstep cv cands (items, acc) = (items, acc) →
        Cover.greedy cv cands (n + 1) items = [] →
        ((gstep cv cands)^[n] (gstep cv cands (items, acc))).2 =
          acc ++ Cover.greedy cv cands (n + 1) items := fun h1 h2 => by
      rw [h1, Function.iterate_fixed h1, h2, List.append_nil]
    by_cases hi : items = []
    · apply fixed
      · unfold gstep; cases Cover.best cv cands items <;> simp [hi]
      · rw [Cover.greedy, if_pos hi]
    · cases hb : Cover.best cv cands items with
      | none =>
        apply fixed
        · unfold gstep; simp [hb]
        · rw [Cover.greedy, if_neg hi, hb]
      | some c =>
        by_cases hg : Cover.gain cv items c = 0
        · apply fixed
          · unfold gstep; simp [hb, hg]
          · rw [Cover.greedy, if_neg hi, hb]; simp [hg]
        · have e : gstep cv cands (items, acc) =
              (items.filter fun x => !cv c x, acc ++ [c]) := by
            unfold gstep; simp [hb, hg, hi]
          rw [e, gstep_iter cv cands n, Cover.greedy, if_neg hi, hb]
          simp [hg]

/-- `gstep` with the option and the tests as words (the RAM form). -/
theorem gstep_eq (cv : ℕ → ℕ → Bool) (cands : List ℕ) (st : List ℕ × List ℕ) :
    gstep cv cands st =
      if (optEnc (Cover.best cv cands st.1)).1 * st.1.length *
          Cover.gain cv st.1 (optEnc (Cover.best cv cands st.1)).2 = 0 then st
      else (st.1.filter fun x => !cv (optEnc (Cover.best cv cands st.1)).2 x,
        st.2 ++ [(optEnc (Cover.best cv cands st.1)).2]) := by
  unfold gstep
  cases hb : Cover.best cv cands st.1 with
  | none => simp [optEnc]
  | some c =>
    simp only [optEnc, one_mul, Nat.mul_eq_zero, List.length_eq_zero_iff]

theorem optEnc_bstep (cv : ℕ → ℕ → Bool) (items : List ℕ) (acc : Option ℕ) (c : ℕ) :
    optEnc (bstep cv items acc c) =
      if (optEnc acc).1 = 0 then (1, c) else
        if (if Cover.gain cv items (optEnc acc).2 < Cover.gain cv items c then 1 else 0) = 0
        then optEnc acc else (1, c) := by
  cases acc with
  | none => rfl
  | some b =>
    simp only [bstep, optEnc]
    by_cases h : Cover.gain cv items b < Cover.gain cv items c <;> simp [h]

theorem best_take_succ (cv : ℕ → ℕ → Bool) (cands items : List ℕ) (j : ℕ)
    (hj : j < cands.length) :
    Cover.best cv (cands.take (j + 1)) items =
      bstep cv items (Cover.best cv (cands.take j) items) (cands.getD j 0) := by
  rw [best_eq, best_eq, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem foldl_bstep_mem (cv : ℕ → ℕ → Bool) (items : List ℕ) :
    ∀ (l : List ℕ) (acc : Option ℕ) (c : ℕ), l.foldl (bstep cv items) acc = some c →
      acc = some c ∨ c ∈ l
  | [], _, _, h => Or.inl h
  | x :: l, acc, c, h => by
    rw [List.foldl_cons] at h
    rcases foldl_bstep_mem cv items l _ c h with h1 | h1
    · cases acc with
      | none => cases h1; exact Or.inr (List.mem_cons_self ..)
      | some b =>
        simp only [bstep] at h1
        split_ifs at h1
        · cases h1; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem best_mem (cv : ℕ → ℕ → Bool) (cands items : List ℕ) (c : ℕ)
    (h : Cover.best cv cands items = some c) : c ∈ cands := by
  rw [best_eq] at h
  rcases foldl_bstep_mem cv items cands none c h with h | h
  · cases h
  · exact h

theorem best_enc_le (cv : ℕ → ℕ → Bool) (cands items : List ℕ) (V : ℕ)
    (hV : ∀ c ∈ cands, c ≤ V) :
    (optEnc (Cover.best cv cands items)).1 ≤ 1 ∧ (optEnc (Cover.best cv cands items)).2 ≤ V := by
  cases hb : Cover.best cv cands items with
  | none => simp [optEnc]
  | some c => exact ⟨le_rfl, hV c (best_mem cv cands items c hb)⟩

theorem gain_le (cv : ℕ → ℕ → Bool) (items : List ℕ) (c : ℕ) :
    Cover.gain cv items c ≤ items.length := List.length_filter_le _ _

/-- Invariants of the greedy state: items stay inside the initial items, chosen candidates
are candidates, one candidate per round at most. -/
theorem gstep_iter_inv (cv : ℕ → ℕ → Bool) (cands items : List ℕ) :
    ∀ n : ℕ, (∀ x ∈ ((gstep cv cands)^[n] (items, [])).1, x ∈ items) ∧
      ((gstep cv cands)^[n] (items, [])).1.length ≤ items.length ∧
      (∀ c ∈ ((gstep cv cands)^[n] (items, [])).2, c ∈ cands) ∧
      ((gstep cv cands)^[n] (items, [])).2.length ≤ n
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := gstep_iter_inv cv cands items n
    rw [Function.iterate_succ_apply']
    generalize ((gstep cv cands)^[n] (items, [])) = st at h1 h2 h3 h4
    unfold gstep
    cases hb : Cover.best cv cands st.1 with
    | none => dsimp only; exact ⟨h1, h2, h3, by omega⟩
    | some c =>
      simp only
      split_ifs
      · exact ⟨h1, h2, h3, by omega⟩
      · refine ⟨fun x hx => h1 x (List.mem_of_mem_filter hx),
          (List.length_filter_le _ _).trans h2, fun c' hc' => ?_, by simp; omega⟩
        rcases List.mem_append.1 hc' with hc' | hc'
        · exact h3 c' hc'
        · rw [List.mem_singleton] at hc'
          subst hc'
          exact best_mem cv cands st.1 _ hb

end Loop

/-! ## Mixed-radix enumerations -/

section Enum

/-- Codes of the tuples of options `O j, O (j+1), …, O (j+n-1)` with digit weights `w`,
position `j` most significant in the enumeration order (that of `Enum.allPi`). -/
def sufN (O : ℕ → List ℕ) (w : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | j, n + 1 => (O j).flatMap fun x => (sufN O w (j + 1) n).map fun y => x * w j + y

/-- The same list built by appending the last position (the RAM loop order). -/
theorem sufN_succ' (O : ℕ → List ℕ) (w : ℕ → ℕ) :
    ∀ (n j : ℕ), sufN O w j (n + 1) =
      (sufN O w j n).flatMap fun y => (O (j + n)).map fun x => y + x * w (j + n)
  | 0, j => by
    simp only [sufN, List.map_cons, List.map_nil, add_zero, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, zero_add]
    induction O j with
    | nil => rfl
    | cons x l ih => simp [List.flatMap_cons, ih]
  | n + 1, j => by
    rw [sufN, sufN_succ' O w n (j + 1), sufN, List.flatMap_assoc]
    refine List.flatMap_congr fun x _ => ?_
    rw [List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun y _ => ?_
    rw [List.map_map]
    have e : j + 1 + n = j + (n + 1) := by omega
    simp only [e, Function.comp_def, Nat.add_assoc]

/-- **The codes of `Enum.allPi`** under the encoding `f ↦ Σ_i c_i(f i)·w(j+i)`. -/
theorem map_allPi_sufN : ∀ {n : ℕ} {α : Fin n → Type} (l : ∀ i, List (α i))
    (c : ∀ i, α i → ℕ) (O : ℕ → List ℕ) (w : ℕ → ℕ) (j : ℕ),
    (∀ i : Fin n, (l i).map (c i) = O (j + i)) →
    (Enum.allPi l).map (fun f => ∑ i, c i (f i) * w (j + i)) = sufN O w j n
  | 0, _, _, _, _, _, _, _ => by simp [Enum.allPi, sufN]
  | n + 1, α, l, c, O, w, j, h => by
    simp only [Enum.allPi, List.map_flatMap, List.map_map, sufN]
    have ih := map_allPi_sufN (fun i => l i.succ) (fun i => c i.succ) O w (j + 1)
      (fun i => by rw [h i.succ]; simp [Fin.val_succ]; ring_nf)
    have h0 : O j = (l 0).map (c 0) := by simpa using (h 0).symm
    rw [h0, List.flatMap_map]
    refine List.flatMap_congr fun x _ => ?_
    rw [← ih, List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf

theorem length_sufN (O : ℕ → List ℕ) (w : ℕ → ℕ) :
    ∀ (n j : ℕ), (sufN O w j n).length = ∏ q ∈ range n, (O (j + q)).length
  | 0, j => by simp [sufN]
  | n + 1, j => by
    rw [sufN_succ', List.length_flatMap, prod_range_succ, ← length_sufN O w n j]
    simp

/-- Value and length bounds when the options of position `q` are `r q`-bit digits and the
weights are the prefix sums `2^(Σ_{q'<q} r q')`. -/
theorem sufN_bound (O : ℕ → List ℕ) (w r : ℕ → ℕ) (n : ℕ)
    (hO : ∀ q, q < n → ∀ x ∈ O q, x < 2 ^ r q) (hl : ∀ q, q < n → (O q).length ≤ 2 ^ r q)
    (hw : ∀ q, q < n → w q = 2 ^ ∑ q' ∈ range q, r q') :
    ∀ s, s ≤ n → (∀ x ∈ sufN O w 0 s, x < 2 ^ ∑ q ∈ range s, r q) ∧
      (sufN O w 0 s).length ≤ 2 ^ ∑ q ∈ range s, r q
  | 0, _ => by simp [sufN]
  | s + 1, hs => by
    obtain ⟨h1, h2⟩ := sufN_bound O w r n hO hl hw s (by omega)
    rw [sufN_succ', zero_add, sum_range_succ, pow_add]
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map] at hz
      obtain ⟨y, hy, x, hx, rfl⟩ := hz
      have hy' := h1 y hy
      have hx' := hO s (by omega) x hx
      rw [hw s (by omega)]
      have : (x + 1) * 2 ^ ∑ q ∈ range s, r q ≤ 2 ^ r s * 2 ^ ∑ q ∈ range s, r q :=
        Nat.mul_le_mul_right _ hx'
      nlinarith
    · rw [List.length_flatMap]
      simp only [List.length_map]
      rw [List.map_const', List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul h2 (hl s (by omega))

/-- The tape of a `flatMap` over a fixed inner list, entry `e ↦ (e / M, e % M)`. -/
theorem ofList_flatMap_map (l1 l2 : List ℕ) (g : ℕ → ℕ → ℕ) :
    ofList 0 (l1.flatMap fun y => l2.map (g y)) =
      Tape.tab (l1.length * l2.length) fun e =>
        g (l1.getD (e / l2.length) 0) (l2.getD (e % l2.length) 0) := by
  have h1 : ∀ y, l2.map (g y) =
      ((List.range l2.length).filter fun _ => true).map fun i => g y (l2.getD i 0) := by
    intro y
    rw [List.filter_true]
    conv_lhs => rw [← PlanCanList.map_getD_range l2 0]
    rw [List.map_map]; rfl
  simp only [h1]
  rw [PlanCanList.flatMap_filter_map_range l1 0 l2.length (fun _ _ => true)
    (fun y i => g y (l2.getD i 0)), List.filter_true, PlanCanList.ofList_map_range]

theorem product_map (l1 l2 : List ℕ) (g : ℕ → ℕ → ℕ) {β : Type} (ea : β → ℕ)
    (A B : List β) (hA : A.map ea = l1) (hB : B.map ea = l2) (enc : β × β → ℕ)
    (he : ∀ x y, enc (x, y) = g (ea x) (ea y)) :
    (A ×ˢ B).map enc = l1.flatMap fun y => l2.map (g y) := by
  subst hA hB
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.product_cons, List.map_append, ih, List.map_cons, List.flatMap_cons, List.map_map,
      List.map_map]
    congr 1
    exact List.map_congr_left fun y _ => he a y

end Enum

end Multiscale.PlanStageCodes


