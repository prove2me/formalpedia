-- Prove2me | Definitions.hex_e1.hex_80.Def_CB_24
-- name    : CB_24
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:34:09.517487+00:00
-- url     : https://prove2.me/theorems/e18016cf-032a-51c6-9866-ff3dacfe4da4
-- title:
--   Coordinating Boundaries library, part 24
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.BM.Defs`, `Solutions.BM.Correct`, `Solutions.BM.Poly` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_18.hex_75.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List_Size
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
import Definitions.hex_53.hex_1d.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeLoops
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic

section
namespace CoordBoundaries.Throughput.BM
def matchedL (M : List (ℕ × ℕ)) (l : ℕ) : Bool := M.any (fun f => f.1 == l)
def labeledR (lab : List (ℕ × ℕ)) (v : ℕ) : Bool := lab.any (fun p => p.1 == v)
def inZL (M lab : List (ℕ × ℕ)) (l : ℕ) : Bool :=
  !(matchedL M l) || M.any (fun f => f.1 == l && labeledR lab f.2)
def expTest (M lab : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := inZL M lab e.1 && !(labeledR lab e.2)
def expand1 (E M lab : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if (E.find? (expTest M lab)).isSome then
    lab ++ [(((E.find? (expTest M lab)).getD (0, 0)).2, ((E.find? (expTest M lab)).getD (0, 0)).1)]
  else lab
def labels (E M : List (ℕ × ℕ)) : List (ℕ × ℕ) := (expand1 E M)^[E.length] []
def predOf (lab : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  ((lab.find? (fun p => p.1 == w)).getD (0, 0)).2
def augStep (lab : List (ℕ × ℕ)) (st : ℕ × List (ℕ × ℕ) × Bool) : ℕ × List (ℕ × ℕ) × Bool :=
  if st.2.2 then st else
  if (st.2.1.find? (fun f => f.1 == predOf lab st.1)).isSome then
    (((st.2.1.find? (fun f => f.1 == predOf lab st.1)).getD (0, 0)).2,
      st.2.1.filter (fun g => !(g.1 == predOf lab st.1)) ++ [(predOf lab st.1, st.1)], false)
  else (st.1, st.2.1 ++ [(predOf lab st.1, st.1)], true)
def freeTest (M : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool := !(M.any (fun f => f.2 == p.1))
def augRun (M lab : List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) × Bool :=
  (augStep lab)^[lab.length + 1] (((lab.find? (freeTest M)).getD (0, 0)).1, M, false)
def phase (E M : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if (labels E M |>.find? (freeTest M)).isSome && (augRun M (labels E M)).2.2 then
    (augRun M (labels E M)).2.1
  else M
def maxMatch (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := (phase E)^[E.length] []
end CoordBoundaries.Throughput.BM
end
section
namespace CoordBoundaries.Throughput.BM
def IsMat (E M : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ M, e ∈ E) ∧ (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup
theorem left_unique {M : List (ℕ × ℕ)} (h : (M.map Prod.fst).Nodup) {a b : ℕ × ℕ}
    (ha : a ∈ M) (hb : b ∈ M) (e : a.1 = b.1) : a = b :=
  List.inj_on_of_nodup_map h ha hb e
theorem right_unique {M : List (ℕ × ℕ)} (h : (M.map Prod.snd).Nodup) {a b : ℕ × ℕ}
    (ha : a ∈ M) (hb : b ∈ M) (e : a.2 = b.2) : a = b :=
  List.inj_on_of_nodup_map h ha hb e
theorem matchedL_iff (M : List (ℕ × ℕ)) (l : ℕ) : matchedL M l = true ↔ ∃ v, (l, v) ∈ M := by
  simp only [matchedL, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f.2, hf⟩
  · rintro ⟨v, hv⟩; exact ⟨_, hv, rfl⟩
theorem labeledR_iff (lab : List (ℕ × ℕ)) (v : ℕ) : labeledR lab v = true ↔ v ∈ lab.map Prod.fst := by
  simp only [labeledR, List.any_eq_true, beq_iff_eq, List.mem_map]
theorem inZL_iff (M lab : List (ℕ × ℕ)) (l : ℕ) :
    inZL M lab l = true ↔ (∀ v, (l, v) ∉ M) ∨ ∃ v, (l, v) ∈ M ∧ v ∈ lab.map Prod.fst := by
  simp only [inZL, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, labeledR_iff]
  constructor
  · rintro (h | ⟨f, hf, rfl, h2⟩)
    · left; intro v hv
      have : matchedL M l = true := (matchedL_iff M l).2 ⟨v, hv⟩
      simp [this] at h
    · right; exact ⟨f.2, hf, h2⟩
  · rintro (h | ⟨v, hv, h2⟩)
    · left
      cases hm : matchedL M l
      · rfl
      · obtain ⟨v, hv⟩ := (matchedL_iff M l).1 hm; exact absurd hv (h v)
    · right; exact ⟨(l, v), hv, rfl, h2⟩
structure LabInv (E M lab : List (ℕ × ℕ)) : Prop where
  nd : (lab.map Prod.fst).Nodup
  edge : ∀ p ∈ lab, (p.2, p.1) ∈ E
  reach : ∀ i (hi : i < lab.length), (∀ v, ((lab[i]).2, v) ∉ M) ∨
    ∃ j, ∃ hj : j < i, ((lab[i]).2, (lab[j]'(by omega)).1) ∈ M
theorem labInv_nil (E M : List (ℕ × ℕ)) : LabInv E M [] :=
  ⟨List.nodup_nil, by simp, by simp⟩
theorem expand1_cases (E M lab : List (ℕ × ℕ)) :
    (expand1 E M lab = lab ∧ ∀ e ∈ E, expTest M lab e = false) ∨
    ∃ e ∈ E, expTest M lab e = true ∧ expand1 E M lab = lab ++ [(e.2, e.1)] := by
  unfold expand1
  cases h : E.find? (expTest M lab) with
  | none =>
    left; refine ⟨by simp, fun e he => ?_⟩
    have := List.find?_eq_none.1 h e he
    simpa using this
  | some e =>
    right
    exact ⟨e, List.mem_of_find?_eq_some h, List.find?_some h, by simp⟩
theorem labInv_expand1 {E M lab : List (ℕ × ℕ)} (h : LabInv E M lab) :
    LabInv E M (expand1 E M lab) := by
  rcases expand1_cases E M lab with ⟨he, -⟩ | ⟨e, heE, ht, he⟩
  · rw [he]; exact h
  rw [he]
  simp only [expTest, Bool.and_eq_true, Bool.not_eq_true', inZL_iff] at ht
  obtain ⟨hz, hlab⟩ := ht
  have hlab' : e.2 ∉ lab.map Prod.fst := by
    intro hm; rw [← labeledR_iff] at hm; simp [hm] at hlab
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.nd, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    rintro a ha b rfl rfl; exact hlab' ha
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h.edge p hp
    · simp only [List.mem_singleton] at hp; subst hp; simpa using heE
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [List.getElem_append_left hi]
      rcases h.reach i hi with h1 | ⟨j, hj, h2⟩
      · exact Or.inl h1
      · right; refine ⟨j, hj, ?_⟩
        rw [List.getElem_append_left (by omega)]; exact h2
    · subst hi
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rcases hz with h1 | ⟨v, hv, hvl⟩
      · exact Or.inl h1
      · right
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hvl
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
        refine ⟨j, hj, ?_⟩
        rw [List.getElem_append_left hj]; exact hv
theorem LabInv.length_le {E M lab : List (ℕ × ℕ)} (h : LabInv E M lab) : lab.length ≤ E.length := by
  have hsub : lab.map Prod.fst ⊆ E.map Prod.snd := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    exact List.mem_map.2 ⟨_, h.edge p hp, rfl⟩
  have := List.Nodup.length_le_of_subset h.nd hsub
  simpa using this
theorem labInv_iter (E M : List (ℕ × ℕ)) (t : ℕ) : LabInv E M ((expand1 E M)^[t] []) := by
  induction t with
  | zero => exact labInv_nil E M
  | succ t ih => rw [Function.iterate_succ_apply']; exact labInv_expand1 ih
theorem iter_fix_or_len (E M : List (ℕ × ℕ)) (t : ℕ) :
    expand1 E M ((expand1 E M)^[t] []) = (expand1 E M)^[t] [] ∨
      ((expand1 E M)^[t] []).length = t := by
  induction t with
  | zero => right; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ih | ih
    · left; rw [ih, ih]
    · rcases expand1_cases E M ((expand1 E M)^[t] []) with ⟨he, -⟩ | ⟨e, -, -, he⟩
      · left; rw [he, he]
      · right; rw [he, List.length_append, ih]; rfl
theorem labels_fix (E M : List (ℕ × ℕ)) : expand1 E M (labels E M) = labels E M := by
  unfold labels
  rcases iter_fix_or_len E M E.length with h | h
  · exact h
  · rcases expand1_cases E M ((expand1 E M)^[E.length] []) with ⟨he, -⟩ | ⟨e, -, -, he⟩
    · exact he
    · exfalso
      have h1 := (labInv_expand1 (labInv_iter E M E.length)).length_le
      rw [he, List.length_append, h] at h1
      simp at h1
theorem labels_inv (E M : List (ℕ × ℕ)) : LabInv E M (labels E M) := labInv_iter E M _
theorem labels_closed (E M : List (ℕ × ℕ)) (e : ℕ × ℕ) (he : e ∈ E)
    (hz : (∀ v, (e.1, v) ∉ M) ∨ ∃ v, (e.1, v) ∈ M ∧ v ∈ (labels E M).map Prod.fst) :
    e.2 ∈ (labels E M).map Prod.fst := by
  rcases expand1_cases E M (labels E M) with ⟨-, hall⟩ | ⟨e', -, -, he'⟩
  · have := hall e he
    simp only [expTest, Bool.and_eq_false_iff, Bool.not_eq_false'] at this
    rcases this with h | h
    · rw [← Bool.not_eq_true, inZL_iff] at h; exact absurd hz h
    · exact (labeledR_iff _ _).1 h
  · have := labels_fix E M
    rw [he'] at this
    have := congrArg List.length this
    simp at this
theorem konig {E M : List (ℕ × ℕ)} (hM : IsMat E M)
    (hfree : ∀ p ∈ labels E M, ∃ f ∈ M, f.2 = p.1) (M' : List (ℕ × ℕ)) (hM' : IsMat E M') :
    M'.length ≤ M.length := by
  classical
  set lab := labels E M
  let Z : ℕ → Prop := fun l => (∀ v, (l, v) ∉ M) ∨ ∃ v, (l, v) ∈ M ∧ v ∈ lab.map Prod.fst
  have himg : ∀ e ∈ M', ∃ f ∈ M, (Z e.1 ∧ f.2 = e.2) ∨ (¬ Z e.1 ∧ f.1 = e.1) := by
    intro e he
    by_cases hz : Z e.1
    · have hl := labels_closed E M e (hM'.1 e he) hz
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hl
      obtain ⟨f, hf, hfp⟩ := hfree p hp
      exact ⟨f, hf, Or.inl ⟨hz, hfp.trans hpe⟩⟩
    · have : ∃ v, (e.1, v) ∈ M := by
        by_contra hc; push Not at hc; exact hz (Or.inl hc)
      obtain ⟨v, hv⟩ := this
      exact ⟨_, hv, Or.inr ⟨hz, rfl⟩⟩
  choose! φ hφM hφ using himg
  have hinj : ∀ a ∈ M', ∀ b ∈ M', φ a = φ b → a = b := by
    intro a ha b hb hab
    have key : ∀ a ∈ M', ∀ b ∈ M', φ a = φ b → Z a.1 → φ a = φ a ∧ ¬ (¬ Z b.1 ∧ (φ b).1 = b.1) := by
      intro a ha b hb hab hza
      refine ⟨rfl, ?_⟩
      rintro ⟨hzb, hb1⟩
      apply hzb
      rcases hφ a ha with ⟨-, h2⟩ | ⟨h, -⟩
      · right
        refine ⟨(φ b).2, ?_, ?_⟩
        · have := hφM b hb; rw [← hb1]; exact this
        · rw [← hab, h2]
          have hl := labels_closed E M a (hM'.1 a ha) hza
          exact hl
      · exact absurd hza h
    rcases hφ a ha with ⟨hza, h2a⟩ | ⟨hza, h1a⟩ <;> rcases hφ b hb with ⟨hzb, h2b⟩ | ⟨hzb, h1b⟩
    · exact right_unique hM'.2.2 ha hb (by rw [← h2a, ← h2b, hab])
    · exact absurd ⟨hzb, h1b⟩ (key a ha b hb hab hza).2
    · exact absurd ⟨hza, h1a⟩ (key b hb a ha hab.symm hzb).2
    · exact left_unique hM'.2.1 ha hb (by rw [← h1a, ← h1b, hab])
  have hnd' : M'.Nodup := List.Nodup.of_map _ hM'.2.1
  have hnd : M.Nodup := List.Nodup.of_map _ hM.2.1
  have h1 : (M'.map φ).Nodup := List.Nodup.map_on hinj hnd'
  have h2 : M'.map φ ⊆ M := by
    intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hφM a ha
  have := List.Nodup.length_le_of_subset h1 h2
  simpa using this
theorem predOf_eq {lab : List (ℕ × ℕ)} (hnd : (lab.map Prod.fst).Nodup) {p : ℕ × ℕ} (hp : p ∈ lab) :
    predOf lab p.1 = p.2 := by
  unfold predOf
  cases h : lab.find? (fun q => q.1 == p.1) with
  | none =>
    have := List.find?_eq_none.1 h p hp; simp at this
  | some q =>
    have hq := List.mem_of_find?_eq_some h
    have hq1 := List.find?_some h
    simp only [beq_iff_eq] at hq1
    have := left_unique hnd hq hp hq1
    simp [this]
theorem augStep_done (lab : List (ℕ × ℕ)) (w : ℕ) (Mc : List (ℕ × ℕ)) (n : ℕ) :
    (augStep lab)^[n] (w, Mc, true) = (w, Mc, true) :=
  Function.iterate_fixed (by simp [augStep]) n
structure AugInv (E M lab Mc : List (ℕ × ℕ)) (i : ℕ) (hi : i < lab.length) : Prop where
  mat : IsMat E Mc
  len : Mc.length = M.length
  free : ∀ f ∈ Mc, f.2 ≠ (lab[i]).1
  agree : ∀ k (hk : k ≤ i) v, ((lab[k]'(by omega)).2, v) ∈ Mc ↔ ((lab[k]'(by omega)).2, v) ∈ M
theorem filter_one {Mc : List (ℕ × ℕ)} (hnd : (Mc.map Prod.fst).Nodup) {f : ℕ × ℕ} (hf : f ∈ Mc) :
    (Mc.filter (fun g => !(g.1 == f.1))).length + 1 = Mc.length := by
  have h1 := List.length_eq_length_filter_add (l := Mc) (fun g => (g.1 == f.1))
  have h2 : (Mc.filter (fun g => g.1 == f.1)).length = 1 := by
    have hs : Mc.filter (fun g => g.1 == f.1) ⊆ [f] := by
      intro x hx
      rw [List.mem_filter, beq_iff_eq] at hx
      simp [left_unique hnd hx.1 hf hx.2]
    have hn : (Mc.filter (fun g => g.1 == f.1)).Nodup := (List.Nodup.of_map _ hnd).filter _
    have hle := List.Nodup.length_le_of_subset hn hs
    have hpos : 0 < (Mc.filter (fun g => g.1 == f.1)).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hf, by simp⟩)
    simp at hle; omega
  omega
theorem aug_run {E M lab : List (ℕ × ℕ)} (hL : LabInv E M lab) (hM : IsMat E M) :
    ∀ fuel i (hi : i < lab.length) Mc, AugInv E M lab Mc i hi → i < fuel →
      ((augStep lab)^[fuel] ((lab[i]).1, Mc, false)).2.2 = true ∧
      IsMat E ((augStep lab)^[fuel] ((lab[i]).1, Mc, false)).2.1 ∧
      ((augStep lab)^[fuel] ((lab[i]).1, Mc, false)).2.1.length = M.length + 1 := by
  intro fuel
  induction fuel with
  | zero => intro i hi Mc _ h; omega
  | succ n ih =>
    intro i hi Mc hA hif
    rw [Function.iterate_succ_apply]
    have hpred : predOf lab (lab[i]).1 = (lab[i]).2 := predOf_eq hL.nd (List.getElem_mem hi)
    have hE : ((lab[i]).2, (lab[i]).1) ∈ E := hL.edge _ (List.getElem_mem hi)
    cases hfind : Mc.find? (fun f => f.1 == (lab[i]).2) with
    | none =>
      have hstep : augStep lab ((lab[i]).1, Mc, false) =
          ((lab[i]).1, Mc ++ [((lab[i]).2, (lab[i]).1)], true) := by
        simp [augStep, hpred, hfind]
      rw [hstep, augStep_done]
      have hnl : ∀ f ∈ Mc, f.1 ≠ (lab[i]).2 := by
        intro f hf h
        have := List.find?_eq_none.1 hfind f hf
        simp [h] at this
      refine ⟨rfl, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact hA.mat.1 e he
        · simp only [List.mem_singleton] at he; rw [he]; exact hE
      · rw [List.map_append, List.nodup_append]
        refine ⟨hA.mat.2.1, by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rintro a ha b rfl rfl
        obtain ⟨f, hf, hfe⟩ := List.mem_map.1 ha
        exact hnl f hf hfe
      · rw [List.map_append, List.nodup_append]
        refine ⟨hA.mat.2.2, by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rintro a ha b rfl rfl
        obtain ⟨f, hf, hfe⟩ := List.mem_map.1 ha
        exact hA.free f hf hfe
      · simp [hA.len]
    | some f =>
      have hfM : f ∈ Mc := List.mem_of_find?_eq_some hfind
      have hf1 : f.1 = (lab[i]).2 := by simpa using List.find?_some hfind
      have hfM' : f ∈ M := by
        have := (hA.agree i le_rfl f.2).1 (by rw [← hf1]; exact hfM)
        rwa [← hf1] at this
      obtain ⟨j, hj, hjM⟩ : ∃ j, ∃ hj : j < i, ((lab[i]).2, (lab[j]'(by omega)).1) ∈ M := by
        rcases hL.reach i hi with h | h
        · exact absurd (by rw [← hf1]; exact hfM') (h f.2)
        · exact h
      have hf2 : f.2 = (lab[j]'(by omega)).1 := by
        have := left_unique hM.2.1 hfM' hjM (by simp [hf1])
        rw [this]
      have hstep : augStep lab ((lab[i]).1, Mc, false) =
          ((lab[j]'(by omega)).1, Mc.filter (fun g => !(g.1 == (lab[i]).2)) ++
            [((lab[i]).2, (lab[i]).1)], false) := by
        simp [augStep, hpred, hfind, hf2]
      rw [hstep]
      have hji : j < lab.length := by omega
      refine ih j hji _ ?_ (by omega)
      have hnd2 : ((lab.map Prod.fst)).Nodup := hL.nd
      have hneq : (lab[i]).1 ≠ (lab[j]'hji).1 := by
        intro h
        have := (List.Nodup.getElem_inj_iff (l := lab.map Prod.fst) hL.nd
          (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hji)).1 (by simpa using h)
        omega
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact hA.mat.1 e (List.mem_filter.1 he).1
        · simp only [List.mem_singleton] at he; rw [he]; exact hE
      · rw [List.map_append, List.nodup_append]
        refine ⟨(hA.mat.2.1.sublist (List.Sublist.map _ List.filter_sublist)), by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rintro a ha b rfl rfl
        obtain ⟨g, hg, hge⟩ := List.mem_map.1 ha
        have := (List.mem_filter.1 hg).2
        simp [hge] at this
      · rw [List.map_append, List.nodup_append]
        refine ⟨(hA.mat.2.2.sublist (List.Sublist.map _ List.filter_sublist)), by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rintro a ha b rfl rfl
        obtain ⟨g, hg, hge⟩ := List.mem_map.1 ha
        exact hA.free g (List.mem_filter.1 hg).1 hge
      · have := filter_one hA.mat.2.1 hfM
        rw [hf1] at this
        have := hA.len
        simp only [List.length_append, List.length_singleton]
        omega
      · intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · intro h
          have hg' := List.mem_filter.1 hg
          have : g = f := right_unique hA.mat.2.2 hg'.1 hfM (by rw [h, hf2])
          rw [this, hf1] at hg'
          simp at hg'
        · simp only [List.mem_singleton] at hg; rw [hg]; exact hneq
      · intro k hk v
        have hkl : (lab[k]'(by omega)).2 ≠ (lab[i]).2 := by
          intro h
          rcases hL.reach k (by omega) with h1 | ⟨j', hj', h2⟩
          · rw [h] at h1; exact h1 _ hjM
          · rw [h] at h2
            have := left_unique hM.2.1 h2 hjM rfl
            simp only [Prod.mk.injEq, true_and] at this
            have := (List.Nodup.getElem_inj_iff (l := lab.map Prod.fst) hL.nd
              (i := j') (j := j) (hi := by simp; omega) (hj := by simpa using hji)).1 (by simpa using this)
            omega
        rw [← hA.agree k (by omega) v]
        simp only [List.mem_append, List.mem_filter, List.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact h
          · exact absurd h hkl
        · intro h; left; exact ⟨h, by simpa using hkl⟩
def IsMax (E M : List (ℕ × ℕ)) : Prop := ∀ M', IsMat E M' → M'.length ≤ M.length
theorem phase_spec {E M : List (ℕ × ℕ)} (hM : IsMat E M) :
    IsMat E (phase E M) ∧ ((phase E M).length = M.length + 1 ∨ (phase E M = M ∧ IsMax E M)) := by
  have hL := labels_inv E M
  cases hfind : (labels E M).find? (freeTest M) with
  | none =>
    have hph : phase E M = M := by simp [phase, hfind]
    rw [hph]
    refine ⟨hM, Or.inr ⟨rfl, fun M' hM' => konig hM ?_ M' hM'⟩⟩
    intro p hp
    have := List.find?_eq_none.1 hfind p hp
    simpa [freeTest] using this
  | some p =>
    have hp := List.mem_of_find?_eq_some hfind
    have hpf := List.find?_some hfind
    simp only [freeTest, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hpf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hA : AugInv E M (labels E M) M i hi :=
      ⟨hM, rfl, fun f hf h => hpf f hf h, fun _ _ _ => Iff.rfl⟩
    have h := aug_run hL hM ((labels E M).length + 1) i hi M hA (by omega)
    have hrun : augRun M (labels E M) =
        (augStep (labels E M))^[(labels E M).length + 1] (((labels E M)[i]).1, M, false) := by
      simp [augRun, hfind]
    have hc : (((labels E M).find? (freeTest M)).isSome && (augRun M (labels E M)).2.2) = true := by
      rw [hfind, hrun]; simpa using h.1
    have hph : phase E M = (augRun M (labels E M)).2.1 := by
      unfold phase; rw [if_pos hc]
    rw [hph, hrun]
    exact ⟨h.2.1, Or.inl h.2.2⟩
theorem maxMatch_spec (E : List (ℕ × ℕ)) : IsMat E (maxMatch E) ∧ IsMax E (maxMatch E) := by
  have key : ∀ t, IsMat E ((phase E)^[t] []) ∧
      (IsMax E ((phase E)^[t] []) ∨ t ≤ ((phase E)^[t] []).length) := by
    intro t
    induction t with
    | zero => exact ⟨⟨by simp, by simp, by simp⟩, Or.inr (by simp)⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hM, hor⟩ := ih
      obtain ⟨hM', h'⟩ := phase_spec hM
      refine ⟨hM', ?_⟩
      rcases h' with h' | ⟨h', hmax⟩
      · rcases hor with hor | hor
        · left; intro M' hM''; have := hor M' hM''; omega
        · right; omega
      · left; rw [h']; exact hmax
  obtain ⟨hM, hor⟩ := key E.length
  refine ⟨hM, ?_⟩
  rcases hor with h | h
  · exact h
  · intro M' hM'
    have h1 := List.Nodup.length_le_of_subset (List.Nodup.of_map _ hM'.2.1) hM'.1
    unfold maxMatch; omega
end CoordBoundaries.Throughput.BM
end
section
open Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.BM
abbrev encE : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
abbrev encLP : List (ℕ × ℕ) ↪ List Bool := encList encE
section Basic
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem matchedL_poly {M : γ → List (ℕ × ℕ)} {l : γ → ℕ}
    (hM : ComputableInPolyTime M encIn encLP) (hl : ComputableInPolyTime l encIn encNat) :
    ComputableInPolyTime (fun x => matchedL (M x) (l x)) encIn encBool := by
  unfold matchedL; exact ComputableInPolyTime.anyWithInput (test := fun x f => f.1 == l x) hM (by fun_prop)
@[fun_prop] theorem labeledR_poly {M : γ → List (ℕ × ℕ)} {l : γ → ℕ}
    (hM : ComputableInPolyTime M encIn encLP) (hl : ComputableInPolyTime l encIn encNat) :
    ComputableInPolyTime (fun x => labeledR (M x) (l x)) encIn encBool := by
  unfold labeledR; exact ComputableInPolyTime.anyWithInput (test := fun x f => f.1 == l x) hM (by fun_prop)
@[fun_prop] theorem inZL_poly {M lab : γ → List (ℕ × ℕ)} {l : γ → ℕ}
    (hM : ComputableInPolyTime M encIn encLP) (hlab : ComputableInPolyTime lab encIn encLP)
    (hl : ComputableInPolyTime l encIn encNat) :
    ComputableInPolyTime (fun x => inZL (M x) (lab x) (l x)) encIn encBool := by
  unfold inZL
  have : ComputableInPolyTime (fun x => (M x).any (fun f => f.1 == l x && labeledR (lab x) f.2))
      encIn encBool :=
    ComputableInPolyTime.anyWithInput (test := fun x f => f.1 == l x && labeledR (lab x) f.2) hM
      (by fun_prop)
  fun_prop
@[fun_prop] theorem expTest_poly {M lab : γ → List (ℕ × ℕ)} {e : γ → ℕ × ℕ}
    (hM : ComputableInPolyTime M encIn encLP) (hlab : ComputableInPolyTime lab encIn encLP)
    (he : ComputableInPolyTime e encIn encE) :
    ComputableInPolyTime (fun x => expTest (M x) (lab x) (e x)) encIn encBool := by
  unfold expTest; fun_prop
def expFind (E M lab : List (ℕ × ℕ)) : Option (ℕ × ℕ) := E.find? (expTest M lab)
@[fun_prop] theorem expFind_poly {E M lab : γ → List (ℕ × ℕ)}
    (hE : ComputableInPolyTime E encIn encLP) (hM : ComputableInPolyTime M encIn encLP)
    (hlab : ComputableInPolyTime lab encIn encLP) :
    ComputableInPolyTime (fun x => expFind (E x) (M x) (lab x)) encIn (encOption encE) :=
  ComputableInPolyTime.findWithInput (test := fun x e => expTest (M x) (lab x) e) hE (by fun_prop)
@[fun_prop] theorem expand1_poly {E M lab : γ → List (ℕ × ℕ)}
    (hE : ComputableInPolyTime E encIn encLP) (hM : ComputableInPolyTime M encIn encLP)
    (hlab : ComputableInPolyTime lab encIn encLP) :
    ComputableInPolyTime (fun x => expand1 (E x) (M x) (lab x)) encIn encLP := by
  have e : (fun x => expand1 (E x) (M x) (lab x)) = fun x =>
      if (expFind (E x) (M x) (lab x)).isSome then
        lab x ++ [(((expFind (E x) (M x) (lab x)).getD (0, 0)).2,
          ((expFind (E x) (M x) (lab x)).getD (0, 0)).1)]
      else lab x := rfl
  rw [e]; fun_prop
end Basic
section Sizes
theorem size_mem {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (enc a).length ≤ (encList enc l).length := by
  have h1 := sum_length_le_length_encList enc l
  have h2 : (enc a).length ≤ (l.map fun a => (enc a).length).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨a, h, rfl⟩)
  omega
theorem length_le_size {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
theorem size_fst (p : ℕ × ℕ) : (encNat p.1).length ≤ (encE p).length := by
  rw [length_encPair]; omega
theorem size_snd (p : ℕ × ℕ) : (encNat p.2).length ≤ (encE p).length := by
  rw [length_encPair]; omega
theorem size_pair (a b : ℕ) : (encE (a, b)).length = 2 * (encNat a).length + 1 + (encNat b).length := by
  rw [length_encPair]
end Sizes
theorem labels_poly : ComputableInPolyTime (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => labels x.1 x.2)
    (encPair encLP encLP) encLP := by
  refine ComputableInPolyTime.iterateWith (par := fun x => x) (count := fun x => x.1.length)
    (init := fun _ => ([] : List (ℕ × ℕ))) (step := fun p lab => expand1 p.1 p.2 lab)
    (bound := fun x => 8 * ((encPair encLP encLP x).length + 1) ^ 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (PolyBounded.of_forall_le 8 2 (fun _ => le_rfl)) ?_
  intro x i _
  have hL := labInv_iter x.1 x.2 i
  set lab := (expand1 x.1 x.2)^[i] []
  set S := (encPair encLP encLP x).length
  have hB : (encList encE x.1).length ≤ S := length_le_encPair_left encLP encLP x
  have hel : ∀ p ∈ lab, (encE p).length ≤ 3 * S := by
    intro p hp
    have h1 := size_mem encE (hL.edge p hp)
    have h2 := size_fst (p.2, p.1)
    have h3 := size_snd (p.2, p.1)
    have h4 := size_pair p.2 p.1
    rw [size_pair]
    simp only at h2 h3
    omega
  have hlen : lab.length ≤ S := by
    have := hL.length_le; have := length_le_size encE x.1; omega
  have := length_encList_le encE lab hel
  calc (encLP lab).length ≤ lab.length * (2 * (3 * S) + 1) := this
    _ ≤ S * (2 * (3 * S) + 1) := Nat.mul_le_mul_right _ hlen
    _ ≤ 8 * (S + 1) ^ 2 := by nlinarith
abbrev encSt : (ℕ × List (ℕ × ℕ) × Bool) ↪ List Bool := encPair encNat (encPair encLP encBool)
def predFind (lab : List (ℕ × ℕ)) (w : ℕ) : Option (ℕ × ℕ) := lab.find? (fun p => p.1 == w)
def findL (Mc : List (ℕ × ℕ)) (l : ℕ) : Option (ℕ × ℕ) := Mc.find? (fun f => f.1 == l)
def filterL (Mc : List (ℕ × ℕ)) (l : ℕ) : List (ℕ × ℕ) := Mc.filter (fun g => !(g.1 == l))
def freeFind (M lab : List (ℕ × ℕ)) : Option (ℕ × ℕ) := lab.find? (freeTest M)
section Basic2
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem predFind_poly {lab : γ → List (ℕ × ℕ)} {w : γ → ℕ}
    (hlab : ComputableInPolyTime lab encIn encLP) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => predFind (lab x) (w x)) encIn (encOption encE) := by
  unfold predFind; exact ComputableInPolyTime.findWithInput (test := fun x p => p.1 == w x) hlab (by fun_prop)
@[fun_prop] theorem findL_poly {lab : γ → List (ℕ × ℕ)} {w : γ → ℕ}
    (hlab : ComputableInPolyTime lab encIn encLP) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => findL (lab x) (w x)) encIn (encOption encE) := by
  unfold findL; exact ComputableInPolyTime.findWithInput (test := fun x p => p.1 == w x) hlab (by fun_prop)
@[fun_prop] theorem filterL_poly {lab : γ → List (ℕ × ℕ)} {w : γ → ℕ}
    (hlab : ComputableInPolyTime lab encIn encLP) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => filterL (lab x) (w x)) encIn encLP := by
  unfold filterL; exact ComputableInPolyTime.filterWithInput (test := fun x g => !(g.1 == w x)) hlab (by fun_prop)
@[fun_prop] theorem freeFind_poly {M lab : γ → List (ℕ × ℕ)}
    (hM : ComputableInPolyTime M encIn encLP) (hlab : ComputableInPolyTime lab encIn encLP) :
    ComputableInPolyTime (fun x => freeFind (M x) (lab x)) encIn (encOption encE) := by
  have ht : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => freeTest (M p.1) p.2)
      (encPair encIn encE) encBool := by
    have h1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (M p.1).any (fun f => f.2 == p.2.1))
        (encPair encIn encE) encBool :=
      ComputableInPolyTime.anyWithInput (test := fun (p : γ × (ℕ × ℕ)) (f : ℕ × ℕ) => f.2 == p.2.1)
        (list := fun p => M p.1) (by fun_prop) (by fun_prop)
    unfold freeTest; fun_prop
  unfold freeFind
  exact ComputableInPolyTime.findWithInput (test := fun x p => freeTest (M x) p) hlab ht
@[fun_prop] theorem predOf_poly {lab : γ → List (ℕ × ℕ)} {w : γ → ℕ}
    (hlab : ComputableInPolyTime lab encIn encLP) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => predOf (lab x) (w x)) encIn encNat := by
  have e : (fun x => predOf (lab x) (w x)) = fun x => ((predFind (lab x) (w x)).getD (0, 0)).2 := rfl
  rw [e]; fun_prop
end Basic2
theorem augStep_poly : ComputableInPolyTime
    (fun p : List (ℕ × ℕ) × (ℕ × List (ℕ × ℕ) × Bool) => augStep p.1 p.2)
    (encPair encLP encSt) encSt := by
  have e : (fun p : List (ℕ × ℕ) × (ℕ × List (ℕ × ℕ) × Bool) => augStep p.1 p.2) = fun p =>
      if p.2.2.2 then p.2 else
      if (findL p.2.2.1 (predOf p.1 p.2.1)).isSome then
        (((findL p.2.2.1 (predOf p.1 p.2.1)).getD (0, 0)).2,
          filterL p.2.2.1 (predOf p.1 p.2.1) ++ [(predOf p.1 p.2.1, p.2.1)], false)
      else (p.2.1, p.2.2.1 ++ [(predOf p.1 p.2.1, p.2.1)], true) := rfl
  rw [e]; fun_prop
theorem sizes_in (x : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    (encList encE x.1).length ≤ (encPair encLP encLP x).length ∧
      (encList encE x.2).length ≤ (encPair encLP encLP x).length := by
  constructor <;>
  · show _ ≤ (encPair (encList encE) (encList encE) x).length
    rw [length_encPair]; omega
theorem num_in {l : List (ℕ × ℕ)} {S : ℕ} (hS : (encList encE l).length ≤ S) {f : ℕ × ℕ}
    (hf : f ∈ l) : (encNat f.1).length ≤ S ∧ (encNat f.2).length ≤ S := by
  have := size_mem encE hf
  exact ⟨(size_fst f).trans (this.trans hS), (size_snd f).trans (this.trans hS)⟩
def GoodSt (S : ℕ) (st : ℕ × List (ℕ × ℕ) × Bool) : Prop :=
  (encNat st.1).length ≤ S ∧ ∀ f ∈ st.2.1, (encNat f.1).length ≤ S ∧ (encNat f.2).length ≤ S
theorem predOf_small {lab : List (ℕ × ℕ)} {S : ℕ} (hS : (encList encE lab).length ≤ S) (w : ℕ) :
    (encNat (predOf lab w)).length ≤ S := by
  unfold predOf
  cases h : lab.find? (fun p => p.1 == w) with
  | none => show (encNat 0).length ≤ S; exact Nat.zero_le _
  | some p => exact (num_in hS (List.mem_of_find?_eq_some h)).2
theorem augStep_good {lab : List (ℕ × ℕ)} {S : ℕ} (hS : (encList encE lab).length ≤ S)
    {st : ℕ × List (ℕ × ℕ) × Bool} (hg : GoodSt S st) :
    GoodSt S (augStep lab st) ∧ (augStep lab st).2.1.length ≤ st.2.1.length + 1 := by
  obtain ⟨w, Mc, b⟩ := st
  obtain ⟨hw, hMc⟩ := hg
  have hp := predOf_small hS w
  unfold augStep
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h : Mc.find? (fun f => f.1 == predOf lab w) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.length_append,
        List.length_singleton, le_refl, and_true]
      refine ⟨hw, fun f hf => ?_⟩
      rcases List.mem_append.1 hf with hf | hf
      · exact hMc f hf
      · simp only [List.mem_singleton] at hf; subst hf; exact ⟨hp, hw⟩
    | some g =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, List.length_append,
        List.length_singleton]
      have hg := List.mem_of_find?_eq_some h
      refine ⟨⟨(hMc g hg).2, fun f hf => ?_⟩, ?_⟩
      · rcases List.mem_append.1 hf with hf | hf
        · exact hMc f (List.mem_filter.1 hf).1
        · simp only [List.mem_singleton] at hf; subst hf; exact ⟨hp, hw⟩
      · have := List.length_filter_le (fun g => !(g.1 == predOf lab w)) Mc
        omega
  · simp only [↓reduceIte]; exact ⟨⟨hw, hMc⟩, by omega⟩
theorem goodSt_size {S L : ℕ} {st : ℕ × List (ℕ × ℕ) × Bool} (hg : GoodSt S st)
    (hL : st.2.1.length ≤ L) :
    (encSt st).length ≤ 2 * S + 3 + 2 * (L * (2 * (3 * S + 1) + 1)) := by
  obtain ⟨w, Mc, b⟩ := st
  obtain ⟨hw, hMc⟩ := hg
  have hel : ∀ f ∈ Mc, (encE f).length ≤ 3 * S + 1 := by
    intro f hf
    have := size_pair f.1 f.2
    have h := hMc f hf
    simp only [Prod.mk.eta] at this
    omega
  have h1 := length_encList_le encE Mc hel
  have h2 : Mc.length * (2 * (3 * S + 1) + 1) ≤ L * (2 * (3 * S + 1) + 1) :=
    Nat.mul_le_mul_right _ hL
  show (encPair encNat (encPair (encList encE) encBool) (w, Mc, b)).length ≤ _
  rw [length_encPair, length_encPair]
  have : (encBool b).length = 1 := by simp
  simp only at hw h1 ⊢
  omega
theorem augRun_poly : ComputableInPolyTime (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => augRun x.1 x.2)
    (encPair encLP encLP) encSt := by
  have e : (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => augRun x.1 x.2) = fun x =>
      (augStep x.2)^[x.2.length + 1] (((freeFind x.1 x.2).getD (0, 0)).1, x.1, false) := rfl
  rw [e]
  have hpar : ComputableInPolyTime (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => x.2)
      (encPair encLP encLP) encLP := by fun_prop
  have hcount : ComputableInPolyTime (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => x.2.length + 1)
      (encPair encLP encLP) encUnary := by fun_prop
  have hinit : ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => (((freeFind x.1 x.2).getD (0, 0)).1, x.1, false))
      (encPair encLP encLP) encSt := by fun_prop
  refine ComputableInPolyTime.iterateWith hpar hcount hinit augStep_poly
    (bound := fun x => 100 * ((encPair encLP encLP x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 100 2 (fun _ => le_rfl)) ?_
  intro x i hi
  set S := (encPair encLP encLP x).length
  obtain ⟨h1, h2⟩ := sizes_in x
  have key : ∀ j, GoodSt S ((augStep x.2)^[j] (((freeFind x.1 x.2).getD (0, 0)).1, x.1, false)) ∧
      ((augStep x.2)^[j] (((freeFind x.1 x.2).getD (0, 0)).1, x.1, false)).2.1.length ≤
        x.1.length + j := by
    intro j
    induction j with
    | zero =>
      refine ⟨⟨?_, fun f hf => num_in h1 hf⟩, by simp⟩
      unfold freeFind
      cases h : x.2.find? (freeTest x.1) with
      | none => exact Nat.zero_le _
      | some p => exact (num_in h2 (List.mem_of_find?_eq_some h)).1
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := augStep_good h2 ih.1
      exact ⟨this.1, by omega⟩
  obtain ⟨hg, hl⟩ := key i
  have hL1 := length_le_size encE x.1
  have hL2 := length_le_size encE x.2
  have hs := goodSt_size hg (L := 2 * S + 1) (by omega)
  calc _ ≤ 2 * S + 3 + 2 * ((2 * S + 1) * (2 * (3 * S + 1) + 1)) := hs
    _ ≤ 100 * (S + 1) ^ 2 := by nlinarith
section Wrap
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem labels_poly' {E M : γ → List (ℕ × ℕ)}
    (hE : ComputableInPolyTime E encIn encLP) (hM : ComputableInPolyTime M encIn encLP) :
    ComputableInPolyTime (fun x => labels (E x) (M x)) encIn encLP := by
  have h : ComputableInPolyTime (fun x => (E x, M x)) encIn (encPair encLP encLP) := by fun_prop
  have h2 := labels_poly.comp h
  exact h2
@[fun_prop] theorem augRun_poly' {M lab : γ → List (ℕ × ℕ)}
    (hM : ComputableInPolyTime M encIn encLP) (hlab : ComputableInPolyTime lab encIn encLP) :
    ComputableInPolyTime (fun x => augRun (M x) (lab x)) encIn encSt := by
  have h : ComputableInPolyTime (fun x => (M x, lab x)) encIn (encPair encLP encLP) := by fun_prop
  have h2 := augRun_poly.comp h
  exact h2
end Wrap
theorem phase_poly : ComputableInPolyTime (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => phase x.1 x.2)
    (encPair encLP encLP) encLP := by
  have e : (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => phase x.1 x.2) = fun x =>
      if (freeFind x.2 (labels x.1 x.2)).isSome && (augRun x.2 (labels x.1 x.2)).2.2 then
        (augRun x.2 (labels x.1 x.2)).2.1 else x.2 := rfl
  rw [e]; fun_prop
theorem phase_iter_mat (E : List (ℕ × ℕ)) (t : ℕ) : IsMat E ((phase E)^[t] []) := by
  induction t with
  | zero => exact ⟨by simp, by simp, by simp⟩
  | succ t ih => rw [Function.iterate_succ_apply']; exact (phase_spec ih).1
theorem maxMatch_poly : ComputableInPolyTime maxMatch encLP encLP := by
  have e : maxMatch = fun E => (phase ((fun E => E) E))^[E.length] ((fun _ => ([] : List (ℕ × ℕ))) E) := rfl
  rw [e]
  have hpar : ComputableInPolyTime (fun E : List (ℕ × ℕ) => E) encLP encLP := by fun_prop
  have hcount : ComputableInPolyTime (fun E : List (ℕ × ℕ) => E.length) encLP encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun _ : List (ℕ × ℕ) => ([] : List (ℕ × ℕ))) encLP encLP := by
    fun_prop
  refine ComputableInPolyTime.iterateWith hpar hcount hinit phase_poly
    (bound := fun E => 8 * ((encLP E).length + 1) ^ 2)
    (PolyBounded.of_forall_le 8 2 (fun _ => le_rfl)) ?_
  intro E i _
  have hM := phase_iter_mat E i
  set M := (phase E)^[i] []
  set S := (encList encE E).length
  have hel : ∀ f ∈ M, (encE f).length ≤ S := fun f hf => size_mem encE (hM.1 f hf)
  have hlen : M.length ≤ S := by
    have h1 := List.Nodup.length_le_of_subset (List.Nodup.of_map _ hM.2.1) hM.1
    have h2 := length_le_size encE E
    omega
  have h := length_encList_le encE M hel
  show (encList encE M).length ≤ 8 * (S + 1) ^ 2
  calc (encList encE M).length ≤ M.length * (2 * S + 1) := h
    _ ≤ S * (2 * S + 1) := Nat.mul_le_mul_right _ hlen
    _ ≤ 8 * (S + 1) ^ 2 := by nlinarith
end CoordBoundaries.Throughput.BM
end


