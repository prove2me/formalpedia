-- Prove2me | solution 1 for NCFactorClosure607.Circuits.Aux.cofactorMap_eq_subst
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:57:39.934935+00:00
-- url     : https://prove2.me/submissions/e1108374-db3f-4b3c-8595-a07f32e11228

import Mathlib
import Definitions.hex_4f.hex_a9.Def_NCFactorClosure607_Circuits_TransitionMatrices
open NCFactorClosure607.Circuits
namespace NCFactorClosure607.Circuits.RUNS
variable {F : Type*} [Field F] {X : Type*}

theorem expand (P : FreeAlgebra F X) :
    P = (coeffs P).sum (fun w a => a • wordPoly w) := by
  conv_lhs => rw [← (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := F) (X := X)).symm_apply_apply P]
  show (MonoidAlgebra.lift F (FreeAlgebra F X) (FreeMonoid X) (FreeMonoid.lift (FreeAlgebra.ι F)))
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid P) = _
  rw [MonoidAlgebra.lift_apply]
  simp only [FreeMonoid.lift_apply]; rfl

variable (data : CofactorData F X)

def Run (q : State data.b) : State data.b → List (Transition data.b X) → List X → Prop
  | p, [], w => p = q ∧ w = []
  | p, t :: ρ, w => t.src = p ∧ ∃ w', w = data.consumed t ++ w' ∧ Run q t.tgt ρ w'

open Classical in
noncomputable def E : Fin (data.b + 1) → List X → Finset (List (Transition data.b X))
  | i, [] => if i = Fin.last data.b then {[]} else ∅
  | i, x :: w => (Finset.univ.filter fun t : Fin data.b => t.castSucc = i ∧ data.letter t = x).biUnion
      fun t => (E t.succ w).image (List.cons (Transition.advance t)) ∪
        (E 0 w).image (List.cons (Transition.reset t))

open Classical in
noncomputable def N : List X → Finset (List (Transition data.b X))
  | [] => (E data 0 []).image (List.cons Transition.enter)
  | x :: w => (N w).image (List.cons (Transition.copy x)) ∪
      (E data 0 (x :: w)).image (List.cons Transition.enter)

noncomputable def Mw (w : List X) : Matrix (State data.b) (State data.b) (FreeAlgebra F X) :=
  (w.map data.transMatrix).prod

theorem mem_E (w : List X) : ∀ (i : Fin (data.b + 1)) (ρ : List (Transition data.b X)),
    ρ ∈ E data i w ↔ Run data (some (Fin.last data.b)) (some i) ρ w := by
  induction w with
  | nil =>
    intro i ρ
    cases ρ with
    | nil => simp only [E, Run]; split_ifs <;> simp_all
    | cons t ρ =>
      simp only [E, Run]
      constructor
      · intro h; split_ifs at h <;> simp at h
      · rintro ⟨hs, w', hw, -⟩
        cases t <;> simp_all [Transition.src, CofactorData.consumed]
  | cons x w ih =>
    intro i ρ
    cases ρ with
    | nil => simp [E, Run]
    | cons t ρ =>
      simp only [E, Run, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image]
      cases t with
      | copy y => simp [Transition.src]
      | enter => simp [Transition.src]
      | advance s =>
        simp only [Transition.src, Transition.tgt, CofactorData.consumed, List.cons_append,
          List.nil_append, List.cons.injEq, Option.some.injEq, ih]
        constructor
        · rintro ⟨t, ⟨hti, htx⟩, h | h⟩
          · obtain ⟨a, ha, hh, rfl⟩ := h
            cases hh
            exact ⟨hti, w, ⟨htx.symm, rfl⟩, ha⟩
          · obtain ⟨a, ha, hh, rfl⟩ := h
            cases hh
        · rintro ⟨hsi, w', ⟨hx, rfl⟩, hr⟩
          exact ⟨s, ⟨hsi, hx.symm⟩, Or.inl ⟨ρ, hr, rfl, rfl⟩⟩
      | reset s =>
        simp only [Transition.src, Transition.tgt, CofactorData.consumed, List.cons_append,
          List.nil_append, List.cons.injEq, Option.some.injEq, ih]
        constructor
        · rintro ⟨t, ⟨hti, htx⟩, h | h⟩
          · obtain ⟨a, ha, hh, rfl⟩ := h
            cases hh
          · obtain ⟨a, ha, hh, rfl⟩ := h
            cases hh
            exact ⟨hti, w, ⟨htx.symm, rfl⟩, ha⟩
        · rintro ⟨hsi, w', ⟨hx, rfl⟩, hr⟩
          exact ⟨s, ⟨hsi, hx.symm⟩, Or.inr ⟨ρ, hr, rfl, rfl⟩⟩

theorem mem_N (w : List X) : ∀ (ρ : List (Transition data.b X)),
    ρ ∈ N data w ↔ Run data (some (Fin.last data.b)) none ρ w := by
  induction w with
  | nil =>
    intro ρ
    cases ρ with
    | nil => simp [N, Run]
    | cons t ρ =>
      simp only [N, Run, Finset.mem_image, List.cons.injEq]
      cases t with
      | copy y => simp [CofactorData.consumed]
      | enter =>
        simp only [Transition.src, Transition.tgt, CofactorData.consumed, List.nil_append,
          true_and, mem_E]
        constructor
        · rintro ⟨a, ha, -, rfl⟩; exact ⟨[], rfl, ha⟩
        · rintro ⟨w', rfl, h⟩; exact ⟨ρ, h, rfl⟩
      | advance s => simp [Transition.src]
      | reset s => simp [Transition.src]
  | cons x w ih =>
    intro ρ
    cases ρ with
    | nil => simp [N, Run]
    | cons t ρ =>
      simp only [N, Run, Finset.mem_union, Finset.mem_image, List.cons.injEq]
      cases t with
      | copy y =>
        simp only [Transition.src, Transition.tgt, CofactorData.consumed, List.cons_append,
          List.nil_append, List.cons.injEq, true_and, ih, reduceCtorEq, false_and, and_false,
          exists_false, or_false, Transition.copy.injEq]
        constructor
        · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨w, ⟨rfl, rfl⟩, ha⟩
        · rintro ⟨w', ⟨rfl, rfl⟩, h⟩; exact ⟨ρ, h, rfl, rfl⟩
      | enter =>
        simp only [Transition.src, Transition.tgt, CofactorData.consumed, List.nil_append,
          true_and, mem_E, reduceCtorEq, false_and, and_false, exists_false, false_or]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨_, rfl, ha⟩
        · rintro ⟨w', rfl, h⟩; exact ⟨ρ, h, rfl⟩
      | advance s => simp [Transition.src]
      | reset s => simp [Transition.src]


theorem chain_iff (q : State data.b) : ∀ (ρ : List (Transition data.b X)) (t : Transition data.b X)
    (p : State data.b) (w : List X),
    ((t :: ρ).IsChain (fun t t' => t.tgt = t'.src) ∧
      (t :: ρ).getLast?.map Transition.tgt = some q ∧ (t :: ρ).flatMap data.consumed = w ∧
      t.src = p) ↔ Run data q p (t :: ρ) w := by
  intro ρ
  induction ρ with
  | nil =>
    intro t p w
    simp only [List.isChain_singleton, List.getLast?_singleton, Option.map_some,
      Option.some.injEq, List.flatMap_cons, List.flatMap_nil, List.append_nil, true_and, Run]
    constructor
    · rintro ⟨hq, rfl, hp⟩; exact ⟨hp, [], by simp, hq, rfl⟩
    · rintro ⟨hp, w', rfl, hq, rfl⟩; exact ⟨hq, by simp, hp⟩
  | cons t2 ρ ih =>
    intro t p w
    have e1 : (t :: t2 :: ρ).getLast? = (t2 :: ρ).getLast? := by
      simp [List.getLast?_cons_cons]
    rw [List.isChain_cons_cons, e1, List.flatMap_cons]
    show _ ↔ t.src = p ∧ ∃ w', w = data.consumed t ++ w' ∧ Run data q t.tgt (t2 :: ρ) w'
    constructor
    · rintro ⟨⟨h12, hc⟩, hl, hw, hp⟩
      exact ⟨hp, _, hw.symm, (ih t2 t.tgt _).1 ⟨hc, hl, rfl, h12.symm⟩⟩
    · rintro ⟨hp, w', rfl, hr⟩
      obtain ⟨hc, hl, hw, h12⟩ := (ih t2 t.tgt w').2 hr
      exact ⟨⟨h12.symm, hc⟩, hl, by rw [hw], hp⟩

theorem accepting_iff (w : FreeMonoid X) (ρ : List (Transition data.b X)) :
    data.IsAcceptingRun w ρ ↔ Run data (some (Fin.last data.b)) none ρ w.toList := by
  cases ρ with
  | nil => simp [CofactorData.IsAcceptingRun, Run]
  | cons t ρ =>
    rw [← chain_iff]
    simp only [CofactorData.IsAcceptingRun, List.head?_cons, Option.mem_def, Option.some.injEq,
      forall_eq']
    tauto

theorem finsum_runs (w : FreeMonoid X) :
    (∑ᶠ ρ : {ρ : List (Transition data.b X) // data.IsAcceptingRun w ρ}, data.runProduct ρ.1) =
      ∑ ρ ∈ N data w.toList, data.runProduct ρ := by
  have hmem : ∀ ρ, ρ ∈ N data w.toList ↔ data.IsAcceptingRun w ρ := fun ρ =>
    (mem_N data _ ρ).trans (accepting_iff data w ρ).symm
  letI : Fintype {ρ // data.IsAcceptingRun w ρ} := Fintype.ofFinset (N data w.toList) hmem
  rw [finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ hmem _).symm


theorem rp_cons (t : Transition data.b X) (ρ : List (Transition data.b X)) :
    data.runProduct (t :: ρ) = data.label t * data.runProduct ρ := by
  simp [CofactorData.runProduct]

theorem Mw_cons (x : X) (w : List X) : Mw data (x :: w) = data.transMatrix x * Mw data w := by
  simp [Mw]

theorem trans_some_none (x : X) (i : Fin (data.b + 1)) : data.transMatrix x (some i) none = 0 := rfl
theorem trans_some_some (x : X) (i j : Fin (data.b + 1)) :
    data.transMatrix x (some i) (some j) = algebraMap F _ (data.eraseMatrix x i j) := rfl
theorem trans_none_none (x : X) : data.transMatrix x none none = FreeAlgebra.ι F x := rfl
theorem trans_none_some (x : X) (j : Fin (data.b + 1)) :
    data.transMatrix x none (some j) = algebraMap F _ (data.eraseMatrix x 0 j) := rfl

theorem sum_E (w : List X) : ∀ i : Fin (data.b + 1),
    ∑ ρ ∈ E data i w, data.runProduct ρ = Mw data w (some i) (some (Fin.last data.b)) := by
  classical
  induction w with
  | nil =>
    intro i
    simp only [E, Mw, List.map_nil, List.prod_nil, Matrix.one_apply, Option.some.injEq]
    split_ifs <;> simp [CofactorData.runProduct]
  | cons x w ih =>
    intro i
    rw [E, Finset.sum_biUnion]
    · have hl : ∀ t ∈ (Finset.univ.filter fun t : Fin data.b => t.castSucc = i ∧ data.letter t = x),
          ∑ ρ ∈ (E data t.succ w).image (List.cons (Transition.advance t)) ∪
            (E data 0 w).image (List.cons (Transition.reset t)), data.runProduct ρ =
          Mw data w (some t.succ) (some (Fin.last data.b)) +
            algebraMap F _ (data.resetCoeff t) * Mw data w (some 0) (some (Fin.last data.b)) := by
        intro t _
        rw [Finset.sum_union, Finset.sum_image, Finset.sum_image]
        · simp only [rp_cons, CofactorData.label, one_mul, ← Finset.mul_sum, ih]
        · intro a _ b _ h; exact List.cons_injective h
        · intro a _ b _ h; exact List.cons_injective h
        · rw [Finset.disjoint_left]
          intro a ha ha'
          simp only [Finset.mem_image] at ha ha'
          obtain ⟨_, _, rfl⟩ := ha
          obtain ⟨_, _, h⟩ := ha'
          simp at h
      rw [Finset.sum_congr rfl hl, Finset.sum_filter]
      rw [Mw_cons, Matrix.mul_apply, Fintype.sum_option, trans_some_none, zero_mul, zero_add]
      simp only [trans_some_some, CofactorData.eraseMatrix, Matrix.of_apply, map_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases h1 : t.castSucc = i <;> by_cases h2 : data.letter t = x <;>
        simp [h1, h2, map_add, add_mul, Finset.sum_add_distrib, apply_ite (algebraMap F _),
          ite_mul, Finset.sum_ite_eq]
    · intro t _ t' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha ha'
      simp only [Finset.mem_union, Finset.mem_image] at ha ha'
      rcases ha with ⟨b1, -, rfl⟩ | ⟨b1, -, rfl⟩ <;> rcases ha' with ⟨b2, -, h⟩ | ⟨b2, -, h⟩ <;>
        simp at h <;> exact hne h.1.symm

theorem sum_N (hb : 1 ≤ data.b) (w : List X) :
    ∑ ρ ∈ N data w, data.runProduct ρ = Mw data w none (some (Fin.last data.b)) := by
  classical
  induction w with
  | nil =>
    have h0 : (0 : Fin (data.b + 1)) ≠ Fin.last data.b := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [N, E, h0, Mw]
  | cons x w ih =>
    rw [N, Finset.sum_union, Finset.sum_image, Finset.sum_image]
    · simp only [rp_cons, CofactorData.label, ← Finset.mul_sum, ih, one_mul, sum_E]
      simp only [Mw_cons, Matrix.mul_apply, Fintype.sum_option, trans_none_none, trans_some_none,
        trans_none_some, trans_some_some, zero_mul, zero_add]
    · intro a _ b _ h; exact List.cons_injective h
    · intro a _ b _ h; exact List.cons_injective h
    · rw [Finset.disjoint_left]
      intro a ha ha'
      simp only [Finset.mem_image] at ha ha'
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, h⟩ := ha'
      simp at h

theorem mapWord_eq (hb : 1 ≤ data.b) (w : FreeMonoid X) :
    data.mapWord w = algebraMap F _ data.c⁻¹ *
      data.substMatrix (wordPoly w) none (some (Fin.last data.b)) := by
  rw [CofactorData.mapWord, finsum_runs, sum_N data hb]
  congr 2
  unfold CofactorData.substMatrix wordPoly Mw
  rw [map_list_prod, List.map_map]
  have : List.map (⇑(FreeAlgebra.lift F data.transMatrix) ∘ FreeAlgebra.ι F) (FreeMonoid.toList w) =
      List.map data.transMatrix (FreeMonoid.toList w) :=
    List.map_congr_left (fun y _ => by simp)
  rw [this]

end NCFactorClosure607.Circuits.RUNS

open NCFactorClosure607.Circuits

theorem solution {F : Type*} [Field F] {X : Type*} (data : CofactorData F X)
    (hb : 1 ≤ data.b) (P : FreeAlgebra F X) :
    data.cofactorMap P =
      algebraMap F (FreeAlgebra F X) data.c⁻¹ *
        data.substMatrix P none (some (Fin.last data.b)) := by
  have hs : data.substMatrix P =
      (coeffs P).sum (fun w a => a • data.substMatrix (wordPoly w)) := by
    conv_lhs => rw [RUNS.expand P]
    unfold CofactorData.substMatrix
    unfold Finsupp.sum
    rw [map_sum]
    simp only [map_smul]
  rw [hs]
  unfold CofactorData.cofactorMap Finsupp.sum
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  dsimp only
  rw [Matrix.smul_apply, mul_smul_comm, RUNS.mapWord_eq data hb]
