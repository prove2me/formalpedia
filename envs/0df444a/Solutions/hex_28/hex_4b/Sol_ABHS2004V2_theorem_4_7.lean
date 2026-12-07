-- Prove2me | solution 1 for ABHS2004V2.theorem_4_7
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-06T12:26:28.79049+00:00
-- url     : https://prove2.me/submissions/94a44063-614c-4738-a2ef-a5101a30b9df

import Lean
import Definitions.hex_88.hex_09.Def_ABHS2004V2_Realizability

set_option autoImplicit false

namespace ABHS2004V2

namespace Thm47Proof

/-! ## Part 1: Basic properties of `cleanTy`, `inferType`, `tau`, and `dummyTerm` -/

private theorem cleanTy_lolli_eq_unit_iff (ρ σ : Ty) :
    cleanTy (.lolli ρ σ) = .unit ↔ cleanTy σ = .unit := by
  simp only [cleanTy]
  by_cases hσ : cleanTy σ = .unit
  · simp [hσ]
  · by_cases hρ : cleanTy ρ = .unit
    · simp [hσ, hρ]
    · simp [hσ, hρ]

private theorem cleanTy_tensor_eq_unit_iff (ρ σ : Ty) :
    cleanTy (.tensor ρ σ) = .unit ↔ cleanTy ρ = .unit ∧ cleanTy σ = .unit := by
  simp only [cleanTy]
  by_cases hσ : cleanTy σ = .unit
  · simp [hσ]
  · by_cases hρ : cleanTy ρ = .unit
    · simp [hσ, hρ]
    · simp [hσ, hρ]

private theorem cleanTy_prod_eq_unit_iff (ρ σ : Ty) :
    cleanTy (.prod ρ σ) = .unit ↔ cleanTy ρ = .unit ∧ cleanTy σ = .unit := by
  simp only [cleanTy]
  by_cases hσ : cleanTy σ = .unit
  · simp [hσ]
  · by_cases hρ : cleanTy ρ = .unit
    · simp [hσ, hρ]
    · simp [hσ, hρ]

private theorem weaklyTyped_of_hasType {r : Term} {ρ : Ty} (ht : HasType r ρ) :
    WeaklyTyped r ρ := by
  induction ht with
  | var x => exact WeaklyTyped.var x
  | const c => exact WeaklyTyped.const c
  | lam x _ ih => exact WeaklyTyped.lam x ih
  | app _ _ _ ihr ihs => exact WeaklyTyped.app ihr ihs
  | iter _ _ _ ihr ihs => exact WeaklyTyped.iter ihr ihs

private theorem inferType_of_weaklyTyped {r : Term} {ρ : Ty} (hw : WeaklyTyped r ρ) :
    inferType r = some ρ := by
  induction hw with
  | var x => rfl
  | const c => rfl
  | lam x _ ih => simp [inferType, ih]
  | app _ _ ihr ihs => simp [inferType, ihr, ihs]
  | iter _ _ ihr ihs => simp [inferType, ihr, ihs]

private theorem tau_renameFreeVarFormula (A : Formula) (x y : Var) :
    tau (renameFreeVarFormula A x y) = tau A := by
  induction A with
  | pred _ _ => rfl
  | existPred _ _ => rfl
  | imp B C ihB ihC => simp [renameFreeVarFormula, tau, ihB, ihC]
  | tensor B C ihB ihC => simp [renameFreeVarFormula, tau, ihB, ihC]
  | conj B C ihB ihC => simp [renameFreeVarFormula, tau, ihB, ihC]
  | disj B C ihB ihC => simp [renameFreeVarFormula, tau, ihB, ihC]
  | all v B ih =>
    simp only [renameFreeVarFormula]
    split <;> simp [tau, ih]
  | ex v B ih =>
    simp only [renameFreeVarFormula]
    split <;> simp [tau, ih]

private theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  have hle : ∀ n m, m < n → P m := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      by_cases hlt : m < n
      · exact ih m hlt
      · have heq : m = n := by omega
        subst heq
        exact h m ih
  intro n
  exact hle (n + 1) n (Nat.lt_succ_self n)

private theorem tau_substFormula :
    ∀ (n : Nat) (A : Formula) (x : Var) (s : Term),
      formulaSize A = n → tau (substFormula A x s) = tau A := by
  refine nat_strong_ind fun n ih => ?_
  intro A x s hsz
  cases A with
  | pred _ _ => simp [substFormula, tau]
  | existPred _ _ => simp [substFormula, tau]
  | imp B C =>
    simp only [substFormula, tau]
    rw [ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl,
        ih (formulaSize C) (by simp [formulaSize] at hsz; omega) C x s rfl]
  | tensor B C =>
    simp only [substFormula, tau]
    rw [ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl,
        ih (formulaSize C) (by simp [formulaSize] at hsz; omega) C x s rfl]
  | conj B C =>
    simp only [substFormula, tau]
    rw [ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl,
        ih (formulaSize C) (by simp [formulaSize] at hsz; omega) C x s rfl]
  | disj B C =>
    simp only [substFormula, tau]
    rw [ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl,
        ih (formulaSize C) (by simp [formulaSize] at hsz; omega) C x s rfl]
  | all v B =>
    simp only [substFormula]
    split
    · rfl
    · split
      · simp only [tau]
        rw [ih (formulaSize (renameFreeVarFormula B v _))
            (by simp [formulaSize, renameFreeVarFormula_size] at hsz ⊢; omega)
            (renameFreeVarFormula B v _) x s rfl,
            tau_renameFreeVarFormula]
      · simp only [tau]
        exact ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl
  | ex v B =>
    simp only [substFormula]
    split
    · rfl
    · split
      · simp only [tau]
        rw [ih (formulaSize (renameFreeVarFormula B v _))
            (by simp [formulaSize, renameFreeVarFormula_size] at hsz ⊢; omega)
            (renameFreeVarFormula B v _) x s rfl,
            tau_renameFreeVarFormula]
      · simp only [tau]
        exact ih (formulaSize B) (by simp [formulaSize] at hsz; omega) B x s rfl

private theorem tau_substFormula' (A : Formula) (x : Var) (s : Term) :
    tau (substFormula A x s) = tau A :=
  tau_substFormula (formulaSize A) A x s rfl

private theorem tau_eqChainImp (ρs : List Ty) (xs ys : List Term) (B : Formula) :
    cleanTy (tau (eqChainImp ρs xs ys B)) = cleanTy (tau B) := by
  induction ρs generalizing xs ys with
  | nil => rfl
  | cons ρ ρs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        simp only [eqChainImp, Formula.eqForm, tau, cleanTy]
        rw [ih xs ys]
        by_cases h : cleanTy (tau B) = .unit
        · simp [h]
        · simp [h]

private theorem dummyTerm_props (ρ : Ty) :
    WeaklyTyped (dummyTerm ρ) ρ ∧
    (cleanTy ρ = .unit → freeVarOccurrences (dummyTerm ρ) = []) := by
  induction ρ with
  | unit =>
    exact ⟨WeaklyTyped.const .eps, fun _ => rfl⟩
  | diamond =>
    exact ⟨WeaklyTyped.var ⟨0, .diamond⟩, fun h => by simp [cleanTy] at h⟩
  | list ρ _ =>
    exact ⟨WeaklyTyped.const (.nil ρ), fun h => by simp [cleanTy] at h⟩
  | lolli ρ σ _ ihσ =>
    refine ⟨WeaklyTyped.lam ⟨0, ρ⟩ ihσ.1, fun h => ?_⟩
    have hσ : cleanTy σ = .unit := (cleanTy_lolli_eq_unit_iff ρ σ).mp h
    simp [dummyTerm, freeVarOccurrences, ihσ.2 hσ]
  | tensor ρ σ ihρ ihσ =>
    refine ⟨WeaklyTyped.app (WeaklyTyped.app (WeaklyTyped.const (.tensorIntro ρ σ)) ihρ.1) ihσ.1, fun h => ?_⟩
    obtain ⟨hρ, hσ⟩ := (cleanTy_tensor_eq_unit_iff ρ σ).mp h
    simp [dummyTerm, freeVarOccurrences, ihρ.2 hρ, ihσ.2 hσ]
  | prod ρ σ ihρ ihσ =>
    refine ⟨WeaklyTyped.app (WeaklyTyped.app (WeaklyTyped.app
        (WeaklyTyped.const (.prodIntro ρ σ .unit))
        (WeaklyTyped.lam ⟨0, .unit⟩ ihρ.1))
        (WeaklyTyped.lam ⟨0, .unit⟩ ihσ.1))
        (WeaklyTyped.const .eps), fun h => ?_⟩
    obtain ⟨hρ, hσ⟩ := (cleanTy_prod_eq_unit_iff ρ σ).mp h
    simp [dummyTerm, freeVarOccurrences, ihρ.2 hρ, ihσ.2 hσ]
  | sum ρ σ ihρ _ =>
    exact ⟨WeaklyTyped.app (WeaklyTyped.const (.inl ρ σ)) ihρ.1, fun h => by simp [cleanTy] at h⟩

/-! ## Part 2: `cleanConst` and `cleanTerm` soundness -/

private theorem idTerm_hasType (ρ : Ty) :
    HasType (Term.idTerm ρ) (.lolli ρ ρ) ∧ freeVarOccurrences (Term.idTerm ρ) = [] := by
  exact ⟨HasType.lam ⟨0, ρ⟩ (HasType.var ⟨0, ρ⟩), by simp [Term.idTerm, freeVarOccurrences]⟩

private theorem disjFV_of_closed_left {r s : Term} (hr : freeVarOccurrences r = []) :
    DisjointFV r s := by
  intro v hv; rw [hr] at hv; cases hv

private theorem disjFV_of_closed_right {r s : Term} (hs : freeVarOccurrences s = []) :
    DisjointFV r s := by
  intro v _ hv; rw [hs] at hv; cases hv

private theorem cleanConst_sound (c : Const) :
    HasType (cleanConst c) (cleanTy c.ty) ∧ freeVarOccurrences (cleanConst c) = [] := by
  unfold cleanConst
  by_cases hunit : cleanTy c.ty = .unit
  · simp only [hunit, beq_self_eq_true, ↓reduceIte]
    exact ⟨HasType.const .eps, rfl⟩
  · have hbeq : (cleanTy c.ty == .unit) = false := beq_false_of_ne hunit
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases c with
    | eps =>
      exact absurd rfl hunit
    | nil ρ =>
      exact ⟨HasType.const (.nil (cleanTy ρ)), rfl⟩
    | cons ρ =>
      simp only [Const.ty, cleanTy] at hunit ⊢
      by_cases hρ : cleanTy ρ = .unit
      · simp only [hρ, beq_self_eq_true, ↓reduceIte, Ty.nat, Term.succNat]
        constructor
        · refine HasType.lam ⟨0, .diamond⟩ (HasType.lam ⟨1, .list .unit⟩ ?_)
          refine HasType.app (HasType.app (HasType.app (HasType.const (.cons .unit))
            (HasType.var ⟨0, .diamond⟩) (disjFV_of_closed_left rfl))
            (HasType.const .eps) (disjFV_of_closed_right rfl))
            (HasType.var ⟨1, .list .unit⟩) ?_
          intro v hv1 hv2
          simp [freeVarOccurrences] at hv1 hv2
          subst hv1; cases hv2
        · simp [freeVarOccurrences]
      · have hρf : (cleanTy ρ == .unit) = false := beq_false_of_ne hρ
        simp only [hρf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨HasType.const (.cons (cleanTy ρ)), rfl⟩
    | tensorIntro ρ σ =>
      simp only [Const.ty] at hunit ⊢
      by_cases hρ : cleanTy ρ = .unit
      · have hσ : cleanTy σ ≠ .unit := by
          intro hs
          apply hunit
          simp [cleanTy, hρ, hs]
        simp only [hρ, beq_self_eq_true, ↓reduceIte, cleanTy, beq_false_of_ne hσ, Bool.false_eq_true]
        exact idTerm_hasType (cleanTy σ)
      · by_cases hσ : cleanTy σ = .unit
        · simp only [hσ, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hρ, Bool.false_eq_true, cleanTy]
          exact idTerm_hasType (cleanTy ρ)
        · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, cleanTy]
          exact ⟨HasType.const (.tensorIntro (cleanTy ρ) (cleanTy σ)), rfl⟩
    | tensorElim ρ σ τ =>
      simp only [Const.ty] at hunit ⊢
      have hτ : cleanTy τ ≠ .unit := by
        intro ht
        apply hunit
        simp [cleanTy, ht]
      by_cases hρ : cleanTy ρ = .unit
      · by_cases hσ : cleanTy σ = .unit
        · simp only [hρ, hσ, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            cleanTy, beq_false_of_ne hτ, Bool.false_eq_true]
          exact idTerm_hasType (cleanTy τ)
        · simp only [hρ, beq_self_eq_true, beq_false_of_ne hσ, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, cleanTy, beq_false_of_ne hτ]
          constructor
          · refine HasType.lam ⟨0, cleanTy σ⟩ (HasType.lam ⟨1, .lolli (cleanTy σ) (cleanTy τ)⟩ ?_)
            refine HasType.app (HasType.var _) (HasType.var _) ?_
            intro v hv1 hv2
            simp [freeVarOccurrences] at hv1 hv2
            subst hv1; cases hv2
          · simp [freeVarOccurrences]
      · by_cases hσ : cleanTy σ = .unit
        · simp only [hσ, beq_self_eq_true, beq_false_of_ne hρ, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, cleanTy, beq_false_of_ne hτ]
          constructor
          · refine HasType.lam ⟨0, cleanTy ρ⟩ (HasType.lam ⟨1, .lolli (cleanTy ρ) (cleanTy τ)⟩ ?_)
            refine HasType.app (HasType.var _) (HasType.var _) ?_
            intro v hv1 hv2
            simp [freeVarOccurrences] at hv1 hv2
            subst hv1; cases hv2
          · simp [freeVarOccurrences]
        · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, beq_false_of_ne hτ,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, cleanTy]
          exact ⟨HasType.const (.tensorElim (cleanTy ρ) (cleanTy σ) (cleanTy τ)), rfl⟩
    | prodIntro ρ σ τ =>
      simp only [Const.ty] at hunit ⊢
      by_cases hρ : cleanTy ρ = .unit
      · have hσ : cleanTy σ ≠ .unit := by
          intro hs; apply hunit; simp [cleanTy, hρ, hs]
        by_cases hτ : cleanTy τ = .unit
        · simp only [hρ, hτ, beq_self_eq_true, ↓reduceIte, cleanTy, beq_false_of_ne hσ, Bool.false_eq_true]
          exact idTerm_hasType (cleanTy σ)
        · simp only [hρ, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hτ, beq_false_of_ne hσ,
            Bool.false_eq_true, cleanTy]
          constructor
          · refine HasType.lam ⟨0, .lolli (cleanTy τ) (cleanTy σ)⟩ (HasType.lam ⟨1, cleanTy τ⟩ ?_)
            refine HasType.app (HasType.var _) (HasType.var _) ?_
            intro v hv1 hv2
            simp [freeVarOccurrences] at hv1 hv2
            subst hv1; cases hv2
          · simp [freeVarOccurrences]
      · by_cases hσ : cleanTy σ = .unit
        · by_cases hτ : cleanTy τ = .unit
          · simp only [hσ, hτ, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hρ, Bool.false_eq_true, cleanTy]
            exact idTerm_hasType (cleanTy ρ)
          · simp only [hσ, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hρ, beq_false_of_ne hτ,
              Bool.false_eq_true, cleanTy]
            constructor
            · refine HasType.lam ⟨0, .lolli (cleanTy τ) (cleanTy ρ)⟩ (HasType.lam ⟨1, cleanTy τ⟩ ?_)
              refine HasType.app (HasType.var _) (HasType.var _) ?_
              intro v hv1 hv2
              simp [freeVarOccurrences] at hv1 hv2
              subst hv1; cases hv2
            · simp [freeVarOccurrences]
        · by_cases hτ : cleanTy τ = .unit
          · simp only [hτ, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hρ, beq_false_of_ne hσ,
              Bool.false_eq_true, cleanTy]
            constructor
            · refine HasType.lam ⟨0, cleanTy ρ⟩ (HasType.lam ⟨1, cleanTy σ⟩ ?_)
              refine HasType.app (HasType.app (HasType.app
                (HasType.const (.prodIntro (cleanTy ρ) (cleanTy σ) .unit))
                (HasType.lam ⟨2, .unit⟩ (HasType.var ⟨0, cleanTy ρ⟩))
                (disjFV_of_closed_left rfl))
                (HasType.lam ⟨3, .unit⟩ (HasType.var ⟨1, cleanTy σ⟩)) ?_)
                (HasType.const .eps) (disjFV_of_closed_right rfl)
              intro v hv1 hv2
              simp [freeVarOccurrences] at hv1 hv2
              rw [hv1] at hv2; cases hv2
            · simp [freeVarOccurrences]
          · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, beq_false_of_ne hτ,
              Bool.false_eq_true, ↓reduceIte, cleanTy]
            exact ⟨HasType.const (.prodIntro (cleanTy ρ) (cleanTy σ) (cleanTy τ)), rfl⟩
    | fst ρ σ =>
      simp only [Const.ty] at hunit ⊢
      have hρ : cleanTy ρ ≠ .unit := by
        intro hr; apply hunit; simp [cleanTy, hr]
      by_cases hσ : cleanTy σ = .unit
      · simp only [hσ, beq_self_eq_true, ↓reduceIte, cleanTy, beq_false_of_ne hρ, Bool.false_eq_true]
        exact idTerm_hasType (cleanTy ρ)
      · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.const (.fst (cleanTy ρ) (cleanTy σ)), rfl⟩
    | snd ρ σ =>
      simp only [Const.ty] at hunit ⊢
      have hσ : cleanTy σ ≠ .unit := by
        intro hs; apply hunit; simp [cleanTy, hs]
      by_cases hρ : cleanTy ρ = .unit
      · simp only [hρ, beq_self_eq_true, ↓reduceIte, cleanTy, beq_false_of_ne hσ, Bool.false_eq_true]
        exact idTerm_hasType (cleanTy σ)
      · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.const (.snd (cleanTy ρ) (cleanTy σ)), rfl⟩
    | inl ρ σ =>
      simp only [Const.ty] at hunit ⊢
      by_cases hρ : cleanTy ρ = .unit
      · simp only [hρ, beq_self_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.app (HasType.const (.inl .unit (cleanTy σ))) (HasType.const .eps)
          (disjFV_of_closed_left rfl), rfl⟩
      · simp only [beq_false_of_ne hρ, Bool.false_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.const (.inl (cleanTy ρ) (cleanTy σ)), rfl⟩
    | inr ρ σ =>
      simp only [Const.ty] at hunit ⊢
      by_cases hσ : cleanTy σ = .unit
      · simp only [hσ, beq_self_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.app (HasType.const (.inr (cleanTy ρ) .unit)) (HasType.const .eps)
          (disjFV_of_closed_left rfl), rfl⟩
      · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, cleanTy]
        exact ⟨HasType.const (.inr (cleanTy ρ) (cleanTy σ)), rfl⟩
    | sumElim ρ σ τ =>
      simp only [Const.ty] at hunit ⊢
      have hτ : cleanTy τ ≠ .unit := by
        intro ht; apply hunit; simp [cleanTy, ht]
      by_cases hρ : cleanTy ρ = .unit
      · by_cases hσ : cleanTy σ = .unit
        · simp only [hρ, hσ, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            cleanTy, beq_false_of_ne hτ, Bool.false_eq_true]
          constructor
          · refine HasType.lam ⟨0, .sum .unit .unit⟩ (HasType.lam ⟨1, .prod (cleanTy τ) (cleanTy τ)⟩ ?_)
            refine HasType.app (HasType.app (HasType.const (.sumElim .unit .unit (cleanTy τ)))
              (HasType.var ⟨0, .sum .unit .unit⟩) (disjFV_of_closed_left rfl)) ?_ ?_
            · refine HasType.app (HasType.app (HasType.app
                (HasType.const (.prodIntro (.lolli .unit (cleanTy τ)) (.lolli .unit (cleanTy τ))
                  (.prod (cleanTy τ) (cleanTy τ))))
                (HasType.lam ⟨4, .prod (cleanTy τ) (cleanTy τ)⟩ (HasType.lam ⟨2, .unit⟩
                  (HasType.app (HasType.const (.fst (cleanTy τ) (cleanTy τ)))
                    (HasType.var ⟨4, .prod (cleanTy τ) (cleanTy τ)⟩) (disjFV_of_closed_left rfl))))
                (disjFV_of_closed_left rfl))
                (HasType.lam ⟨4, .prod (cleanTy τ) (cleanTy τ)⟩ (HasType.lam ⟨3, .unit⟩
                  (HasType.app (HasType.const (.snd (cleanTy τ) (cleanTy τ)))
                    (HasType.var ⟨4, .prod (cleanTy τ) (cleanTy τ)⟩) (disjFV_of_closed_left rfl))))
                (disjFV_of_closed_left (by simp [freeVarOccurrences])))
                (HasType.var ⟨1, .prod (cleanTy τ) (cleanTy τ)⟩)
                (disjFV_of_closed_left (by simp [freeVarOccurrences]))
            · intro v hv1 hv2
              simp [freeVarOccurrences] at hv1 hv2
              subst hv1; cases hv2
          · simp [freeVarOccurrences]
        · simp only [hρ, beq_self_eq_true, beq_false_of_ne hσ, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, cleanTy, beq_false_of_ne hτ]
          constructor
          · refine HasType.lam ⟨0, .sum .unit (cleanTy σ)⟩
              (HasType.lam ⟨1, .prod (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))⟩ ?_)
            refine HasType.app (HasType.app (HasType.const (.sumElim .unit (cleanTy σ) (cleanTy τ)))
              (HasType.var ⟨0, .sum .unit (cleanTy σ)⟩) (disjFV_of_closed_left rfl)) ?_ ?_
            · refine HasType.app (HasType.app (HasType.app
                (HasType.const (.prodIntro (.lolli .unit (cleanTy τ)) (.lolli (cleanTy σ) (cleanTy τ))
                  (.prod (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ)))))
                (HasType.lam ⟨3, .prod (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))⟩ (HasType.lam ⟨2, .unit⟩
                  (HasType.app (HasType.const (.fst (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))))
                    (HasType.var _) (disjFV_of_closed_left rfl))))
                (disjFV_of_closed_left rfl))
                (HasType.lam ⟨3, .prod (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))⟩
                  (HasType.app (HasType.const (.snd (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))))
                    (HasType.var _) (disjFV_of_closed_left rfl)))
                (disjFV_of_closed_left (by simp [freeVarOccurrences])))
                (HasType.var ⟨1, .prod (cleanTy τ) (.lolli (cleanTy σ) (cleanTy τ))⟩)
                (disjFV_of_closed_left (by simp [freeVarOccurrences]))
            · intro v hv1 hv2
              simp [freeVarOccurrences] at hv1 hv2
              subst hv1; cases hv2
          · simp [freeVarOccurrences]
      · by_cases hσ : cleanTy σ = .unit
        · simp only [hσ, beq_self_eq_true, beq_false_of_ne hρ, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, cleanTy, beq_false_of_ne hτ]
          constructor
          · refine HasType.lam ⟨0, .sum (cleanTy ρ) .unit⟩
              (HasType.lam ⟨1, .prod (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)⟩ ?_)
            refine HasType.app (HasType.app (HasType.const (.sumElim (cleanTy ρ) .unit (cleanTy τ)))
              (HasType.var ⟨0, .sum (cleanTy ρ) .unit⟩) (disjFV_of_closed_left rfl)) ?_ ?_
            · refine HasType.app (HasType.app (HasType.app
                (HasType.const (.prodIntro (.lolli (cleanTy ρ) (cleanTy τ)) (.lolli .unit (cleanTy τ))
                  (.prod (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ))))
                (HasType.lam ⟨3, .prod (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)⟩
                  (HasType.app (HasType.const (.fst (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)))
                    (HasType.var _) (disjFV_of_closed_left rfl)))
                (disjFV_of_closed_left rfl))
                (HasType.lam ⟨3, .prod (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)⟩ (HasType.lam ⟨2, .unit⟩
                  (HasType.app (HasType.const (.snd (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)))
                    (HasType.var _) (disjFV_of_closed_left rfl))))
                (disjFV_of_closed_left (by simp [freeVarOccurrences])))
                (HasType.var ⟨1, .prod (.lolli (cleanTy ρ) (cleanTy τ)) (cleanTy τ)⟩)
                (disjFV_of_closed_left (by simp [freeVarOccurrences]))
            · intro v hv1 hv2
              simp [freeVarOccurrences] at hv1 hv2
              subst hv1; cases hv2
          · simp [freeVarOccurrences]
        · simp only [beq_false_of_ne hρ, beq_false_of_ne hσ, beq_false_of_ne hτ,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, cleanTy]
          exact ⟨HasType.const (.sumElim (cleanTy ρ) (cleanTy σ) (cleanTy τ)), rfl⟩

private theorem restoreUnitIteratorArg_sound {step : Term} {τ : Ty}
    (ht : HasType step (.lolli .diamond (.lolli τ τ)))
    (hclosed : freeVarOccurrences step = []) :
    HasType (restoreUnitIteratorArg step) (.lolli .diamond (.lolli .unit (.lolli τ τ))) ∧
    freeVarOccurrences (restoreUnitIteratorArg step) = [] := by
  unfold restoreUnitIteratorArg
  constructor
  · refine HasType.lam _ (HasType.lam _ ?_)
    exact HasType.app ht (HasType.var _) (disjFV_of_closed_left hclosed)
  · simp [freeVarOccurrences, hclosed]

private theorem cleanTerm_of_hasType {r : Term} {ρ : Ty} (ht : HasType r ρ) :
    HasType (cleanTerm r) (cleanTy ρ) ∧
    (∀ v ∈ freeVarOccurrences (cleanTerm r),
      ∃ x ∈ freeVarOccurrences r, cleanTy x.ty ≠ .unit ∧ v = cleanVar x) := by
  induction ht with
  | var x =>
    have hinf : inferType (.var x) = some x.ty := rfl
    simp only [cleanTerm, hinf]
    by_cases hu : cleanTy x.ty = .unit
    · simp only [hu, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
      refine ⟨HasType.var (cleanVar x), fun v hv => ?_⟩
      simp only [freeVarOccurrences, List.mem_singleton] at hv
      exact ⟨x, by simp [freeVarOccurrences], hu, hv⟩
  | const c =>
    have hinf : inferType (.const c) = some c.ty := rfl
    simp only [cleanTerm, hinf]
    by_cases hu : cleanTy c.ty = .unit
    · simp only [hu, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨htc, hfvc⟩ := cleanConst_sound c
      exact ⟨htc, fun v hv => by rw [hfvc] at hv; cases hv⟩
  | @lam x body σ hbody ih =>
    have hinf : inferType (.lam x body) = some (.lolli x.ty σ) :=
      inferType_of_weaklyTyped (weaklyTyped_of_hasType (HasType.lam x hbody))
    simp only [cleanTerm, hinf]
    by_cases hu : cleanTy (.lolli x.ty σ) = .unit
    · simp only [hu, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · have hσ : cleanTy σ ≠ .unit := fun h => hu ((cleanTy_lolli_eq_unit_iff _ _).mpr h)
      simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hx : cleanTy x.ty = .unit
      · simp only [hx, beq_self_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli x.ty σ) = cleanTy σ := by
          simp [cleanTy, hx, beq_false_of_ne hσ]
        rw [hty]
        refine ⟨ih.1, fun v hv => ?_⟩
        obtain ⟨y, hy, hyu, rfl⟩ := ih.2 v hv
        have hyx : y ≠ x := fun h => hyu (h ▸ hx)
        exact ⟨y, by simp [freeVarOccurrences, hy, hyx], hyu, rfl⟩
      · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli x.ty σ) = .lolli (cleanTy x.ty) (cleanTy σ) := by
          simp [cleanTy, beq_false_of_ne hx, beq_false_of_ne hσ]
        rw [hty]
        refine ⟨HasType.lam (cleanVar x) ih.1, fun v hv => ?_⟩
        simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne, ne_eq] at hv
        obtain ⟨y, hy, hyu, rfl⟩ := ih.2 v hv.1
        have hyx : y ≠ x := fun h => hv.2 (congrArg cleanVar h)
        exact ⟨y, by simp [freeVarOccurrences, hy, hyx], hyu, rfl⟩
  | @app r s ρ σ hr hs hdisj ihr ihs =>
    have hinf : inferType (.app r s) = some σ :=
      inferType_of_weaklyTyped (weaklyTyped_of_hasType (HasType.app hr hs hdisj))
    have hinfs : inferType s = some ρ := inferType_of_weaklyTyped (weaklyTyped_of_hasType hs)
    simp only [cleanTerm, hinf, hinfs]
    by_cases hσ : cleanTy σ = .unit
    · simp only [hσ, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte]
      by_cases hρ : cleanTy ρ = .unit
      · simp only [hρ, beq_self_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli ρ σ) = cleanTy σ := by
          simp [cleanTy, hρ, beq_false_of_ne hσ]
        refine ⟨hty ▸ ihr.1, fun v hv => ?_⟩
        obtain ⟨x, hx, hxu, rfl⟩ := ihr.2 v hv
        exact ⟨x, by simp [freeVarOccurrences, hx], hxu, rfl⟩
      · simp only [beq_false_of_ne hρ, Bool.false_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli ρ σ) = .lolli (cleanTy ρ) (cleanTy σ) := by
          simp [cleanTy, beq_false_of_ne hρ, beq_false_of_ne hσ]
        have hdisj' : DisjointFV (cleanTerm r) (cleanTerm s) := by
          intro v hv1 hv2
          obtain ⟨x1, hx1, _, rfl⟩ := ihr.2 v hv1
          obtain ⟨x2, hx2, _, heq⟩ := ihs.2 (cleanVar x1) hv2
          have hx12 : x1 = x2 := cleanVar_injective heq
          subst hx12
          exact hdisj x1 hx1 hx2
        refine ⟨HasType.app (hty ▸ ihr.1) ihs.1 hdisj', fun v hv => ?_⟩
        simp only [freeVarOccurrences, List.mem_append] at hv
        cases hv with
        | inl h1 =>
          obtain ⟨x, hx, hxu, rfl⟩ := ihr.2 v h1
          exact ⟨x, by simp [freeVarOccurrences, hx], hxu, rfl⟩
        | inr h2 =>
          obtain ⟨x, hx, hxu, rfl⟩ := ihs.2 v h2
          exact ⟨x, by simp [freeVarOccurrences, hx], hxu, rfl⟩
  | @iter r s ρ τ hr hs hclosed ihr ihs =>
    have hinf : inferType (.iter r s) = some (.lolli τ τ) :=
      inferType_of_weaklyTyped (weaklyTyped_of_hasType (HasType.iter hr hs hclosed))
    have hinfr : inferType r = some (.list ρ) := inferType_of_weaklyTyped (weaklyTyped_of_hasType hr)
    simp only [cleanTerm, hinf, hinfr]
    by_cases hτ : cleanTy (.lolli τ τ) = .unit
    · simp only [hτ, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · have hτ' : cleanTy τ ≠ .unit := fun h => hτ ((cleanTy_lolli_eq_unit_iff _ _).mpr h)
      simp only [beq_false_of_ne hτ, Bool.false_eq_true, ↓reduceIte]
      have hs_closed : freeVarOccurrences (cleanTerm s) = [] := by
        cases hfv : freeVarOccurrences (cleanTerm s) with
        | nil => rfl
        | cons v _ =>
          obtain ⟨x, hx, _, _⟩ := ihs.2 v (by rw [hfv]; simp)
          rw [hclosed] at hx; cases hx
      have hty_res : cleanTy (.lolli τ τ) = .lolli (cleanTy τ) (cleanTy τ) := by
        simp [cleanTy, beq_false_of_ne hτ']
      rw [hty_res]
      by_cases hρ : cleanTy ρ = .unit
      · simp only [hρ, beq_self_eq_true, ↓reduceIte]
        have hs_ty : cleanTy (.lolli .diamond (.lolli ρ (.lolli τ τ))) =
            .lolli .diamond (.lolli (cleanTy τ) (cleanTy τ)) := by
          simp [cleanTy, hρ, beq_false_of_ne hτ']
        obtain ⟨hstep_t, hstep_cl⟩ := restoreUnitIteratorArg_sound (hs_ty ▸ ihs.1) hs_closed
        have hr_ty : HasType (cleanTerm r) (.list .unit) := by
          have : cleanTy (.list ρ) = .list .unit := by simp [cleanTy, hρ]
          exact this ▸ ihr.1
        refine ⟨HasType.iter hr_ty hstep_t hstep_cl, fun v hv => ?_⟩
        simp only [freeVarOccurrences, hstep_cl, List.append_nil] at hv
        obtain ⟨x, hx, hxu, rfl⟩ := ihr.2 v hv
        exact ⟨x, by simp [freeVarOccurrences, hx], hxu, rfl⟩
      · simp only [beq_false_of_ne hρ, Bool.false_eq_true, ↓reduceIte]
        have hs_ty : cleanTy (.lolli .diamond (.lolli ρ (.lolli τ τ))) =
            .lolli .diamond (.lolli (cleanTy ρ) (.lolli (cleanTy τ) (cleanTy τ))) := by
          simp [cleanTy, beq_false_of_ne hρ, beq_false_of_ne hτ']
        have hr_ty : HasType (cleanTerm r) (.list (cleanTy ρ)) := ihr.1
        refine ⟨HasType.iter hr_ty (hs_ty ▸ ihs.1) hs_closed, fun v hv => ?_⟩
        simp only [freeVarOccurrences, hs_closed, List.append_nil] at hv
        obtain ⟨x, hx, hxu, rfl⟩ := ihr.2 v hv
        exact ⟨x, by simp [freeVarOccurrences, hx], hxu, rfl⟩

/-! ## Part 3: Core axiom extraction soundness -/

private theorem cleanTerm_of_weaklyTyped_unit {r : Term} {ρ : Ty}
    (hw : WeaklyTyped r ρ) (hunit : cleanTy ρ = .unit) :
    cleanTerm r = .const .eps := by
  unfold cleanTerm
  rw [inferType_of_weaklyTyped hw]
  simp [hunit]

private theorem cleanTerm_var_eq (x : Var) :
    cleanTerm (.var x) =
      if cleanTy x.ty == .unit then .const .eps else .var (cleanVar x) := by
  conv_lhs => unfold cleanTerm
  rfl

private theorem cleanTerm_lam_eq {x : Var} {body : Term} {σ : Ty}
    (hw : WeaklyTyped (.lam x body) (.lolli x.ty σ)) :
    cleanTerm (.lam x body) =
      if cleanTy (.lolli x.ty σ) == .unit then .const .eps
      else if cleanTy x.ty == .unit then cleanTerm body
      else .lam (cleanVar x) (cleanTerm body) := by
  conv_lhs => unfold cleanTerm
  rw [inferType_of_weaklyTyped hw]

private theorem cleanTerm_app_eq {t s : Term} {ρ σ : Ty}
    (hwt : WeaklyTyped t (.lolli ρ σ)) (hws : WeaklyTyped s ρ) :
    cleanTerm (.app t s) =
      if cleanTy σ == .unit then .const .eps
      else if cleanTy ρ == .unit then cleanTerm t
      else .app (cleanTerm t) (cleanTerm s) := by
  conv_lhs => unfold cleanTerm
  rw [inferType_of_weaklyTyped (WeaklyTyped.app hwt hws)]
  dsimp only
  rw [inferType_of_weaklyTyped hws]

private theorem cleanTerm_iter_eq {t s : Term} {ρ τ : Ty}
    (hwt : WeaklyTyped t (.list ρ))
    (hws : WeaklyTyped s (.lolli .diamond (.lolli ρ (.lolli τ τ)))) :
    cleanTerm (.iter t s) =
      if cleanTy (.lolli τ τ) == .unit then .const .eps
      else .iter (cleanTerm t)
        (if cleanTy ρ == .unit then restoreUnitIteratorArg (cleanTerm s) else cleanTerm s) := by
  conv_lhs => unfold cleanTerm
  rw [inferType_of_weaklyTyped (WeaklyTyped.iter hwt hws)]
  dsimp only
  rw [inferType_of_weaklyTyped hwt]

private theorem extractAxiom_sound (c : CoreAxiom) (hc : c.IsValid) :
    WeaklyTyped (extractAxiom c) (tau c.formula) ∧
    freeVarOccurrences (extractAxiom c) = [] ∧
    HasType (cleanTerm (extractAxiom c)) (tauClean c.formula) ∧
    freeVarOccurrences (cleanTerm (extractAxiom c)) = [] := by
  have from_hasType : ∀ {t : Term} {ρ : Ty},
      HasType t ρ → freeVarOccurrences t = [] →
      WeaklyTyped t ρ ∧ freeVarOccurrences t = [] ∧
      HasType (cleanTerm t) (cleanTy ρ) ∧ freeVarOccurrences (cleanTerm t) = [] := by
    intro t ρ ht hcl
    obtain ⟨htc, hfvc⟩ := cleanTerm_of_hasType ht
    have hcl' : freeVarOccurrences (cleanTerm t) = [] := by
      cases h : freeVarOccurrences (cleanTerm t) with
      | nil => rfl
      | cons v _ =>
        obtain ⟨x, hx, _, _⟩ := hfvc v (by rw [h]; simp)
        rw [hcl] at hx; cases hx
    exact ⟨weaklyTyped_of_hasType ht, hcl, htc, hcl'⟩
  have from_harrop : ∀ {ρ : Ty}, cleanTy ρ = .unit →
      WeaklyTyped (dummyTerm ρ) ρ ∧ freeVarOccurrences (dummyTerm ρ) = [] ∧
      HasType (cleanTerm (dummyTerm ρ)) (cleanTy ρ) ∧
      freeVarOccurrences (cleanTerm (dummyTerm ρ)) = [] := by
    intro ρ hunit
    obtain ⟨hw, hcl⟩ := dummyTerm_props ρ
    have hct := cleanTerm_of_weaklyTyped_unit hw hunit
    rw [hct, hunit]
    exact ⟨hw, hcl hunit, HasType.const .eps, rfl⟩
  cases c with
  | ax3 A B C =>
    exact from_hasType (HasType.const (.prodIntro (tau A) (tau B) (tau C))) rfl
  | ax4_left A₀ A₁ =>
    exact from_hasType (HasType.const (.fst (tau A₀) (tau A₁))) rfl
  | ax4_right A₀ A₁ =>
    exact from_hasType (HasType.const (.snd (tau A₀) (tau A₁))) rfl
  | ax5 A B =>
    exact from_hasType (HasType.const (.tensorIntro (tau A) (tau B))) rfl
  | ax6 A B C =>
    exact from_hasType (HasType.const (.tensorElim (tau A) (tau B) (tau C))) rfl
  | ax7_left A₀ A₁ =>
    exact from_hasType (HasType.const (.inl (tau A₀) (tau A₁))) rfl
  | ax7_right A₀ A₁ =>
    exact from_hasType (HasType.const (.inr (tau A₀) (tau A₁))) rfl
  | ax8 A B C =>
    refine from_hasType ?_ (by simp [extractAxiom, freeVarOccurrences])
    refine HasType.lam ⟨0, .prod (.lolli (tau A) (tau C)) (.lolli (tau B) (tau C))⟩
      (HasType.lam ⟨1, .sum (tau A) (tau B)⟩ ?_)
    refine HasType.app (HasType.app (HasType.const (.sumElim (tau A) (tau B) (tau C)))
      (HasType.var ⟨1, .sum (tau A) (tau B)⟩) (disjFV_of_closed_left rfl))
      (HasType.var ⟨0, .prod (.lolli (tau A) (tau C)) (.lolli (tau B) (tau C))⟩) ?_
    intro v hv1 hv2
    simp [freeVarOccurrences] at hv1 hv2
    subst hv1; cases hv2
  | ax9 x A =>
    exact from_hasType (idTerm_hasType (tau A)).1 (idTerm_hasType (tau A)).2
  | ax10 x A B =>
    refine from_hasType ?_ (by simp [extractAxiom, freeVarOccurrences])
    refine HasType.lam ⟨0, tau A⟩ (HasType.lam ⟨1, .lolli (tau A) (tau B)⟩ ?_)
    refine HasType.app (HasType.var _) (HasType.var _) ?_
    intro v hv1 hv2
    simp [freeVarOccurrences] at hv1 hv2
    subst hv1; cases hv2
  | ax11 P rs =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.bot, Formula.eqForm, tau, cleanTy])
  | ax12_refl ρ r =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax12_symm ρ r s =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax12_trans ρ r s t =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax13 ρ r r' =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax14 ρ σ f g x y =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax15 P xs ys =>
    refine from_harrop ?_
    simp only [CoreAxiom.formula]
    rw [tau_eqChainImp]
    simp [tau, cleanTy]
  | ax16 ρ x y =>
    refine from_hasType ?_ (by simp [extractAxiom, Term.idTerm, freeVarOccurrences])
    exact HasType.lam ⟨1, .unit⟩ (idTerm_hasType ρ).1
  | ax17 x =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax18 ρ σ x f g =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax19 ρ σ z z' =>
    exact from_harrop (by simp [CoreAxiom.formula, Formula.eqForm, tau, cleanTy])
  | ax20_imp ρ σ x f =>
    exact from_hasType (idTerm_hasType (.lolli ρ σ)).1 (idTerm_hasType (.lolli ρ σ)).2
  | ax20_mpr ρ σ x f =>
    exact from_hasType (idTerm_hasType (.lolli ρ σ)).1 (idTerm_hasType (.lolli ρ σ)).2
  | ax21_imp ρ σ z =>
    exact from_hasType (idTerm_hasType (.prod ρ σ)).1 (idTerm_hasType (.prod ρ σ)).2
  | ax21_mpr ρ σ z =>
    exact from_hasType (idTerm_hasType (.prod ρ σ)).1 (idTerm_hasType (.prod ρ σ)).2
  | ax22 c =>
    exact from_hasType (HasType.const c) rfl
  | ax23 ρ σ x y z A =>
    simp only [extractAxiom, CoreAxiom.formula, tau, tauClean, tau_substFormula']
    refine from_hasType ?_ (by simp [freeVarOccurrences])
    refine HasType.lam ⟨0, .lolli ρ (.lolli σ (tau A))⟩ (HasType.lam ⟨1, .tensor ρ σ⟩ ?_)
    refine HasType.app (HasType.app (HasType.const (.tensorElim ρ σ (tau A)))
      (HasType.var ⟨1, .tensor ρ σ⟩) (disjFV_of_closed_left rfl))
      (HasType.var ⟨0, .lolli ρ (.lolli σ (tau A))⟩) ?_
    intro v hv1 hv2
    simp [freeVarOccurrences] at hv1 hv2
    subst hv1; cases hv2
  | ax24 ρ σ x y z A =>
    simp only [extractAxiom, CoreAxiom.formula, tau, tauClean, tau_substFormula']
    refine from_hasType ?_ (by simp [freeVarOccurrences])
    refine HasType.lam ⟨0, .prod (.lolli ρ (tau A)) (.lolli σ (tau A))⟩
      (HasType.lam ⟨1, .sum ρ σ⟩ ?_)
    refine HasType.app (HasType.app (HasType.const (.sumElim ρ σ (tau A)))
      (HasType.var ⟨1, .sum ρ σ⟩) (disjFV_of_closed_left rfl))
      (HasType.var ⟨0, .prod (.lolli ρ (tau A)) (.lolli σ (tau A))⟩) ?_
    intro v hv1 hv2
    simp [freeVarOccurrences] at hv1 hv2
    subst hv1; cases hv2
  | ax25 ρ x A =>
    have hharrop : tauClean A = .unit := hc.1.2
    refine from_harrop ?_
    simp only [CoreAxiom.formula, tau]
    exact (cleanTy_lolli_eq_unit_iff _ _).mpr hharrop

/-! ## Part 4: Context disjointness, free assumption variables, and weak typing -/

private theorem derives_disjointCtx {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) : DisjointProofCtx Δ Γ := by
  induction hd with
  | assumption _ _ _ _ hdisj _ _ => exact hdisj
  | axiomRule _ _ _ hdisj _ _ => exact hdisj
  | impIntro hunion _ ih =>
    intro u hu v hv
    exact ih u hu v ((hunion.2.2 v).mpr (Or.inl hv))
  | impElim hunion _ _ ih1 ih2 =>
    intro u hu v hv
    cases (hunion.2.2 v).mp hv with
    | inl h1 => exact ih1 u hu v h1
    | inr h2 => exact ih2 u hu v h2
  | allIntro _ _ _ ih => exact ih
  | allElim _ _ _ ih => exact ih
  | passification hunΓ hunΔ _ _ ih =>
    intro x hx y hy
    cases (hunΔ.2.2 x).mp hx with
    | inl hΔ => exact ih x hΔ y ((hunΓ.2.2 y).mpr (Or.inr hy))
    | inr hu =>
      simp only [List.mem_singleton] at hu
      subst hu
      exact hunΓ.1 x (by simp) y hy
  | contraction _ _ hunΔ _ _ ih =>
    intro x hx y hy
    exact ih x ((hunΔ.2.2 x).mpr (Or.inr hx)) y hy
  | @listInd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihN _ => exact ihN

private def freeAssumpVars : ProofTerm → List AssumpVar
  | .assump w => [w]
  | .ax _ => []
  | .lamAssump w body => (freeAssumpVars body).filter (· != w)
  | .lamTerm _ body => freeAssumpVars body
  | .appProof M₁ M₂ => freeAssumpVars M₁ ++ freeAssumpVars M₂
  | .appTerm M₁ _ => freeAssumpVars M₁
  | .ind N M₁ => freeAssumpVars N ++ freeAssumpVars M₁

private theorem freeAssumpVars_subst (M : ProofTerm) (u v : AssumpVar) :
    ∀ w ∈ freeAssumpVars (substAssumpProof M u v),
      (w ∈ freeAssumpVars M ∧ w ≠ u) ∨ w = v := by
  induction M with
  | assump z =>
    intro w hw
    simp only [substAssumpProof] at hw
    by_cases hzu : z = u
    · simp only [hzu, beq_self_eq_true, ↓reduceIte, freeAssumpVars, List.mem_singleton] at hw
      exact Or.inr hw
    · simp only [beq_false_of_ne hzu, Bool.false_eq_true, ↓reduceIte, freeAssumpVars,
        List.mem_singleton] at hw
      subst hw
      exact Or.inl ⟨by simp [freeAssumpVars], hzu⟩
  | ax _ => intro w hw; cases hw
  | lamAssump z body ih =>
    intro w hw
    simp only [substAssumpProof] at hw
    by_cases hzu : z = u
    · simp only [hzu, beq_self_eq_true, ↓reduceIte, freeAssumpVars, List.mem_filter,
        bne_iff_ne, ne_eq] at hw
      exact Or.inl ⟨by simp [freeAssumpVars, hzu, hw.1, hw.2], hw.2⟩
    · simp only [beq_false_of_ne hzu, Bool.false_eq_true, ↓reduceIte, freeAssumpVars,
        List.mem_filter, bne_iff_ne, ne_eq] at hw
      cases ih w hw.1 with
      | inl h => exact Or.inl ⟨by simp [freeAssumpVars, h.1, hw.2], h.2⟩
      | inr h => exact Or.inr h
  | lamTerm _ body ih => exact ih
  | appProof M₁ M₂ ih1 ih2 =>
    intro w hw
    simp only [substAssumpProof, freeAssumpVars, List.mem_append] at hw ⊢
    cases hw with
    | inl h1 =>
      cases ih1 w h1 with
      | inl h => exact Or.inl ⟨Or.inl h.1, h.2⟩
      | inr h => exact Or.inr h
    | inr h2 =>
      cases ih2 w h2 with
      | inl h => exact Or.inl ⟨Or.inr h.1, h.2⟩
      | inr h => exact Or.inr h
  | appTerm M₁ _ ih => exact ih
  | ind N M₁ ihN ihM =>
    intro w hw
    simp only [substAssumpProof, freeAssumpVars, List.mem_append] at hw ⊢
    cases hw with
    | inl h1 =>
      cases ihN w h1 with
      | inl h => exact Or.inl ⟨Or.inl h.1, h.2⟩
      | inr h => exact Or.inr h
    | inr h2 =>
      cases ihM w h2 with
      | inl h => exact Or.inl ⟨Or.inr h.1, h.2⟩
      | inr h => exact Or.inr h

private theorem derives_freeAssumpVars {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) :
    ∀ w ∈ freeAssumpVars M, w ∈ Δ ∨ w ∈ Γ := by
  induction hd with
  | assumption Δ Γ Γ' u _ hunion _ =>
    intro w hw
    simp only [freeAssumpVars, List.mem_singleton] at hw
    subst hw
    exact Or.inr ((hunion.2.2 w).mpr (Or.inr (by simp)))
  | axiomRule _ _ _ _ _ _ =>
    intro w hw; cases hw
  | @impIntro Δ Γ Γ' u M B hunion _ ih =>
    intro w hw
    simp only [freeAssumpVars, List.mem_filter, bne_iff_ne, ne_eq] at hw
    cases ih w hw.1 with
    | inl hΔ => exact Or.inl hΔ
    | inr hΓ' =>
      cases (hunion.2.2 w).mp hΓ' with
      | inl hΓ => exact Or.inr hΓ
      | inr hu =>
        simp only [List.mem_singleton] at hu
        exact absurd hu hw.2
  | impElim hunion _ _ ih1 ih2 =>
    intro w hw
    simp only [freeAssumpVars, List.mem_append] at hw
    cases hw with
    | inl h1 =>
      cases ih1 w h1 with
      | inl hΔ => exact Or.inl hΔ
      | inr hΓ1 => exact Or.inr ((hunion.2.2 w).mpr (Or.inl hΓ1))
    | inr h2 =>
      cases ih2 w h2 with
      | inl hΔ => exact Or.inl hΔ
      | inr hΓ2 => exact Or.inr ((hunion.2.2 w).mpr (Or.inr hΓ2))
  | allIntro _ _ _ ih => exact ih
  | allElim _ _ _ ih => exact ih
  | passification hunΓ hunΔ _ _ ih =>
    intro w hw
    cases ih w hw with
    | inl hΔ => exact Or.inl ((hunΔ.2.2 w).mpr (Or.inl hΔ))
    | inr hΓ' =>
      cases (hunΓ.2.2 w).mp hΓ' with
      | inl hu => exact Or.inl ((hunΔ.2.2 w).mpr (Or.inr hu))
      | inr hΓ => exact Or.inr hΓ
  | @contraction Δ Δ' Γ Γ' u v M B _ _ hunΔ hunΓ _ ih =>
    intro w hw
    cases freeAssumpVars_subst M u v w hw with
    | inl h =>
      cases ih w h.1 with
      | inl hΔ' =>
        cases (hunΔ.2.2 w).mp hΔ' with
        | inl hu =>
          simp only [List.mem_singleton] at hu
          exact absurd hu h.2
        | inr hΔ => exact Or.inl hΔ
      | inr hΓ' => exact Or.inr hΓ'
    | inr hv =>
      subst hv
      exact Or.inr ((hunΓ.2.2 w).mpr (Or.inl (by simp)))
  | @listInd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihN ihM =>
    intro w hw
    simp only [freeAssumpVars, List.mem_append] at hw
    cases hw with
    | inl h1 => exact ihN w h1
    | inr h2 =>
      cases ihM w h2 with
      | inl hΔ => exact Or.inl hΔ
      | inr hnil => cases hnil

private def AllAxiomsValid : ProofTerm → Prop
  | .assump _ => True
  | .ax c => c.IsValid
  | .lamAssump _ body => AllAxiomsValid body
  | .lamTerm _ body => AllAxiomsValid body
  | .appProof M₁ M₂ => AllAxiomsValid M₁ ∧ AllAxiomsValid M₂
  | .appTerm M₁ _ => AllAxiomsValid M₁
  | .ind N M₁ => AllAxiomsValid N ∧ AllAxiomsValid M₁

private theorem allAxiomsValid_subst (M : ProofTerm) (u v : AssumpVar) (hv : AllAxiomsValid M) :
    AllAxiomsValid (substAssumpProof M u v) := by
  induction M with
  | assump z =>
    simp only [substAssumpProof]; split <;> trivial
  | ax _ => exact hv
  | lamAssump z body ih =>
    simp only [substAssumpProof]; split
    · exact hv
    · exact ih hv
  | lamTerm _ _ ih => exact ih hv
  | appProof _ _ ih1 ih2 => exact ⟨ih1 hv.1, ih2 hv.2⟩
  | appTerm _ _ ih => exact ih hv
  | ind _ _ ih1 ih2 => exact ⟨ih1 hv.1, ih2 hv.2⟩

private theorem derives_allAxiomsValid {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) : AllAxiomsValid M := by
  induction hd with
  | assumption _ _ _ _ _ _ _ => trivial
  | axiomRule _ _ _ _ _ hval => exact hval
  | impIntro _ _ ih => exact ih
  | impElim _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | allIntro _ _ _ ih => exact ih
  | allElim _ _ _ ih => exact ih
  | passification _ _ _ _ ih => exact ih
  | contraction _ _ _ _ _ ih => exact allAxiomsValid_subst _ _ _ ih
  | @listInd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihN ihM => exact ⟨ihN, ihM⟩

private theorem extractProof_fv_in_freeAssumpVars_of_valid {M : ProofTerm} (hv : AllAxiomsValid M) :
    ∀ x ∈ freeVarOccurrences (extractProof M), ∃ w ∈ freeAssumpVars M, x = assumpRealizerVar w := by
  induction M with
  | assump w =>
    intro x hx
    simp only [extractProof, freeVarOccurrences, List.mem_singleton] at hx
    exact ⟨w, by simp [freeAssumpVars], hx⟩
  | ax c =>
    intro x hx
    simp only [extractProof] at hx
    rw [(extractAxiom_sound c hv).2.1] at hx
    cases hx
  | lamAssump w body ih =>
    intro x hx
    simp only [extractProof, freeVarOccurrences, List.mem_filter, bne_iff_ne, ne_eq] at hx
    obtain ⟨z, hz, rfl⟩ := ih hv x hx.1
    have hzw : z ≠ w := fun heq => hx.2 (congrArg assumpRealizerVar heq)
    exact ⟨z, by simp [freeAssumpVars, hz, hzw], rfl⟩
  | lamTerm _ _ ih => exact ih hv
  | appProof M₁ M₂ ih1 ih2 =>
    intro x hx
    simp only [extractProof, freeVarOccurrences, List.mem_append] at hx
    cases hx with
    | inl h1 =>
      obtain ⟨z, hz, rfl⟩ := ih1 hv.1 x h1
      exact ⟨z, by simp [freeAssumpVars, hz], rfl⟩
    | inr h2 =>
      obtain ⟨z, hz, rfl⟩ := ih2 hv.2 x h2
      exact ⟨z, by simp [freeAssumpVars, hz], rfl⟩
  | appTerm _ _ ih => exact ih hv
  | ind N M₁ ihN ihM =>
    intro x hx
    simp only [extractProof, freeVarOccurrences, List.mem_append] at hx
    cases hx with
    | inl h1 =>
      obtain ⟨z, hz, rfl⟩ := ihN hv.1 x h1
      exact ⟨z, by simp [freeAssumpVars, hz], rfl⟩
    | inr h2 =>
      obtain ⟨z, hz, rfl⟩ := ihM hv.2 x h2
      exact ⟨z, by simp [freeAssumpVars, hz], rfl⟩

private theorem extractProof_fv_in_freeAssumpVars {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) :
    ∀ x ∈ freeVarOccurrences (extractProof M), ∃ w ∈ freeAssumpVars M, x = assumpRealizerVar w :=
  extractProof_fv_in_freeAssumpVars_of_valid (derives_allAxiomsValid hd)

/-! ## Part 5: `mapAssumpProof`, weak typing, and `extractCleaned` invariance -/

private def mapAssumpProof (σ : AssumpVar → AssumpVar) : ProofTerm → ProofTerm
  | .assump w => .assump (σ w)
  | .ax c => .ax c
  | .lamAssump w body => .lamAssump w (mapAssumpProof (fun z => if z == w then w else σ z) body)
  | .lamTerm x body => .lamTerm x (mapAssumpProof σ body)
  | .appProof M₁ M₂ => .appProof (mapAssumpProof σ M₁) (mapAssumpProof σ M₂)
  | .appTerm M₁ r => .appTerm (mapAssumpProof σ M₁) r
  | .ind N M₁ => .ind (mapAssumpProof σ N) (mapAssumpProof σ M₁)

private theorem substAssumpProof_eq_map (M : ProofTerm) (u v : AssumpVar) :
    substAssumpProof M u v = mapAssumpProof (fun z => if z == u then v else z) M := by
  have hgen : ∀ (M : ProofTerm) (σ : AssumpVar → AssumpVar),
      (∀ z, σ z = if z == u then v else z) →
      substAssumpProof M u v = mapAssumpProof σ M := by
    intro M
    induction M with
    | assump w =>
      intro σ hσ
      simp only [substAssumpProof, mapAssumpProof, hσ]
      by_cases hwu : w = u <;> simp [hwu]
    | ax _ => intro _ _; rfl
    | lamAssump w body ih =>
      intro σ hσ
      simp only [substAssumpProof, mapAssumpProof]
      by_cases hwu : w = u
      · simp only [hwu, beq_self_eq_true, ↓reduceIte]
        -- On `body`, `fun z => if z == u then u else σ z` is identity!
        have hid : ∀ N : ProofTerm, mapAssumpProof (fun z => z) N = N := by
          intro N
          induction N with
          | assump _ => rfl
          | ax _ => rfl
          | lamAssump z b ihb =>
            simp only [mapAssumpProof]
            have hf : (fun y => if y == z then z else y) = (fun y => y) := by
              funext y; by_cases h : y = z <;> simp [h]
            rw [hf, ihb]
          | lamTerm _ b ihb => simp [mapAssumpProof, ihb]
          | appProof a b iha ihb => simp [mapAssumpProof, iha, ihb]
          | appTerm a _ iha => simp [mapAssumpProof, iha]
          | ind a b iha ihb => simp [mapAssumpProof, iha, ihb]
        have hf : (fun z => if z == u then u else σ z) = (fun z => z) := by
          funext z; rw [hσ]; by_cases h : z = u <;> simp [h]
        rw [hf, hid]
      · simp only [beq_false_of_ne hwu, Bool.false_eq_true, ↓reduceIte]
        congr 1
        refine ih _ fun z => ?_
        rw [hσ]
        by_cases hzw : z = w
        · subst hzw; simp [beq_false_of_ne hwu]
        · simp [beq_false_of_ne hzw]
    | lamTerm x body ih => intro σ hσ; exact congrArg (ProofTerm.lamTerm x) (ih σ hσ)
    | appProof a b iha ihb => intro σ hσ; exact congrArg₂ ProofTerm.appProof (iha σ hσ) (ihb σ hσ)
    | appTerm a r iha => intro σ hσ; exact congrArg (fun t => ProofTerm.appTerm t r) (iha σ hσ)
    | ind a b iha ihb => intro σ hσ; exact congrArg₂ ProofTerm.ind (iha σ hσ) (ihb σ hσ)
  exact hgen M _ fun _ => rfl

private theorem mapAssumpProof_substAssumpProof (M : ProofTerm) (u₀ v₀ : AssumpVar)
    (hnb : v₀ ∉ boundAssumpVars M) (σ : AssumpVar → AssumpVar) (hσv : σ v₀ = v₀) :
    mapAssumpProof σ (substAssumpProof M u₀ v₀) =
    mapAssumpProof (fun z => if z == u₀ then v₀ else σ z) M := by
  induction M generalizing σ with
  | assump w =>
    simp only [substAssumpProof]
    by_cases hwu : w = u₀
    · simp [hwu, mapAssumpProof, hσv]
    · simp [beq_false_of_ne hwu, mapAssumpProof]
  | ax _ => rfl
  | lamAssump w body ih =>
    simp only [boundAssumpVars, List.mem_cons, not_or] at hnb
    obtain ⟨hvw, hnb_body⟩ := hnb
    have hσ'v : (if v₀ == w then w else σ v₀) = v₀ := by
      simp [beq_false_of_ne hvw, hσv]
    simp only [substAssumpProof, mapAssumpProof]
    by_cases hwu : w = u₀
    · simp only [hwu, beq_self_eq_true, ↓reduceIte, mapAssumpProof]
      congr 1
      have hf : (fun z => if z == u₀ then u₀ else σ z) =
          (fun z => if z == u₀ then u₀ else if z == u₀ then v₀ else σ z) := by
        funext z; by_cases h : z = u₀ <;> simp [h]
      rw [hf]
    · simp only [beq_false_of_ne hwu, Bool.false_eq_true, ↓reduceIte, mapAssumpProof]
      congr 1
      rw [ih hnb_body (fun z => if z == w then w else σ z) hσ'v]
      have hf : (fun z => if z == u₀ then v₀ else if z == w then w else σ z) =
          (fun z => if z == w then w else if z == u₀ then v₀ else σ z) := by
        funext z
        by_cases hzw : z = w
        · subst hzw; simp [beq_false_of_ne hwu]
        · by_cases hzu : z = u₀
          · subst hzu; simp [beq_false_of_ne hzw]
          · simp [beq_false_of_ne hzw, beq_false_of_ne hzu]
      rw [hf]
  | lamTerm x body ih => exact congrArg (ProofTerm.lamTerm x) (ih hnb σ hσv)
  | appProof a b iha ihb =>
    simp only [boundAssumpVars, List.mem_append, not_or] at hnb
    exact congrArg₂ ProofTerm.appProof (iha hnb.1 σ hσv) (ihb hnb.2 σ hσv)
  | appTerm a r iha => exact congrArg (fun t => ProofTerm.appTerm t r) (iha hnb σ hσv)
  | ind a b iha ihb =>
    simp only [boundAssumpVars, List.mem_append, not_or] at hnb
    exact congrArg₂ ProofTerm.ind (iha hnb.1 σ hσv) (ihb hnb.2 σ hσv)

private theorem weaklyTyped_mapAssumpProof {M : ProofTerm} {ρ : Ty}
    (hw : WeaklyTyped (extractProof M) ρ)
    (σ : AssumpVar → AssumpVar) (hσ : ∀ w, (σ w).formula = w.formula) :
    WeaklyTyped (extractProof (mapAssumpProof σ M)) ρ := by
  induction M generalizing ρ σ with
  | assump w =>
    cases hw
    simp only [mapAssumpProof, extractProof, assumpRealizerVar]
    rw [← hσ w]
    exact WeaklyTyped.var (assumpRealizerVar (σ w))
  | ax _ => exact hw
  | lamAssump w body ih =>
    cases hw with
    | lam _ hbody =>
      refine WeaklyTyped.lam (assumpRealizerVar w) (ih hbody _ fun z => ?_)
      by_cases hzw : z = w <;> simp [hzw, hσ]
  | lamTerm _ body ih => exact ih hw σ hσ
  | appProof a b iha ihb =>
    cases hw with
    | app ha hb => exact WeaklyTyped.app (iha ha σ hσ) (ihb hb σ hσ)
  | appTerm a _ iha => exact iha hw σ hσ
  | ind a b iha ihb =>
    cases hw with
    | iter ha hb => exact WeaklyTyped.iter (iha ha σ hσ) (ihb hb σ hσ)

private theorem derives_weaklyTyped {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) :
    WeaklyTyped (extractProof M) (tau A) := by
  induction hd with
  | assumption _ _ _ u _ _ _ => exact WeaklyTyped.var (assumpRealizerVar u)
  | axiomRule _ _ c _ _ hval => exact (extractAxiom_sound c hval).1
  | impIntro _ _ ih => exact WeaklyTyped.lam _ ih
  | impElim _ _ _ ih1 ih2 => exact WeaklyTyped.app ih1 ih2
  | allIntro _ _ _ ih => exact ih
  | allElim r _ _ ih =>
    simp only [extractProof, tau_substFormula']
    exact ih
  | passification _ _ _ _ ih => exact ih
  | @contraction _ _ _ _ u v M B huv _ _ _ _ ih =>
    rw [substAssumpProof_eq_map]
    refine weaklyTyped_mapAssumpProof ih _ fun z => ?_
    by_cases hzu : z = u
    · subst hzu; simp [huv]
    · simp [beq_false_of_ne hzu]
  | listInd τ t p x l A _ _ _ _ _ _ _ _ _ _ _ ihN ihM =>
    simp only [extractProof, tau, indStepFormula, tau_substFormula'] at ihN ihM ⊢
    exact WeaklyTyped.iter ihN ihM

private theorem extractCleaned_mapAssumpProof {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) :
    ∀ (σ : AssumpVar → AssumpVar),
      (∀ w, (σ w).formula = w.formula) →
      (∀ w ∈ Γ, σ w = w) →
      extractCleaned (mapAssumpProof σ M) = extractCleaned M := by
  induction hd with
  | @assumption Δ Γ Γ' u _ hunion _ =>
    intro σ _ hfix
    have hu : u ∈ Γ' := (hunion.2.2 u).mpr (Or.inr (by simp))
    simp [mapAssumpProof, hfix u hu]
  | axiomRule _ _ _ _ _ _ =>
    intro _ _ _; rfl
  | @impIntro Δ Γ Γ' u M B hunion hdM ih =>
    intro σ hty hfix
    have hwM : WeaklyTyped (extractProof M) (tau B) := derives_weaklyTyped hdM
    have hw1 : WeaklyTyped (.lam (assumpRealizerVar u) (extractProof M))
        (.lolli (assumpRealizerVar u).ty (tau B)) := WeaklyTyped.lam _ hwM
    have hσ' : ∀ z, ((fun z => if z == u then u else σ z) z).formula = z.formula := by
      intro z; by_cases h : z = u
      · subst h; simp
      · simp [beq_false_of_ne h, hty]
    have hw2 : WeaklyTyped (.lam (assumpRealizerVar u)
        (extractProof (mapAssumpProof (fun z => if z == u then u else σ z) M)))
        (.lolli (assumpRealizerVar u).ty (tau B)) :=
      WeaklyTyped.lam _ (weaklyTyped_mapAssumpProof hwM _ hσ')
    have hsub : extractCleaned (mapAssumpProof (fun z => if z == u then u else σ z) M) =
        extractCleaned M := by
      refine ih _ hσ' (fun w hw => ?_)
      cases (hunion.2.2 w).mp hw with
      | inl hΓ =>
        by_cases hwu : w = u
        · subst hwu; simp
        · simp [beq_false_of_ne hwu, hfix w hΓ]
      | inr hu => simp only [List.mem_singleton] at hu; subst hu; simp
    simp only [extractCleaned, mapAssumpProof, extractProof] at hsub ⊢
    rw [cleanTerm_lam_eq hw1, cleanTerm_lam_eq hw2, hsub]
  | @impElim Δ Γ₁ Γ₂ Γ M N A B hunion hdM hdN ihM ihN =>
    intro σ hty hfix
    have hwM : WeaklyTyped (extractProof M) (.lolli (tau A) (tau B)) := derives_weaklyTyped hdM
    have hwN : WeaklyTyped (extractProof N) (tau A) := derives_weaklyTyped hdN
    have hwM2 : WeaklyTyped (extractProof (mapAssumpProof σ M)) (.lolli (tau A) (tau B)) :=
      weaklyTyped_mapAssumpProof hwM σ hty
    have hwN2 : WeaklyTyped (extractProof (mapAssumpProof σ N)) (tau A) :=
      weaklyTyped_mapAssumpProof hwN σ hty
    have hfix1 : ∀ w ∈ Γ₁, σ w = w := fun w hw => hfix w ((hunion.2.2 w).mpr (Or.inl hw))
    have hfix2 : ∀ w ∈ Γ₂, σ w = w := fun w hw => hfix w ((hunion.2.2 w).mpr (Or.inr hw))
    have hM := ihM σ hty hfix1
    have hN := ihN σ hty hfix2
    simp only [extractCleaned, mapAssumpProof, extractProof] at hM hN ⊢
    rw [cleanTerm_app_eq hwM hwN, cleanTerm_app_eq hwM2 hwN2, hM, hN]
  | allIntro _ _ _ ih =>
    intro σ hty hfix
    exact ih σ hty hfix
  | allElim _ _ _ ih =>
    intro σ hty hfix
    exact ih σ hty hfix
  | @passification Δ Δ' Γ Γ' u M A _ _ hharrop hdM _ =>
    intro σ hty _
    have hw1 : WeaklyTyped (extractProof M) (tau A) := derives_weaklyTyped hdM
    have hw2 : WeaklyTyped (extractProof (mapAssumpProof σ M)) (tau A) :=
      weaklyTyped_mapAssumpProof hw1 σ hty
    simp only [extractCleaned]
    rw [cleanTerm_of_weaklyTyped_unit hw1 hharrop, cleanTerm_of_weaklyTyped_unit hw2 hharrop]
  | @contraction Δ Δ' Γ Γ' u v M B huv hnb hunΔ hunΓ hdM ih =>
    intro σ hty hfix
    have hv_in : v ∈ Γ' := (hunΓ.2.2 v).mpr (Or.inl (by simp))
    have hσv : σ v = v := hfix v hv_in
    have hdisj : DisjointProofCtx Δ' Γ' := derives_disjointCtx hdM
    have hu_in : u ∈ Δ' := (hunΔ.2.2 u).mpr (Or.inl (by simp))
    rw [mapAssumpProof_substAssumpProof M u v hnb σ hσv, substAssumpProof_eq_map M u v]
    have h1 := ih (fun z => if z == u then v else σ z)
      (fun z => by
        by_cases h : z = u
        · subst h; simp [huv.symm]
        · simp [beq_false_of_ne h, hty])
      (fun w hw => by
        have hwu : w ≠ u := fun heq => hdisj u hu_in w hw (congrArg AssumpVar.id heq.symm)
        simp [beq_false_of_ne hwu, hfix w hw])
    have h2 := ih (fun z => if z == u then v else z)
      (fun z => by
        by_cases h : z = u
        · subst h; simp [huv.symm]
        · simp [beq_false_of_ne h])
      (fun w hw => by
        have hwu : w ≠ u := fun heq => hdisj u hu_in w hw (congrArg AssumpVar.id heq.symm)
        simp [beq_false_of_ne hwu])
    rw [h1, h2]
  | @listInd Δ Γ N M τ t p x l A _ _ _ _ _ _ _ _ _ hdN hdM ihN ihM =>
    intro σ hty hfix
    have hwN : WeaklyTyped (extractProof N) (.list τ) := derives_weaklyTyped hdN
    have hwM : WeaklyTyped (extractProof M) (.lolli .diamond (.lolli τ (.lolli (tau A) (tau A)))) := by
      simpa [indStepFormula, tau, tau_substFormula'] using derives_weaklyTyped hdM
    have hwN2 : WeaklyTyped (extractProof (mapAssumpProof σ N)) (.list τ) :=
      weaklyTyped_mapAssumpProof hwN σ hty
    have hwM2 : WeaklyTyped (extractProof (mapAssumpProof σ M))
        (.lolli .diamond (.lolli τ (.lolli (tau A) (tau A)))) :=
      weaklyTyped_mapAssumpProof hwM σ hty
    have hN := ihN σ hty hfix
    have hM := ihM σ hty (fun _ h => by cases h)
    simp only [extractCleaned, mapAssumpProof, extractProof] at hN hM ⊢
    rw [cleanTerm_iter_eq hwN hwM, cleanTerm_iter_eq hwN2 hwM2, hN, hM]

/-! ## Part 6: Main induction for `extractCleaned` typing and active-context FVs -/

private theorem mem_extractCleanCtx_iff {Γ : ProofContext} {v : Var} :
    v ∈ extractCleanCtx Γ ↔
      ∃ u ∈ Γ, tauClean u.formula ≠ .unit ∧ v = cleanVar (assumpRealizerVar u) := by
  simp only [extractCleanCtx, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
    exact ⟨u, hu, hne, rfl⟩
  · rintro ⟨u, hu, hne, rfl⟩
    exact ⟨u, ⟨hu, hne⟩, rfl⟩

private theorem derives_cleaned_sound {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) :
    HasType (extractCleaned M) (tauClean A) ∧
    (∀ v ∈ freeVarOccurrences (extractCleaned M), v ∈ extractCleanCtx Γ) := by
  induction hd with
  | @assumption Δ Γ Γ' u _ hunion _ =>
    have hu : u ∈ Γ' := (hunion.2.2 u).mpr (Or.inr (by simp))
    simp only [extractCleaned, extractProof, tauClean]
    rw [cleanTerm_var_eq]
    simp only [assumpRealizerVar]
    by_cases hunit : cleanTy (tau u.formula) = .unit
    · simp only [hunit, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · simp only [beq_false_of_ne hunit, Bool.false_eq_true, ↓reduceIte]
      refine ⟨HasType.var (cleanVar (assumpRealizerVar u)), fun v hv => ?_⟩
      simp only [freeVarOccurrences, List.mem_singleton] at hv
      exact mem_extractCleanCtx_iff.mpr ⟨u, hu, hunit, hv⟩
  | axiomRule _ _ c _ _ hval =>
    obtain ⟨_, _, htc, hfvc⟩ := extractAxiom_sound c hval
    simp only [extractCleaned, extractProof]
    exact ⟨htc, fun v hv => by rw [hfvc] at hv; cases hv⟩
  | @impIntro Δ Γ Γ' u M B hunion hdM ih =>
    have hwM : WeaklyTyped (extractProof M) (tau B) := derives_weaklyTyped hdM
    have hw : WeaklyTyped (.lam (assumpRealizerVar u) (extractProof M))
        (.lolli (assumpRealizerVar u).ty (tau B)) := WeaklyTyped.lam _ hwM
    simp only [extractCleaned, extractProof, tauClean]
    rw [cleanTerm_lam_eq hw]
    simp only [assumpRealizerVar, tau]
    by_cases hunit : cleanTy (.lolli (tau u.formula) (tau B)) = .unit
    · simp only [hunit, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · have hB : cleanTy (tau B) ≠ .unit := fun h => hunit ((cleanTy_lolli_eq_unit_iff _ _).mpr h)
      simp only [beq_false_of_ne hunit, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : cleanTy (tau u.formula) = .unit
      · simp only [hu, beq_self_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli (tau u.formula) (tau B)) = tauClean B := by
          simp [cleanTy, hu, beq_false_of_ne hB, tauClean]
        rw [hty]
        refine ⟨ih.1, fun v hv => ?_⟩
        obtain ⟨w, hwΓ', hwu, rfl⟩ := mem_extractCleanCtx_iff.mp (ih.2 v hv)
        cases (hunion.2.2 w).mp hwΓ' with
        | inl hΓ => exact mem_extractCleanCtx_iff.mpr ⟨w, hΓ, hwu, rfl⟩
        | inr hwu' =>
          simp only [List.mem_singleton] at hwu'
          subst hwu'
          exact absurd hu hwu
      · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
        have hty : cleanTy (.lolli (tau u.formula) (tau B)) = .lolli (tauClean u.formula) (tauClean B) := by
          simp [cleanTy, beq_false_of_ne hu, beq_false_of_ne hB, tauClean]
        rw [hty]
        refine ⟨HasType.lam (cleanVar (assumpRealizerVar u)) ih.1, fun v hv => ?_⟩
        simp only [freeVarOccurrences, List.mem_filter, bne_iff_ne, ne_eq] at hv
        obtain ⟨w, hwΓ', hwu, rfl⟩ := mem_extractCleanCtx_iff.mp (ih.2 v hv.1)
        cases (hunion.2.2 w).mp hwΓ' with
        | inl hΓ => exact mem_extractCleanCtx_iff.mpr ⟨w, hΓ, hwu, rfl⟩
        | inr hwu' =>
          simp only [List.mem_singleton] at hwu'
          subst hwu'
          exact absurd rfl hv.2
  | @impElim Δ Γ₁ Γ₂ Γ M N A B hunion hdM hdN ihM ihN =>
    have hwM : WeaklyTyped (extractProof M) (.lolli (tau A) (tau B)) := derives_weaklyTyped hdM
    have hwN : WeaklyTyped (extractProof N) (tau A) := derives_weaklyTyped hdN
    simp only [extractCleaned, extractProof, tauClean]
    rw [cleanTerm_app_eq hwM hwN]
    by_cases hB : cleanTy (tau B) = .unit
    · simp only [hB, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · simp only [beq_false_of_ne hB, Bool.false_eq_true, ↓reduceIte]
      by_cases hA : cleanTy (tau A) = .unit
      · simp only [hA, beq_self_eq_true, ↓reduceIte]
        have hty : tauClean (.imp A B) = cleanTy (tau B) := by
          simp [tauClean, tau, cleanTy, hA, beq_false_of_ne hB]
        refine ⟨hty ▸ ihM.1, fun v hv => ?_⟩
        obtain ⟨w, hw1, hwu, rfl⟩ := mem_extractCleanCtx_iff.mp (ihM.2 v hv)
        exact mem_extractCleanCtx_iff.mpr ⟨w, (hunion.2.2 w).mpr (Or.inl hw1), hwu, rfl⟩
      · simp only [beq_false_of_ne hA, Bool.false_eq_true, ↓reduceIte]
        have hty : tauClean (.imp A B) = .lolli (tauClean A) (cleanTy (tau B)) := by
          simp [tauClean, tau, cleanTy, beq_false_of_ne hA, beq_false_of_ne hB]
        have hdisj : DisjointFV (extractCleaned M) (extractCleaned N) := by
          intro v hv1 hv2
          obtain ⟨w1, hw1, _, rfl⟩ := mem_extractCleanCtx_iff.mp (ihM.2 v hv1)
          obtain ⟨w2, hw2, _, heq⟩ := mem_extractCleanCtx_iff.mp (ihN.2 _ hv2)
          have hrv : assumpRealizerVar w1 = assumpRealizerVar w2 := cleanVar_injective heq
          have hid : w1.id = w2.id := by
            have := congrArg Var.id hrv
            simp only [assumpRealizerVar] at this
            omega
          exact hunion.1 w1 hw1 w2 hw2 hid
        refine ⟨HasType.app (hty ▸ ihM.1) ihN.1 hdisj, fun v hv => ?_⟩
        simp only [freeVarOccurrences, List.mem_append] at hv
        cases hv with
        | inl h1 =>
          obtain ⟨w, hw1, hwu, rfl⟩ := mem_extractCleanCtx_iff.mp (ihM.2 v h1)
          exact mem_extractCleanCtx_iff.mpr ⟨w, (hunion.2.2 w).mpr (Or.inl hw1), hwu, rfl⟩
        | inr h2 =>
          obtain ⟨w, hw2, hwu, rfl⟩ := mem_extractCleanCtx_iff.mp (ihN.2 v h2)
          exact mem_extractCleanCtx_iff.mpr ⟨w, (hunion.2.2 w).mpr (Or.inr hw2), hwu, rfl⟩
  | allIntro _ _ _ ih => exact ih
  | allElim _ _ _ ih =>
    simp only [extractCleaned, extractProof, tauClean, tau_substFormula']
    exact ih
  | @passification _ _ _ _ _ M A _ _ hharrop hdM _ =>
    have hw : WeaklyTyped (extractProof M) (tau A) := derives_weaklyTyped hdM
    have hct := cleanTerm_of_weaklyTyped_unit hw hharrop
    have htc : tauClean A = .unit := hharrop
    simp only [extractCleaned, hct, htc]
    exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
  | @contraction Δ Δ' Γ Γ' u v M B huv _ hunΔ hunΓ hdM ih =>
    have hdisj : DisjointProofCtx Δ' Γ' := derives_disjointCtx hdM
    have hu_in : u ∈ Δ' := (hunΔ.2.2 u).mpr (Or.inl (by simp))
    have heq : extractCleaned (substAssumpProof M u v) = extractCleaned M := by
      rw [substAssumpProof_eq_map]
      refine extractCleaned_mapAssumpProof hdM (fun z => if z == u then v else z)
        (fun z => by
          by_cases h : z = u
          · subst h; simp [huv.symm]
          · simp [beq_false_of_ne h])
        (fun w hw => by
          have hwu : w ≠ u := fun heq => hdisj u hu_in w hw (congrArg AssumpVar.id heq.symm)
          simp [beq_false_of_ne hwu])
    rw [heq]
    exact ih
  | @listInd Δ Γ N M τ t p x l A _ _ _ _ _ _ _ _ _ hdN hdM ihN ihM =>
    have hwN : WeaklyTyped (extractProof N) (.list τ) := derives_weaklyTyped hdN
    have hwM : WeaklyTyped (extractProof M) (.lolli .diamond (.lolli τ (.lolli (tau A) (tau A)))) := by
      simpa [indStepFormula, tau, tau_substFormula'] using derives_weaklyTyped hdM
    have hM_cl : freeVarOccurrences (extractCleaned M) = [] := by
      cases h : freeVarOccurrences (extractCleaned M) with
      | nil => rfl
      | cons v _ =>
        have hmem := ihM.2 v (by rw [h]; simp)
        simp [extractCleanCtx] at hmem
    simp only [extractCleaned, extractProof, tauClean, tau, tau_substFormula']
    rw [cleanTerm_iter_eq hwN hwM]
    by_cases hunit : cleanTy (.lolli (tau A) (tau A)) = .unit
    · simp only [hunit, beq_self_eq_true, ↓reduceIte]
      exact ⟨HasType.const .eps, fun _ hv => by cases hv⟩
    · have hA : cleanTy (tau A) ≠ .unit := fun h => hunit ((cleanTy_lolli_eq_unit_iff _ _).mpr h)
      simp only [beq_false_of_ne hunit, Bool.false_eq_true, ↓reduceIte]
      have hty_res : cleanTy (.lolli (tau A) (tau A)) = .lolli (cleanTy (tau A)) (cleanTy (tau A)) := by
        simp [cleanTy, beq_false_of_ne hA]
      rw [hty_res]
      by_cases hτ : cleanTy τ = .unit
      · simp only [hτ, beq_self_eq_true, ↓reduceIte]
        have hr_ty : HasType (extractCleaned N) (.list .unit) := by
          have h1 : tauClean (.existPred (.list τ) t) = .list .unit := by simp [tauClean, tau, cleanTy, hτ]
          exact h1 ▸ ihN.1
        have hs_ty : HasType (extractCleaned M) (.lolli .diamond (.lolli (cleanTy (tau A)) (cleanTy (tau A)))) := by
          have h1 : tauClean (indStepFormula τ p x l A) =
              .lolli .diamond (.lolli (cleanTy (tau A)) (cleanTy (tau A))) := by
            simp [tauClean, indStepFormula, tau, tau_substFormula', cleanTy, hτ, beq_false_of_ne hA]
          exact h1 ▸ ihM.1
        obtain ⟨hstep_t, hstep_cl⟩ := restoreUnitIteratorArg_sound hs_ty hM_cl
        refine ⟨HasType.iter hr_ty hstep_t hstep_cl, fun v hv => ?_⟩
        simp only [extractCleaned] at hstep_cl
        simp only [freeVarOccurrences, hstep_cl, List.append_nil] at hv
        exact ihN.2 v hv
      · simp only [beq_false_of_ne hτ, Bool.false_eq_true, ↓reduceIte]
        have hr_ty : HasType (extractCleaned N) (.list (cleanTy τ)) := by
          have h1 : tauClean (.existPred (.list τ) t) = .list (cleanTy τ) := by simp [tauClean, tau, cleanTy]
          exact h1 ▸ ihN.1
        have hs_ty : HasType (extractCleaned M)
            (.lolli .diamond (.lolli (cleanTy τ) (.lolli (cleanTy (tau A)) (cleanTy (tau A))))) := by
          have h1 : tauClean (indStepFormula τ p x l A) =
              .lolli .diamond (.lolli (cleanTy τ) (.lolli (cleanTy (tau A)) (cleanTy (tau A)))) := by
            simp [tauClean, indStepFormula, tau, tau_substFormula', cleanTy,
              beq_false_of_ne hτ, beq_false_of_ne hA]
          exact h1 ▸ ihM.1
        refine ⟨HasType.iter hr_ty hs_ty hM_cl, fun v hv => ?_⟩
        simp only [extractCleaned] at hM_cl
        simp only [freeVarOccurrences, hM_cl, List.append_nil] at hv
        exact ihN.2 v hv

theorem theorem_4_7_checked {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A)
    (_hfresh : FreshRealizerVars Δ Γ M A) :
    WeaklyTyped (extractProof M) (tau A) ∧
    (∀ v ∈ freeVarOccurrences (extractProof M),
      v ∈ extractCtx Δ ∨ v ∈ extractCtx Γ) ∧
    HasType (extractCleaned M) (tauClean A) ∧
    (∀ v ∈ freeVarOccurrences (extractCleaned M),
      v ∈ extractCleanCtx Γ) := by
  have hw := derives_weaklyTyped hd
  have hfv_raw : ∀ v ∈ freeVarOccurrences (extractProof M),
      v ∈ extractCtx Δ ∨ v ∈ extractCtx Γ := by
    intro v hv
    obtain ⟨w, hwM, rfl⟩ := extractProof_fv_in_freeAssumpVars hd v hv
    cases derives_freeAssumpVars hd w hwM with
    | inl hΔ => exact Or.inl (List.mem_map.mpr ⟨w, hΔ, rfl⟩)
    | inr hΓ => exact Or.inr (List.mem_map.mpr ⟨w, hΓ, rfl⟩)
  obtain ⟨hct, hcfv⟩ := derives_cleaned_sound hd
  exact ⟨hw, hfv_raw, hct, hcfv⟩

end Thm47Proof

theorem _root_.solution {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A)
    (hfresh : FreshRealizerVars Δ Γ M A) :
    WeaklyTyped (extractProof M) (tau A) ∧
    (∀ v ∈ freeVarOccurrences (extractProof M),
      v ∈ extractCtx Δ ∨ v ∈ extractCtx Γ) ∧
    HasType (extractCleaned M) (tauClean A) ∧
    (∀ v ∈ freeVarOccurrences (extractCleaned M),
      v ∈ extractCleanCtx Γ) :=
  Thm47Proof.theorem_4_7_checked hd hfresh

end ABHS2004V2
