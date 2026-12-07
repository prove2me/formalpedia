-- Prove2me | solution 1 for ABHS2004V2.theorem_4_9
-- status  : ACCEPTED   (disprove)
-- author  : @queelius
-- created : 2026-12-06T16:45:16.805755+00:00
-- url     : https://prove2.me/submissions/c92e12da-0173-4571-a0a3-f1779d3cc875

import Mathlib
import Definitions.hex_d8.hex_d2.Def_ABHS2004V2_TermSystem
import Definitions.hex_6f.hex_ff.Def_ABHS2004V2_Arithmetic
import Definitions.hex_88.hex_09.Def_ABHS2004V2_Realizability

set_option autoImplicit false

namespace ABHS2004V2Disprove49

open ABHS2004V2

/-- Semantic domain with 2-element diamond carrier `Bool` and diamond-tagged lists. -/
private def Val : Ty → Type
  | .unit => Unit
  | .diamond => Bool
  | .list ρ => List (Bool × Val ρ)
  | .lolli ρ σ => Val ρ → Val σ
  | .tensor ρ σ => Val ρ × Val σ
  | .prod ρ σ => Val ρ × Val σ
  | .sum ρ σ => Val ρ ⊕ Val σ

private def defaultVal : ∀ ρ, Val ρ
  | .unit => ()
  | .diamond => false
  | .list _ => []
  | .lolli _ σ => fun _ => defaultVal σ
  | .tensor ρ σ => (defaultVal ρ, defaultVal σ)
  | .prod ρ σ => (defaultVal ρ, defaultVal σ)
  | .sum ρ _ => Sum.inl (defaultVal ρ)

private def castVal {ρ σ : Ty} (v : Val ρ) : Val σ :=
  if h : ρ = σ then h ▸ v else defaultVal σ

private theorem castVal_self {ρ : Ty} (v : Val ρ) : castVal (σ := ρ) v = v := by
  simp [castVal]

private theorem castVal_castVal {ρ σ τ : Ty} (h : ρ = σ) (v : Val ρ) :
    castVal (σ := τ) (castVal (σ := σ) v) = castVal (σ := τ) v := by
  subst h; simp [castVal]

private theorem castVal_eqRec {ρ₁ ρ₂ σ : Ty} (h : ρ₁ = ρ₂) (v : Val ρ₁) :
    castVal (σ := σ) (h ▸ v) = castVal (σ := σ) v := by
  subst h; rfl

private def semConst : ∀ c : Const, Val c.ty
  | .eps => ()
  | .nil _ => []
  | .cons _ => fun d x l => (d, x) :: l
  | .tensorIntro _ _ => fun x y => (x, y)
  | .tensorElim _ _ _ => fun p f => f p.1 p.2
  | .prodIntro _ _ _ => fun f g t => (f t, g t)
  | .fst _ _ => fun p => p.1
  | .snd _ _ => fun p => p.2
  | .inl _ _ => Sum.inl
  | .inr _ _ => Sum.inr
  | .sumElim _ _ _ => fun s fg => match s with
      | Sum.inl x => fg.1 x
      | Sum.inr y => fg.2 y

private abbrev Env := ∀ v : Var, Val v.ty

private def upd (η : Env) (x : Var) (v : Val x.ty) : Env :=
  fun w => if h : w = x then h ▸ v else η w

private theorem upd_self (η : Env) (x : Var) (v : Val x.ty) : upd η x v x = v := by
  simp [upd]

private theorem upd_ne (η : Env) (x w : Var) (v : Val x.ty) (h : w ≠ x) :
    upd η x v w = η w := by
  simp [upd, h]

private theorem upd_comm (η : Env) {x y : Var} (h : x ≠ y) (vx : Val x.ty) (vy : Val y.ty) :
    upd (upd η x vx) y vy = upd (upd η y vy) x vx := by
  funext w
  by_cases hwy : w = y
  · subst hwy; simp [upd, h.symm]
  · by_cases hwx : w = x
    · subst hwx; simp [upd, h]
    · simp [upd, hwy, hwx]

private def updB (f : Var → Bool) (x : Var) (b : Bool) : Var → Bool :=
  fun w => if w = x then b else f w

private theorem updB_self (f : Var → Bool) (x : Var) (b : Bool) : updB f x b x = b := by
  simp [updB]

private theorem updB_ne (f : Var → Bool) (x w : Var) (b : Bool) (h : w ≠ x) :
    updB f x b w = f w := by
  simp [updB, h]

private theorem updB_comm (f : Var → Bool) {x y : Var} (h : x ≠ y) (bx by_ : Bool) :
    updB (updB f x bx) y by_ = updB (updB f y by_) x bx := by
  funext w
  by_cases hwy : w = y
  · subst hwy; simp [updB, h.symm]
  · by_cases hwx : w = x
    · subst hwx; simp [updB, h]
    · simp [updB, hwy, hwx]

private theorem gt_max_left {a b c : Nat} (h : a > Nat.max b c) : a > b :=
  Nat.lt_of_le_of_lt (Nat.le_max_left b c) h

private theorem gt_max_right {a b c : Nat} (h : a > Nat.max b c) : a > c :=
  Nat.lt_of_le_of_lt (Nat.le_max_right b c) h

private theorem mem_freeVarOccurrences_le_maxVarId {r : Term} {v : Var}
    (hv : v ∈ freeVarOccurrences r) : v.id ≤ maxVarId r := by
  induction r with
  | var w =>
      simp [freeVarOccurrences] at hv
      subst hv; simp [maxVarId]
  | const _ => simp [freeVarOccurrences] at hv
  | lam w body ih =>
      simp [freeVarOccurrences] at hv
      exact le_trans (ih hv.1) (Nat.le_max_right _ _)
  | app t s iht ihs =>
      simp [freeVarOccurrences] at hv
      rcases hv with h | h
      · exact le_trans (iht h) (Nat.le_max_left _ _)
      · exact le_trans (ihs h) (Nat.le_max_right _ _)
  | iter t s iht ihs =>
      simp [freeVarOccurrences] at hv
      rcases hv with h | h
      · exact le_trans (iht h) (Nat.le_max_left _ _)
      · exact le_trans (ihs h) (Nat.le_max_right _ _)

/-- Total raw evaluator (meaningful when `inferType r = some ρ`). -/
private def evalRaw (η : Env) : Term → ∀ ρ, Val ρ
  | .var x, _ => castVal (η x)
  | .const c, _ => castVal (semConst c)
  | .lam x body, .lolli α β =>
      if h : x.ty = α then
        fun v => evalRaw (upd η x (h.symm ▸ v)) body β
      else defaultVal (.lolli α β)
  | .lam _ _, ρ => defaultVal ρ
  | .app r s, σ =>
      match inferType s with
      | some ρ => evalRaw η r (.lolli ρ σ) (evalRaw η s ρ)
      | none => defaultVal σ
  | .iter r s, .lolli τ₁ τ₂ =>
      match inferType r with
      | some (.list ρ) =>
          if h : τ₁ = τ₂ then
            fun t => h ▸ ((evalRaw η r (.list ρ)).foldr
              (fun p acc => evalRaw η s (.lolli .diamond (.lolli ρ (.lolli τ₁ τ₁))) p.1 p.2 acc) t)
          else defaultVal (.lolli τ₁ τ₂)
      | _ => defaultVal (.lolli τ₁ τ₂)
  | .iter _ _, ρ => defaultVal ρ

/-- Guarded evaluator: returns `defaultVal ρ` whenever `inferType r ≠ some ρ`. -/
private def eval (η : Env) (r : Term) (ρ : Ty) : Val ρ :=
  if inferType r = some ρ then evalRaw η r ρ else defaultVal ρ

private theorem inferType_of_weaklyTyped {r : Term} {ρ : Ty} (h : WeaklyTyped r ρ) :
    inferType r = some ρ := by
  induction h with
  | var x => rfl
  | const c => rfl
  | lam x _ ih => simp [inferType, ih]
  | app _ _ ihr ihs => simp [inferType, ihr, ihs]
  | iter _ _ ihr ihs => simp [inferType, ihr, ihs]

private theorem inferType_renameFreeVar (r : Term) (x y : Var) (hty : y.ty = x.ty) :
    inferType (renameFreeVar r x y) = inferType r := by
  induction r with
  | var v =>
      simp only [renameFreeVar]
      split
      · rename_i hv
        have : v = x := beq_iff_eq.mp hv
        subst this; simp [inferType, hty]
      · rfl
  | const _ => rfl
  | lam v body ih =>
      simp only [renameFreeVar]
      split
      · rfl
      · simp [inferType, ih]
  | app t s iht ihs => simp [renameFreeVar, inferType, iht, ihs]
  | iter t s iht ihs => simp [renameFreeVar, inferType, iht, ihs]

private theorem inferType_substTerm (r : Term) (x : Var) (s : Term)
    (hs : inferType s = some x.ty) :
    inferType (substTerm r x s) = inferType r := by
  induction r using WellFounded.induction (measure rawSize).wf generalizing x with
  | h r ih =>
    cases r with
    | var v =>
        simp only [substTerm]
        split
        · rename_i hv
          have : v = x := beq_iff_eq.mp hv
          subst this; simpa [inferType] using hs
        · rfl
    | const c => simp [substTerm]
    | lam v body =>
        simp only [substTerm]
        split
        · rfl
        · split
          · simp only [inferType]
            have hlt : rawSize (renameFreeVar body v ⟨Nat.max (maxVarId body) (Nat.max (maxVarId s) x.id) + 1, v.ty⟩) < rawSize (.lam v body) := by
              simp [rawSize, renameFreeVar_rawSize]
            rw [ih _ hlt x hs, inferType_renameFreeVar body v ⟨Nat.max (maxVarId body) (Nat.max (maxVarId s) x.id) + 1, v.ty⟩ rfl]
          · simp only [inferType]
            have hlt : rawSize body < rawSize (.lam v body) := by simp [rawSize]
            rw [ih _ hlt x hs]
    | app t₁ t₂ =>
        have hlt1 : rawSize t₁ < rawSize (.app t₁ t₂) := by simp [rawSize]; try omega
        have hlt2 : rawSize t₂ < rawSize (.app t₁ t₂) := by simp [rawSize]; try omega
        simp [substTerm, inferType, ih _ hlt1 x hs, ih _ hlt2 x hs]
    | iter t₁ t₂ =>
        have hlt1 : rawSize t₁ < rawSize (.iter t₁ t₂) := by simp [rawSize]; try omega
        have hlt2 : rawSize t₂ < rawSize (.iter t₁ t₂) := by simp [rawSize]; try omega
        simp [substTerm, inferType, ih _ hlt1 x hs, ih _ hlt2 x hs]

private theorem eval_var (η : Env) (x : Var) : eval η (.var x) x.ty = η x := by
  simp [eval, inferType, evalRaw, castVal_self]

private theorem inferType_app {r s : Term} {ρ σ : Ty}
    (hr : inferType r = some (.lolli ρ σ)) (hs : inferType s = some ρ) :
    inferType (.app r s) = some σ := by
  simp [inferType, hr, hs]

private theorem inferType_iter {r s : Term} {ρ τ : Ty}
    (hr : inferType r = some (.list ρ))
    (hs : inferType s = some (.lolli .diamond (.lolli ρ (.lolli τ τ)))) :
    inferType (.iter r s) = some (.lolli τ τ) := by
  simp [inferType, hr, hs]

private theorem eval_const (η : Env) (c : Const) : eval η (.const c) c.ty = semConst c := by
  simp [eval, inferType, evalRaw, castVal_self]

private theorem eval_eps (η : Env) : eval η (.const .eps) .unit = () := eval_const η .eps
private theorem eval_nil (η : Env) (ρ : Ty) : eval η (.const (.nil ρ)) (.list ρ) = [] := eval_const η (.nil ρ)
private theorem eval_cons (η : Env) (ρ : Ty) :
    eval η (.const (.cons ρ)) (.lolli .diamond (.lolli ρ (.lolli (.list ρ) (.list ρ)))) =
      fun d x l => (d, x) :: l := eval_const η (.cons ρ)
private theorem eval_tensorIntro (η : Env) (ρ σ : Ty) :
    eval η (.const (.tensorIntro ρ σ)) (.lolli ρ (.lolli σ (.tensor ρ σ))) =
      fun x y => (x, y) := eval_const η (.tensorIntro ρ σ)
private theorem eval_tensorElim (η : Env) (ρ σ τ : Ty) :
    eval η (.const (.tensorElim ρ σ τ)) (.lolli (.tensor ρ σ) (.lolli (.lolli ρ (.lolli σ τ)) τ)) =
      fun p f => f p.1 p.2 := eval_const η (.tensorElim ρ σ τ)
private theorem eval_prodIntro (η : Env) (ρ σ τ : Ty) :
    eval η (.const (.prodIntro ρ σ τ)) (.lolli (.lolli τ ρ) (.lolli (.lolli τ σ) (.lolli τ (.prod ρ σ)))) =
      fun f g t => (f t, g t) := eval_const η (.prodIntro ρ σ τ)
private theorem eval_fst (η : Env) (ρ σ : Ty) :
    eval η (.const (.fst ρ σ)) (.lolli (.prod ρ σ) ρ) = fun p => p.1 := eval_const η (.fst ρ σ)
private theorem eval_snd (η : Env) (ρ σ : Ty) :
    eval η (.const (.snd ρ σ)) (.lolli (.prod ρ σ) σ) = fun p => p.2 := eval_const η (.snd ρ σ)
private theorem eval_inl (η : Env) (ρ σ : Ty) :
    eval η (.const (.inl ρ σ)) (.lolli ρ (.sum ρ σ)) = Sum.inl := eval_const η (.inl ρ σ)
private theorem eval_inr (η : Env) (ρ σ : Ty) :
    eval η (.const (.inr ρ σ)) (.lolli σ (.sum ρ σ)) = Sum.inr := eval_const η (.inr ρ σ)
private theorem eval_sumElim (η : Env) (ρ σ τ : Ty) :
    eval η (.const (.sumElim ρ σ τ)) (.lolli (.sum ρ σ) (.lolli (.prod (.lolli ρ τ) (.lolli σ τ)) τ)) =
      fun s fg => match s with | Sum.inl x => fg.1 x | Sum.inr y => fg.2 y :=
  eval_const η (.sumElim ρ σ τ)

private theorem eval_lam {η : Env} {x : Var} {body : Term} {σ : Ty}
    (hb : inferType body = some σ) :
    eval η (.lam x body) (.lolli x.ty σ) = fun v => eval (upd η x v) body σ := by
  simp [eval, inferType, hb, evalRaw]
  rfl

private theorem eval_app {η : Env} {r s : Term} {ρ σ : Ty}
    (hr : inferType r = some (.lolli ρ σ)) (hs : inferType s = some ρ) :
    eval η (.app r s) σ = eval η r (.lolli ρ σ) (eval η s ρ) := by
  simp [eval, inferType, hr, hs, evalRaw]

private theorem eval_iter {η : Env} {r s : Term} {ρ τ : Ty}
    (hr : inferType r = some (.list ρ))
    (hs : inferType s = some (.lolli .diamond (.lolli ρ (.lolli τ τ)))) :
    eval η (.iter r s) (.lolli τ τ) =
      fun t => (eval η r (.list ρ)).foldr
        (fun p acc => eval η s (.lolli .diamond (.lolli ρ (.lolli τ τ))) p.1 p.2 acc) t := by
  simp [eval, inferType, hr, hs, evalRaw]
  rfl

private theorem evalRaw_eq_of_agree {η₁ η₂ : Env} {r : Term}
    (h : ∀ v ∈ freeVarOccurrences r, η₁ v = η₂ v) :
    ∀ ρ, evalRaw η₁ r ρ = evalRaw η₂ r ρ := by
  induction r generalizing η₁ η₂ with
  | var x =>
      intro ρ
      have hx : η₁ x = η₂ x := h x (by simp [freeVarOccurrences])
      simp [evalRaw, hx]
  | const _ => intro _; rfl
  | lam x body ih =>
      intro ρ
      cases ρ with
      | lolli α β =>
          by_cases hty : x.ty = α
          · simp only [evalRaw, hty, ↓reduceDIte]
            funext v
            apply ih
            intro w hw
            by_cases hwx : w = x
            · subst hwx; simp [upd]
            · rw [upd_ne _ _ _ _ hwx, upd_ne _ _ _ _ hwx]
              exact h w (by simp [freeVarOccurrences, hw, hwx])
          · simp [evalRaw, hty]
      | _ => rfl
  | app t s iht ihs =>
      intro ρ
      cases hs : inferType s with
      | none => simp [evalRaw, hs]
      | some σ =>
          simp only [evalRaw, hs]
          rw [iht (fun w hw => h w (by simp [freeVarOccurrences, hw])),
              ihs (fun w hw => h w (by simp [freeVarOccurrences, hw]))]
  | iter t s iht ihs =>
      intro ρ
      cases ρ with
      | lolli τ₁ τ₂ =>
          cases ht : inferType t with
          | none => simp [evalRaw, ht]
          | some σ =>
              cases σ with
              | list α =>
                  by_cases hτ : τ₁ = τ₂
                  · simp only [evalRaw, ht, hτ, ↓reduceDIte]
                    funext v
                    rw [iht (fun w hw => h w (by simp [freeVarOccurrences, hw])),
                        ihs (fun w hw => h w (by simp [freeVarOccurrences, hw]))]
                  · simp [evalRaw, ht, hτ]
              | _ => simp [evalRaw, ht]
      | _ => rfl

private theorem eval_eq_of_agree {η₁ η₂ : Env} {r : Term}
    (h : ∀ v ∈ freeVarOccurrences r, η₁ v = η₂ v) (ρ : Ty) :
    eval η₁ r ρ = eval η₂ r ρ := by
  dsimp only [eval]
  split_ifs
  · exact evalRaw_eq_of_agree h ρ
  · rfl

private theorem eval_upd_of_not_mem (η : Env) {r : Term} {x : Var} (v : Val x.ty)
    (hx : x ∉ freeVarOccurrences r) (ρ : Ty) :
    eval (upd η x v) r ρ = eval η r ρ :=
  eval_eq_of_agree (fun w hw => upd_ne η x w v (fun h => hx (h ▸ hw))) ρ

private theorem evalRaw_renameFreeVar (η : Env) (r : Term) (x y : Var) (hty : y.ty = x.ty)
    (hy : y.id > maxVarId r) :
    ∀ ρ, evalRaw η (renameFreeVar r x y) ρ = evalRaw (upd η x (hty ▸ η y)) r ρ := by
  induction r generalizing η with
  | var w =>
      intro ρ
      dsimp only [renameFreeVar]
      by_cases hwx : w = x
      · subst hwx
        simp only [beq_self_eq_true, ↓reduceIte, evalRaw, upd_self]
        exact (castVal_eqRec hty (η y)).symm
      · have hbeq : (w == x) = false := beq_false_of_ne hwx
        simp [hbeq, evalRaw, upd_ne _ _ _ _ hwx]
  | const _ => intro _; rfl
  | lam w body ih =>
      intro ρ
      have hyb : y.id > maxVarId body := gt_max_right hy
      have hyw_gt : y.id > w.id := gt_max_left hy
      have hyw : y ≠ w := fun heq => by subst heq; exact Nat.lt_irrefl _ hyw_gt
      dsimp only [renameFreeVar]
      by_cases hwx : w = x
      · subst hwx
        simp only [beq_self_eq_true, ↓reduceIte]
        exact (evalRaw_eq_of_agree (fun v hv => by
          have hvw : v ≠ w := by simp [freeVarOccurrences] at hv; exact hv.2
          exact upd_ne _ _ _ _ hvw) ρ).symm
      · have hbeq : (w == x) = false := beq_false_of_ne hwx
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        cases ρ with
        | lolli α β =>
            by_cases hwα : w.ty = α
            · simp only [evalRaw, hwα, ↓reduceDIte]
              funext v
              rw [ih _ hyb β, upd_ne _ _ _ _ hyw, upd_comm _ hwx]
            · simp [evalRaw, hwα]
        | _ => rfl
  | app t s iht ihs =>
      intro ρ
      have hyt : y.id > maxVarId t := gt_max_left hy
      have hys : y.id > maxVarId s := gt_max_right hy
      dsimp only [renameFreeVar]
      cases hs : inferType s with
      | none => simp [evalRaw, inferType_renameFreeVar _ _ _ hty, hs]
      | some σ =>
          simp only [evalRaw, inferType_renameFreeVar _ _ _ hty, hs]
          rw [iht _ hyt, ihs _ hys]
  | iter t s iht ihs =>
      intro ρ
      have hyt : y.id > maxVarId t := gt_max_left hy
      have hys : y.id > maxVarId s := gt_max_right hy
      cases ρ with
      | lolli τ₁ τ₂ =>
          dsimp only [renameFreeVar]
          cases ht : inferType t with
          | none => simp [evalRaw, inferType_renameFreeVar _ _ _ hty, ht]
          | some σ =>
              cases σ with
              | list α =>
                  by_cases hτ : τ₁ = τ₂
                  · simp only [evalRaw, inferType_renameFreeVar _ _ _ hty, ht, hτ, ↓reduceDIte]
                    funext v; rw [iht _ hyt, ihs _ hys]
                  · simp [evalRaw, inferType_renameFreeVar _ _ _ hty, ht, hτ]
              | _ => simp [evalRaw, inferType_renameFreeVar _ _ _ hty, ht]
      | _ => rfl

private theorem eval_renameFreeVar (η : Env) (r : Term) (x y : Var) (hty : y.ty = x.ty)
    (hy : y.id > maxVarId r) (ρ : Ty) :
    eval η (renameFreeVar r x y) ρ = eval (upd η x (hty ▸ η y)) r ρ := by
  dsimp only [eval]
  rw [inferType_renameFreeVar _ _ _ hty]
  split_ifs
  · exact evalRaw_renameFreeVar η r x y hty hy ρ
  · rfl

private theorem eval_substTerm (η : Env) (r : Term) (x : Var) (s : Term)
    (hs : inferType s = some x.ty) :
    ∀ ρ, eval η (substTerm r x s) ρ = eval (upd η x (eval η s x.ty)) r ρ := by
  induction r using WellFounded.induction (measure rawSize).wf generalizing η x with
  | h r ih =>
    intro ρ
    by_cases hinf : inferType r = some ρ
    · cases r with
      | var w =>
          have hty : w.ty = ρ := Option.some.inj hinf
          subst hty
          simp only [substTerm]
          by_cases hwx : w = x
          · subst hwx; simp [eval_var, upd_self]
          · have hbeq : (w == x) = false := beq_false_of_ne hwx
            simp [hbeq, eval_var, upd_ne _ _ _ _ hwx]
      | const c =>
          simp [substTerm, eval, evalRaw]
      | lam v body =>
          simp only [inferType] at hinf
          cases hbody : inferType body with
          | none => simp [hbody] at hinf
          | some β =>
              rw [hbody] at hinf
              have hρ : Ty.lolli v.ty β = ρ := Option.some.inj hinf
              subst hρ
              simp only [substTerm]
              by_cases hvx : v = x
              · subst hvx
                simp only [beq_self_eq_true, ↓reduceIte]
                exact (eval_upd_of_not_mem η _ (by simp [freeVarOccurrences]) _).symm
              · have hbeq : (v == x) = false := beq_false_of_ne hvx
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i hv_in_s
                  set freshId := Nat.max (maxVarId body) (Nat.max (maxVarId s) x.id) + 1
                  set v' : Var := ⟨freshId, v.ty⟩
                  have hlt : rawSize (renameFreeVar body v v') < rawSize (.lam v body) := by
                    simp [rawSize, renameFreeVar_rawSize]
                  have hv'gt_all : v'.id > Nat.max (maxVarId body) (Nat.max (maxVarId s) x.id) :=
                    Nat.lt_succ_self _
                  have hv'gt_b : v'.id > maxVarId body := gt_max_left hv'gt_all
                  have hv'gt_sx : v'.id > Nat.max (maxVarId s) x.id := gt_max_right hv'gt_all
                  have hv'gt_s : v'.id > maxVarId s := gt_max_left hv'gt_sx
                  have hv'gt_x : v'.id > x.id := gt_max_right hv'gt_sx
                  have hv'x : v' ≠ x := fun heq => by
                    have := congrArg Var.id heq; omega
                  have hv'_not_s : v' ∉ freeVarOccurrences s := fun hmem => by
                    have := mem_freeVarOccurrences_le_maxVarId hmem; omega
                  have hv'_not_b : v' ∉ freeVarOccurrences body := fun hmem => by
                    have := mem_freeVarOccurrences_le_maxVarId hmem; omega
                  have hinf_sub : inferType (substTerm (renameFreeVar body v v') x s) = some β := by
                    rw [inferType_substTerm _ _ _ hs, inferType_renameFreeVar body v v' rfl, hbody]
                  rw [eval_lam hinf_sub, eval_lam hbody]
                  funext u
                  rw [ih _ hlt (upd η v' u) x hs β]
                  rw [eval_upd_of_not_mem η u hv'_not_s x.ty]
                  rw [eval_renameFreeVar _ body v v' rfl hv'gt_b β]
                  rw [upd_ne _ x v' _ hv'x, upd_self]
                  apply eval_eq_of_agree
                  intro w hw
                  have hne : w ≠ v' := fun heq => hv'_not_b (heq ▸ hw)
                  by_cases hwv : w = v
                  · subst hwv; simp [upd]
                  · by_cases hwx : w = x
                    · subst hwx; simp [upd, Ne.symm hvx]
                    · simp [upd, hwv, hwx, hne]
                · rename_i hv_not_s
                  have hlt : rawSize body < rawSize (.lam v body) := by simp [rawSize]
                  have hinf_sub : inferType (substTerm body x s) = some β := by
                    rw [inferType_substTerm _ _ _ hs, hbody]
                  rw [eval_lam hinf_sub, eval_lam hbody]
                  funext u
                  rw [ih _ hlt (upd η v u) x hs β]
                  rw [eval_upd_of_not_mem η u hv_not_s x.ty]
                  rw [upd_comm η hvx]
      | app t₁ t₂ =>
          simp only [inferType] at hinf
          cases ht1 : inferType t₁ with
          | none => simp [ht1] at hinf
          | some τ₁ =>
              cases τ₁ with
              | lolli α β =>
                  cases ht2 : inferType t₂ with
                  | none => simp [ht1, ht2] at hinf
                  | some γ =>
                      simp [ht1, ht2] at hinf
                      rcases hinf with ⟨hαγ, hβρ⟩
                      subst hαγ; subst hβρ
                      have hlt1 : rawSize t₁ < rawSize (.app t₁ t₂) := by simp [rawSize]; try omega
                      have hlt2 : rawSize t₂ < rawSize (.app t₁ t₂) := by simp [rawSize]; try omega
                      have ht1' : inferType (substTerm t₁ x s) = some (.lolli α β) := by
                        rw [inferType_substTerm _ _ _ hs, ht1]
                      have ht2' : inferType (substTerm t₂ x s) = some α := by
                        rw [inferType_substTerm _ _ _ hs, ht2]
                      simp only [substTerm]
                      rw [eval_app ht1' ht2', eval_app ht1 ht2]
                      rw [ih _ hlt1 η x hs (.lolli α β), ih _ hlt2 η x hs α]
              | _ => simp [ht1] at hinf
      | iter t₁ t₂ =>
          simp only [inferType] at hinf
          cases ht1 : inferType t₁ with
          | none => simp [ht1] at hinf
          | some τ₁ =>
              cases τ₁ with
              | list α =>
                  cases ht2 : inferType t₂ with
                  | none => simp [ht1, ht2] at hinf
                  | some τ₂ =>
                      cases τ₂ with
                      | lolli d₁ τ₃ =>
                          cases d₁ with
                          | diamond =>
                              cases τ₃ with
                              | lolli σ₁ τ₄ =>
                                  cases τ₄ with
                                  | lolli τa τb =>
                                      simp [ht1, ht2] at hinf
                                      rcases hinf with ⟨⟨hασ, hτab⟩, hρ⟩
                                      subst hασ; subst hτab; subst hρ
                                      have hlt1 : rawSize t₁ < rawSize (.iter t₁ t₂) := by simp [rawSize]; try omega
                                      have hlt2 : rawSize t₂ < rawSize (.iter t₁ t₂) := by simp [rawSize]; try omega
                                      have ht1' : inferType (substTerm t₁ x s) = some (.list α) := by
                                        rw [inferType_substTerm _ _ _ hs, ht1]
                                      have ht2' : inferType (substTerm t₂ x s) = some (.lolli .diamond (.lolli α (.lolli τa τa))) := by
                                        rw [inferType_substTerm _ _ _ hs, ht2]
                                      simp only [substTerm]
                                      rw [eval_iter ht1' ht2', eval_iter ht1 ht2]
                                      rw [ih _ hlt1 η x hs (.list α), ih _ hlt2 η x hs (.lolli .diamond (.lolli α (.lolli τa τa)))]
                                  | _ => simp [ht1, ht2] at hinf
                              | _ => simp [ht1, ht2] at hinf
                          | _ => simp [ht1, ht2] at hinf
                      | _ => simp [ht1, ht2] at hinf
              | _ => simp [ht1] at hinf
    · have hinf' : inferType (substTerm r x s) ≠ some ρ := by
        rw [inferType_substTerm r x s hs]; exact hinf
      simp [eval, hinf, hinf']

private theorem eval_axiomConvEq {η : Env} {ρ₀ : Ty} {r r' : Term} (h : AxiomConvEq ρ₀ r r') :
    eval η r ρ₀ = eval η r' ρ₀ := by
  match h with
  | .beta x body s _ hlam hs =>
      have hlam' := inferType_of_weaklyTyped hlam
      have hs' := inferType_of_weaklyTyped hs
      simp only [inferType] at hlam'
      cases hb : inferType body with
      | none => simp [hb] at hlam'
      | some σ' =>
          rw [hb] at hlam'
          have hσ : σ' = ρ₀ := by
            have := Option.some.inj hlam'
            injection this
          subst hσ
          have hlam'' : inferType (.lam x body) = some (.lolli x.ty σ') := by
            simp [inferType, hb]
          rw [eval_app hlam'' hs', eval_lam hb]
          exact (eval_substTerm η body x s hs' σ').symm
  | .tensorBeta ρ σ _ r s t hr hs ht =>
      have hr' := inferType_of_weaklyTyped hr
      have hs' := inferType_of_weaklyTyped hs
      have ht' := inferType_of_weaklyTyped ht
      have h1 : inferType (.const (.tensorIntro ρ σ)) = some (.lolli ρ (.lolli σ (.tensor ρ σ))) := rfl
      have h2 := inferType_app h1 hr'
      have h3 := inferType_app h2 hs'
      have h4 : inferType (.const (.tensorElim ρ σ ρ₀)) = some (.lolli (.tensor ρ σ) (.lolli (.lolli ρ (.lolli σ ρ₀)) ρ₀)) := rfl
      have h5 := inferType_app h4 h3
      have h6 := inferType_app ht' hr'
      rw [eval_app h5 ht', eval_app h4 h3, eval_app h2 hs', eval_app h1 hr',
          eval_app h6 hs', eval_app ht' hr', eval_tensorElim, eval_tensorIntro]
  | .fstBeta _ σ τ r s t hr hs ht =>
      have hr' := inferType_of_weaklyTyped hr
      have hs' := inferType_of_weaklyTyped hs
      have ht' := inferType_of_weaklyTyped ht
      have hp0 : inferType (.const (.prodIntro ρ₀ σ τ)) = some (.lolli (.lolli τ ρ₀) (.lolli (.lolli τ σ) (.lolli τ (.prod ρ₀ σ)))) := rfl
      have hp1 := inferType_app hp0 hr'
      have hp2 := inferType_app hp1 hs'
      have hp3 := inferType_app hp2 ht'
      have hf : inferType (.const (.fst ρ₀ σ)) = some (.lolli (.prod ρ₀ σ) ρ₀) := rfl
      rw [eval_app hf hp3, eval_app hp2 ht', eval_app hp1 hs', eval_app hp0 hr', eval_app hr' ht',
          eval_fst, eval_prodIntro]
  | .sndBeta ρ _ τ r s t hr hs ht =>
      have hr' := inferType_of_weaklyTyped hr
      have hs' := inferType_of_weaklyTyped hs
      have ht' := inferType_of_weaklyTyped ht
      have hp0 : inferType (.const (.prodIntro ρ ρ₀ τ)) = some (.lolli (.lolli τ ρ) (.lolli (.lolli τ ρ₀) (.lolli τ (.prod ρ ρ₀)))) := rfl
      have hp1 := inferType_app hp0 hr'
      have hp2 := inferType_app hp1 hs'
      have hp3 := inferType_app hp2 ht'
      have hf : inferType (.const (.snd ρ ρ₀)) = some (.lolli (.prod ρ ρ₀) ρ₀) := rfl
      rw [eval_app hf hp3, eval_app hp2 ht', eval_app hp1 hs', eval_app hp0 hr', eval_app hs' ht',
          eval_snd, eval_prodIntro]
  | .inlBeta ρ σ _ r s hr hs =>
      have hr' := inferType_of_weaklyTyped hr
      have hs' := inferType_of_weaklyTyped hs
      have h1 : inferType (.const (.inl ρ σ)) = some (.lolli ρ (.sum ρ σ)) := rfl
      have h2 := inferType_app h1 hr'
      have h3 : inferType (.const (.sumElim ρ σ ρ₀)) = some (.lolli (.sum ρ σ) (.lolli (.prod (.lolli ρ ρ₀) (.lolli σ ρ₀)) ρ₀)) := rfl
      have h4 := inferType_app h3 h2
      have h5 : inferType (.const (.fst (.lolli ρ ρ₀) (.lolli σ ρ₀))) = some (.lolli (.prod (.lolli ρ ρ₀) (.lolli σ ρ₀)) (.lolli ρ ρ₀)) := rfl
      have h6 := inferType_app h5 hs'
      rw [eval_app h4 hs', eval_app h3 h2, eval_app h1 hr', eval_app h6 hr', eval_app h5 hs',
          eval_sumElim, eval_inl, eval_fst]
  | .inrBeta ρ σ _ r s hr hs =>
      have hr' := inferType_of_weaklyTyped hr
      have hs' := inferType_of_weaklyTyped hs
      have h1 : inferType (.const (.inr ρ σ)) = some (.lolli σ (.sum ρ σ)) := rfl
      have h2 := inferType_app h1 hr'
      have h3 : inferType (.const (.sumElim ρ σ ρ₀)) = some (.lolli (.sum ρ σ) (.lolli (.prod (.lolli ρ ρ₀) (.lolli σ ρ₀)) ρ₀)) := rfl
      have h4 := inferType_app h3 h2
      have h5 : inferType (.const (.snd (.lolli ρ ρ₀) (.lolli σ ρ₀))) = some (.lolli (.prod (.lolli ρ ρ₀) (.lolli σ ρ₀)) (.lolli σ ρ₀)) := rfl
      have h6 := inferType_app h5 hs'
      rw [eval_app h4 hs', eval_app h3 h2, eval_app h1 hr', eval_app h6 hr', eval_app h5 hs',
          eval_sumElim, eval_inr, eval_snd]
  | .iterNil ρ _ s t hs ht =>
      have hs' := inferType_of_weaklyTyped hs
      have ht' := inferType_of_weaklyTyped ht
      have hnil : inferType (.const (.nil ρ)) = some (.list ρ) := rfl
      have hit := inferType_iter hnil hs'
      rw [eval_app hit ht', eval_iter hnil hs', eval_nil]
      rfl
  | .iterConsArb ρ _ d r l s t hd hr hl hs ht =>
      have hd' := inferType_of_weaklyTyped hd
      have hr' := inferType_of_weaklyTyped hr
      have hl' := inferType_of_weaklyTyped hl
      have hs' := inferType_of_weaklyTyped hs
      have ht' := inferType_of_weaklyTyped ht
      have hc0 : inferType (.const (.cons ρ)) = some (.lolli .diamond (.lolli ρ (.lolli (.list ρ) (.list ρ)))) := rfl
      have hc1 := inferType_app hc0 hd'
      have hc2 := inferType_app hc1 hr'
      have hc3 := inferType_app hc2 hl'
      have hitL := inferType_iter hc3 hs'
      have hitR := inferType_iter hl' hs'
      have hrt := inferType_app hitR ht'
      have hs1 := inferType_app hs' hd'
      have hs2 := inferType_app hs1 hr'
      rw [eval_app hitL ht', eval_iter hc3 hs', eval_app hc2 hl', eval_app hc1 hr', eval_app hc0 hd',
          eval_cons]
      rw [eval_app hs2 hrt, eval_app hs1 hr', eval_app hs' hd', eval_app hitR ht', eval_iter hl' hs']
      rfl

/-! ### Non-standard valuation distinguishing `(λx.x) x` from `x` under `∃` -/

private def TagOk (x : Var) (v : Val x.ty) (b : Bool) : Prop :=
  b = true → x.ty = .diamond ∧ castVal (σ := .diamond) v = true

private def Inv (η : Env) (tag : Var → Bool) : Prop :=
  ∀ w : Var, TagOk w (η w) (tag w)

private theorem inv_upd {η : Env} {tag : Var → Bool} (hinv : Inv η tag)
    {x : Var} {v : Val x.ty} {b : Bool} (hb : TagOk x v b) :
    Inv (upd η x v) (updB tag x b) := by
  intro w
  by_cases hwx : w = x
  · subst hwx; simpa [upd_self, updB_self] using hb
  · simpa [upd_ne _ _ _ _ hwx, updB_ne _ _ _ _ hwx] using hinv w

private def termTag (tag : Var → Bool) : Term → Bool
  | .var w => tag w
  | _ => false

private theorem tagOk_termTag {η : Env} {tag : Var → Bool} (hinv : Inv η tag)
    {x : Var} {s : Term} (hs : inferType s = some x.ty) :
    TagOk x (eval η s x.ty) (termTag tag s) := by
  cases s with
  | var w =>
      have hty : w.ty = x.ty := Option.some.inj hs
      intro hb
      obtain ⟨hwd, hwv⟩ := hinv w hb
      refine ⟨hty.symm.trans hwd, ?_⟩
      have heval : eval η (.var w) x.ty = castVal (σ := x.ty) (η w) := by
        simp [eval, inferType, hty, evalRaw]
      rw [heval, castVal_castVal hty]
      exact hwv
  | const _ => intro hb; simp [termTag] at hb
  | lam _ _ => intro hb; simp [termTag] at hb
  | app _ _ => intro hb; simp [termTag] at hb
  | iter _ _ => intro hb; simp [termTag] at hb

/-- Valuation `V η tag A`. -/
private def V (η : Env) (tag : Var → Bool) : Formula → Prop
  | .pred (.eq ρ) [r, s] => eval η r ρ = eval η s ρ
  | .pred _ _ => True
  | .existPred _ _ => True
  | .imp A B => V η tag A → V η tag B
  | .tensor A B => V η tag A ∧ V η tag B
  | .conj A B => V η tag A ∧ V η tag B
  | .disj A B => V η tag A ∨ V η tag B
  | .all x A => ∀ (v : Val x.ty) (b : Bool), TagOk x v b → V (upd η x v) (updB tag x b) A
  | .ex y A =>
      (∀ (v : Val y.ty) (b : Bool), TagOk y v b → V (upd η y v) (updB tag y b) A) ∨
      (∃ w : Var, w ≠ y ∧ y.ty = .diamond ∧ tag w = true ∧ A = Formula.eqForm .diamond (.var w) (.var y))

private theorem mem_freeVarsFormula_pred {P : PredSym} {rs : List Term} {r : Term} {v : Var}
    (hr : r ∈ rs) (hv : v ∈ freeVarOccurrences r) :
    v ∈ freeVarsFormula (.pred P rs) := by
  simp only [freeVarsFormula, List.mem_eraseDups]
  induction rs with
  | nil => simp at hr
  | cons a tl ih =>
      simp only [List.foldr_cons, List.mem_append]
      rcases List.mem_cons.mp hr with rfl | htl
      · exact Or.inl hv
      · exact Or.inr (ih htl)

private theorem V_eq_of_agree {η₁ η₂ : Env} {tag₁ tag₂ : Var → Bool} {A : Formula}
    (hη : ∀ v ∈ freeVarsFormula A, η₁ v = η₂ v)
    (htag : ∀ v ∈ freeVarsFormula A, tag₁ v = tag₂ v) :
    V η₁ tag₁ A ↔ V η₂ tag₂ A := by
  induction A generalizing η₁ η₂ tag₁ tag₂ with
  | pred P rs =>
      cases P with
      | rel _ _ => simp [V]
      | eq ρ =>
          cases rs with
          | nil => simp [V]
          | cons r tl =>
              cases tl with
              | nil => simp [V]
              | cons s tl2 =>
                  cases tl2 with
                  | nil =>
                      simp only [V]
                      rw [eval_eq_of_agree (fun v hv => hη v (mem_freeVarsFormula_pred (by simp) hv)) ρ,
                          eval_eq_of_agree (fun v hv => hη v (mem_freeVarsFormula_pred (by simp) hv)) ρ]
                  | cons _ _ => simp [V]
  | existPred _ _ => simp [V]
  | imp A B ihA ihB =>
      simp only [V]
      exact imp_congr
        (ihA (fun v hv => hη v (by simp [freeVarsFormula, List.mem_eraseDups, hv]))
             (fun v hv => htag v (by simp [freeVarsFormula, List.mem_eraseDups, hv])))
        (ihB (fun v hv => hη v (by simp [freeVarsFormula, List.mem_eraseDups, hv]))
             (fun v hv => htag v (by simp [freeVarsFormula, List.mem_eraseDups, hv])))
  | tensor A B ihA ihB =>
      simp only [V]
      exact and_congr
        (ihA (fun v hv => hη v (by simp [freeVarsFormula, List.mem_eraseDups, hv]))
             (fun v hv => htag v (by simp [freeVarsFormula, List.mem_eraseDups, hv])))
        (ihB (fun v hv => hη v (by simp [freeVarsFormula, List.mem_eraseDups, hv]))
             (fun v hv => htag v (by simp [freeVarsFormula, List.mem_eraseDups, hv])))
  | conj A B ihA ihB =>
      simp only [V]
      exact and_congr
        (ihA (fun v hv => hη v (by simp [freeVarsFormula, List.mem_eraseDups, hv]))
             (fun v hv => htag v (by simp [freeVarsFormula, List.mem_eraseDups, hv])))
        (ihB (fun v hv => hη v (by simp [freeVarsFormula, List.mem_eraseDups, hv]))
             (fun v hv => htag v (by simp [freeVarsFormula, List.mem_eraseDups, hv])))
  | disj A B ihA ihB =>
      simp only [V]
      exact or_congr
        (ihA (fun v hv => hη v (by simp [freeVarsFormula, List.mem_eraseDups, hv]))
             (fun v hv => htag v (by simp [freeVarsFormula, List.mem_eraseDups, hv])))
        (ihB (fun v hv => hη v (by simp [freeVarsFormula, List.mem_eraseDups, hv]))
             (fun v hv => htag v (by simp [freeVarsFormula, List.mem_eraseDups, hv])))
  | all x B ih =>
      simp only [V]
      refine forall_congr' fun v => forall_congr' fun b => forall_congr' fun _ => ?_
      apply ih
      · intro w hw
        by_cases hwx : w = x
        · subst hwx; simp [upd]
        · rw [upd_ne _ _ _ _ hwx, upd_ne _ _ _ _ hwx]
          exact hη w (by simp [freeVarsFormula, hw, hwx])
      · intro w hw
        by_cases hwx : w = x
        · subst hwx; simp [updB]
        · rw [updB_ne _ _ _ _ hwx, updB_ne _ _ _ _ hwx]
          exact htag w (by simp [freeVarsFormula, hw, hwx])
  | ex y B ih =>
      simp only [V]
      refine or_congr ?_ ?_
      · refine forall_congr' fun v => forall_congr' fun b => forall_congr' fun _ => ?_
        apply ih
        · intro w hw
          by_cases hwy : w = y
          · subst hwy; simp [upd]
          · rw [upd_ne _ _ _ _ hwy, upd_ne _ _ _ _ hwy]
            exact hη w (by simp [freeVarsFormula, hw, hwy])
        · intro w hw
          by_cases hwy : w = y
          · subst hwy; simp [updB]
          · rw [updB_ne _ _ _ _ hwy, updB_ne _ _ _ _ hwy]
            exact htag w (by simp [freeVarsFormula, hw, hwy])
      · refine exists_congr fun w => ?_
        constructor
        · rintro ⟨hwy, hyd, htw, hB⟩
          have hw_free : w ∈ freeVarsFormula (.ex y B) := by
            subst hB
            simp [freeVarsFormula, Formula.eqForm, freeVarOccurrences, List.mem_eraseDups, hwy]
          exact ⟨hwy, hyd, by rw [← htag w hw_free]; exact htw, hB⟩
        · rintro ⟨hwy, hyd, htw, hB⟩
          have hw_free : w ∈ freeVarsFormula (.ex y B) := by
            subst hB
            simp [freeVarsFormula, Formula.eqForm, freeVarOccurrences, List.mem_eraseDups, hwy]
          exact ⟨hwy, hyd, by rw [htag w hw_free]; exact htw, hB⟩

private theorem V_upd_of_not_mem (η : Env) (tag : Var → Bool) {A : Formula} {x : Var}
    (v : Val x.ty) (b : Bool) (hx : x ∉ freeVarsFormula A) :
    V (upd η x v) (updB tag x b) A ↔ V η tag A :=
  V_eq_of_agree
    (fun w hw => upd_ne η x w v (fun h => hx (h ▸ hw)))
    (fun w hw => updB_ne tag x w b (fun h => hx (h ▸ hw)))

private theorem mem_freeVarsFormula_le_maxVarIdFormula {A : Formula} {v : Var}
    (hv : v ∈ freeVarsFormula A) : v.id ≤ maxVarIdFormula A := by
  induction A with
  | pred P rs =>
      simp only [freeVarsFormula, List.mem_eraseDups] at hv
      simp only [maxVarIdFormula]
      induction rs with
      | nil => simp at hv
      | cons r tl ih =>
          simp only [List.foldr_cons, List.mem_append] at hv
          simp only [maxVarIdList]
          rcases hv with h | h
          · exact le_trans (mem_freeVarOccurrences_le_maxVarId h) (Nat.le_max_left _ _)
          · exact le_trans (ih h) (Nat.le_max_right _ _)
  | existPred _ r =>
      simp only [freeVarsFormula, freeVars, List.mem_eraseDups] at hv
      exact mem_freeVarOccurrences_le_maxVarId hv
  | imp A B ihA ihB =>
      simp only [freeVarsFormula, List.mem_eraseDups, List.mem_append] at hv
      simp only [maxVarIdFormula]
      rcases hv with h | h
      · exact le_trans (ihA h) (Nat.le_max_left _ _)
      · exact le_trans (ihB h) (Nat.le_max_right _ _)
  | tensor A B ihA ihB =>
      simp only [freeVarsFormula, List.mem_eraseDups, List.mem_append] at hv
      simp only [maxVarIdFormula]
      rcases hv with h | h
      · exact le_trans (ihA h) (Nat.le_max_left _ _)
      · exact le_trans (ihB h) (Nat.le_max_right _ _)
  | conj A B ihA ihB =>
      simp only [freeVarsFormula, List.mem_eraseDups, List.mem_append] at hv
      simp only [maxVarIdFormula]
      rcases hv with h | h
      · exact le_trans (ihA h) (Nat.le_max_left _ _)
      · exact le_trans (ihB h) (Nat.le_max_right _ _)
  | disj A B ihA ihB =>
      simp only [freeVarsFormula, List.mem_eraseDups, List.mem_append] at hv
      simp only [maxVarIdFormula]
      rcases hv with h | h
      · exact le_trans (ihA h) (Nat.le_max_left _ _)
      · exact le_trans (ihB h) (Nat.le_max_right _ _)
  | all x B ih =>
      simp only [freeVarsFormula, List.mem_filter] at hv
      simp only [maxVarIdFormula]
      exact le_trans (ih hv.1) (Nat.le_max_right _ _)
  | ex x B ih =>
      simp only [freeVarsFormula, List.mem_filter] at hv
      simp only [maxVarIdFormula]
      exact le_trans (ih hv.1) (Nat.le_max_right _ _)

private theorem renameFreeVar_eq_var_iff {r : Term} {x y z : Var} :
    renameFreeVar r x y = .var z ↔
      (r = .var x ∧ z = y) ∨ (r = .var z ∧ z ≠ x) := by
  cases r with
  | var w =>
      dsimp only [renameFreeVar]
      by_cases hwx : w = x
      · subst hwx
        simp only [beq_self_eq_true, ↓reduceIte, Term.var.injEq, true_and, ne_eq]
        constructor
        · intro h; left; exact h.symm
        · rintro (rfl | ⟨rfl, hne⟩)
          · rfl
          · exact False.elim (hne rfl)
      · have hbeq : (w == x) = false := beq_false_of_ne hwx
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Term.var.injEq]
        constructor
        · intro h; subst h; right; exact ⟨rfl, hwx⟩
        · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
          · exact False.elim (hwx h1)
          · rfl
  | const _ => simp [renameFreeVar]
  | lam v body =>
      dsimp only [renameFreeVar]
      split_ifs <;> simp
  | app _ _ => simp [renameFreeVar]
  | iter _ _ => simp [renameFreeVar]

private theorem V_renameFreeVarFormula (η : Env) (tag : Var → Bool) (A : Formula)
    (x y : Var) (hty : y.ty = x.ty) (hy : y.id > maxVarIdFormula A) :
    V η tag (renameFreeVarFormula A x y) ↔ V (upd η x (hty ▸ η y)) (updB tag x (tag y)) A := by
  induction A generalizing η tag with
  | pred P rs =>
      cases P with
      | rel _ _ => simp [renameFreeVarFormula, V]
      | eq ρ =>
          cases rs with
          | nil => simp [renameFreeVarFormula, V]
          | cons r tl =>
              cases tl with
              | nil => simp [renameFreeVarFormula, V]
              | cons s tl2 =>
                  cases tl2 with
                  | nil =>
                      have hyr : y.id > maxVarId r := gt_max_left hy
                      have hys : y.id > maxVarId s := gt_max_left (gt_max_right hy)
                      simp only [renameFreeVarFormula, List.map_cons, List.map_nil, V]
                      rw [eval_renameFreeVar η r x y hty hyr ρ,
                          eval_renameFreeVar η s x y hty hys ρ]
                  | cons _ _ => simp [renameFreeVarFormula, V]
  | existPred _ _ => simp [renameFreeVarFormula, V]
  | imp A B ihA ihB =>
      simp only [renameFreeVarFormula, V]
      exact imp_congr (ihA η tag (gt_max_left hy)) (ihB η tag (gt_max_right hy))
  | tensor A B ihA ihB =>
      simp only [renameFreeVarFormula, V]
      exact and_congr (ihA η tag (gt_max_left hy)) (ihB η tag (gt_max_right hy))
  | conj A B ihA ihB =>
      simp only [renameFreeVarFormula, V]
      exact and_congr (ihA η tag (gt_max_left hy)) (ihB η tag (gt_max_right hy))
  | disj A B ihA ihB =>
      simp only [renameFreeVarFormula, V]
      exact or_congr (ihA η tag (gt_max_left hy)) (ihB η tag (gt_max_right hy))
  | all v B ih =>
      have hyB : y.id > maxVarIdFormula B := gt_max_right hy
      have hyv_gt : y.id > v.id := gt_max_left hy
      have hyv : y ≠ v := fun heq => by subst heq; exact Nat.lt_irrefl _ hyv_gt
      dsimp only [renameFreeVarFormula]
      by_cases hvx : v = x
      · subst hvx
        simp only [beq_self_eq_true, ↓reduceIte]
        exact (V_upd_of_not_mem η tag _ _ (by simp [freeVarsFormula])).symm
      · have hbeq : (v == x) = false := beq_false_of_ne hvx
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, V]
        refine forall_congr' fun u => forall_congr' fun b => forall_congr' fun _ => ?_
        rw [ih _ _ hyB, upd_ne _ _ _ _ hyv, updB_ne _ _ _ _ hyv,
            upd_comm _ hvx, updB_comm _ hvx]
  | ex v B ih =>
      have hyB : y.id > maxVarIdFormula B := gt_max_right hy
      have hyv_gt : y.id > v.id := gt_max_left hy
      have hyv : y ≠ v := fun heq => by subst heq; exact Nat.lt_irrefl _ hyv_gt
      dsimp only [renameFreeVarFormula]
      by_cases hvx : v = x
      · subst hvx
        simp only [beq_self_eq_true, ↓reduceIte]
        exact (V_upd_of_not_mem η tag _ _ (by simp [freeVarsFormula])).symm
      · have hbeq : (v == x) = false := beq_false_of_ne hvx
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, V]
        refine or_congr ?_ ?_
        · refine forall_congr' fun u => forall_congr' fun b => forall_congr' fun _ => ?_
          rw [ih _ _ hyB, upd_ne _ _ _ _ hyv, updB_ne _ _ _ _ hyv,
              upd_comm _ hvx, updB_comm _ hvx]
        · constructor
          · rintro ⟨w, hwv, hvd, htw, hEq⟩
            cases B with
            | pred P rs =>
                simp only [renameFreeVarFormula, Formula.eqForm, Formula.pred.injEq] at hEq
                rcases hEq with ⟨rfl, hrs⟩
                cases rs with
                | nil => simp at hrs
                | cons r₁ tl =>
                    cases tl with
                    | nil => simp at hrs
                    | cons r₂ tl2 =>
                        cases tl2 with
                        | nil =>
                            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hrs
                            have hr2 : r₂ = .var v := by
                              rcases renameFreeVar_eq_var_iff.mp hrs.2 with ⟨_, hvy⟩ | ⟨hr2, _⟩
                              · exact False.elim (hyv hvy.symm)
                              · exact hr2
                            subst hr2
                            rcases renameFreeVar_eq_var_iff.mp hrs.1 with ⟨rfl, rfl⟩ | ⟨rfl, hwx⟩
                            · exact ⟨x, Ne.symm hvx, hvd, by simp [updB_self, htw], rfl⟩
                            · exact ⟨w, hwv, hvd, by simp [updB_ne _ _ _ _ hwx, htw], rfl⟩
                        | cons _ _ => simp at hrs
            | existPred _ _ => simp [renameFreeVarFormula, Formula.eqForm] at hEq
            | imp _ _ => simp [renameFreeVarFormula, Formula.eqForm] at hEq
            | tensor _ _ => simp [renameFreeVarFormula, Formula.eqForm] at hEq
            | conj _ _ => simp [renameFreeVarFormula, Formula.eqForm] at hEq
            | disj _ _ => simp [renameFreeVarFormula, Formula.eqForm] at hEq
            | all _ _ => dsimp only [renameFreeVarFormula] at hEq; split_ifs at hEq <;> simp [Formula.eqForm] at hEq
            | ex _ _ => dsimp only [renameFreeVarFormula] at hEq; split_ifs at hEq <;> simp [Formula.eqForm] at hEq
          · rintro ⟨w, hwv, hvd, htw, rfl⟩
            have hbeq_v : (v == x) = false := beq_false_of_ne hvx
            by_cases hwx : w = x
            · subst hwx
              simp only [updB_self] at htw
              refine ⟨y, hyv, hvd, htw, ?_⟩
              simp [renameFreeVarFormula, Formula.eqForm, renameFreeVar, hbeq_v]
            · simp only [updB_ne _ _ _ _ hwx] at htw
              have hbeq_w : (w == x) = false := beq_false_of_ne hwx
              refine ⟨w, hwv, hvd, htw, ?_⟩
              simp [renameFreeVarFormula, Formula.eqForm, renameFreeVar, hbeq_w, hbeq_v]

private theorem substTerm_eq_var_iff {r : Term} {x z : Var} {s : Term} :
    substTerm r x s = .var z ↔
      (r = .var x ∧ s = .var z) ∨ (r = .var z ∧ z ≠ x) := by
  cases r with
  | var w =>
      simp only [substTerm]
      by_cases hwx : w = x
      · subst hwx
        simp only [beq_self_eq_true, ↓reduceIte, Term.var.injEq, true_and, ne_eq]
        constructor
        · intro h; left; exact h
        · rintro (h | ⟨rfl, hne⟩)
          · exact h
          · exact False.elim (hne rfl)
      · have hbeq : (w == x) = false := beq_false_of_ne hwx
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Term.var.injEq]
        constructor
        · intro h; subst h; right; exact ⟨rfl, hwx⟩
        · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
          · exact False.elim (hwx h1)
          · rfl
  | const _ => simp [substTerm]
  | lam _ _ => simp only [substTerm]; split_ifs <;> simp
  | app _ _ => simp [substTerm]
  | iter _ _ => simp [substTerm]

private theorem V_substFormula (η : Env) (tag : Var → Bool) (A : Formula)
    (x : Var) (s : Term) (hs : inferType s = some x.ty) :
    V η tag (substFormula A x s) ↔
      V (upd η x (eval η s x.ty)) (updB tag x (termTag tag s)) A := by
  induction A using WellFounded.induction (measure formulaSize).wf generalizing η tag x with
  | h A ih =>
    cases A with
    | pred P rs =>
        cases P with
        | rel _ _ => simp [substFormula, V]
        | eq ρ =>
            cases rs with
            | nil => simp [substFormula, V]
            | cons r tl =>
                cases tl with
                | nil => simp [substFormula, V]
                | cons t tl2 =>
                    cases tl2 with
                    | nil =>
                        simp only [substFormula, List.map_cons, List.map_nil, V]
                        rw [eval_substTerm η r x s hs ρ, eval_substTerm η t x s hs ρ]
                    | cons _ _ => simp [substFormula, V]
    | existPred _ _ => simp [substFormula, V]
    | imp B C =>
        have h1 : formulaSize B < formulaSize (.imp B C) := by simp [formulaSize]; try omega
        have h2 : formulaSize C < formulaSize (.imp B C) := by simp [formulaSize]; try omega
        simp only [substFormula, V]
        exact imp_congr (ih B h1 η tag x hs) (ih C h2 η tag x hs)
    | tensor B C =>
        have h1 : formulaSize B < formulaSize (.tensor B C) := by simp [formulaSize]; try omega
        have h2 : formulaSize C < formulaSize (.tensor B C) := by simp [formulaSize]; try omega
        simp only [substFormula, V]
        exact and_congr (ih B h1 η tag x hs) (ih C h2 η tag x hs)
    | conj B C =>
        have h1 : formulaSize B < formulaSize (.conj B C) := by simp [formulaSize]; try omega
        have h2 : formulaSize C < formulaSize (.conj B C) := by simp [formulaSize]; try omega
        simp only [substFormula, V]
        exact and_congr (ih B h1 η tag x hs) (ih C h2 η tag x hs)
    | disj B C =>
        have h1 : formulaSize B < formulaSize (.disj B C) := by simp [formulaSize]; try omega
        have h2 : formulaSize C < formulaSize (.disj B C) := by simp [formulaSize]; try omega
        simp only [substFormula, V]
        exact or_congr (ih B h1 η tag x hs) (ih C h2 η tag x hs)
    | all v B =>
        simp only [substFormula]
        by_cases hvx : v = x
        · subst hvx
          simp only [beq_self_eq_true, ↓reduceIte]
          exact (V_upd_of_not_mem η tag _ _ (by simp [freeVarsFormula])).symm
        · have hbeq : (v == x) = false := beq_false_of_ne hvx
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i hv_in_s
            set freshId := Nat.max (maxVarIdFormula B) (Nat.max (maxVarId s) x.id) + 1
            set v' : Var := ⟨freshId, v.ty⟩
            have hlt : formulaSize (renameFreeVarFormula B v v') < formulaSize (.all v B) := by
              simp [formulaSize, renameFreeVarFormula_size]
            have hv'gt_all : v'.id > Nat.max (maxVarIdFormula B) (Nat.max (maxVarId s) x.id) :=
              Nat.lt_succ_self _
            have hv'gt_B : v'.id > maxVarIdFormula B := gt_max_left hv'gt_all
            have hv'gt_sx : v'.id > Nat.max (maxVarId s) x.id := gt_max_right hv'gt_all
            have hv'gt_s : v'.id > maxVarId s := gt_max_left hv'gt_sx
            have hv'gt_x : v'.id > x.id := gt_max_right hv'gt_sx
            have hv'x : v' ≠ x := fun heq => by have := congrArg Var.id heq; omega
            have hv'_not_s : v' ∉ freeVarOccurrences s := fun hmem => by
              have := mem_freeVarOccurrences_le_maxVarId hmem; omega
            have hv'_not_B : v' ∉ freeVarsFormula B := fun hmem => by
              have := mem_freeVarsFormula_le_maxVarIdFormula hmem; omega
            have htermTag : ∀ b, termTag (updB tag v' b) s = termTag tag s := by
              intro b
              cases s with
              | var w =>
                  have hne : w ≠ v' := fun h => hv'_not_s (by rw [h]; simp [freeVarOccurrences])
                  simp [termTag, updB_ne _ _ _ _ hne]
              | _ => rfl
            simp only [V]
            refine forall_congr' fun u => forall_congr' fun b => forall_congr' fun _ => ?_
            rw [ih _ hlt (upd η v' u) (updB tag v' b) x hs]
            rw [eval_upd_of_not_mem η u hv'_not_s x.ty, htermTag b]
            rw [V_renameFreeVarFormula _ _ B v v' rfl hv'gt_B]
            rw [upd_ne _ x v' _ hv'x, upd_self, updB_ne _ x v' _ hv'x, updB_self]
            apply V_eq_of_agree
            · intro w hw
              have hne : w ≠ v' := fun h => hv'_not_B (h ▸ hw)
              by_cases hwv : w = v
              · subst hwv; simp [upd]
              · by_cases hwx : w = x
                · subst hwx; simp [upd, Ne.symm hvx]
                · simp [upd, hwv, hwx, hne]
            · intro w hw
              have hne : w ≠ v' := fun h => hv'_not_B (h ▸ hw)
              by_cases hwv : w = v
              · subst hwv; simp [updB]
              · by_cases hwx : w = x
                · subst hwx; simp [updB, Ne.symm hvx]
                · simp [updB, hwv, hwx, hne]
          · rename_i hv_not_s
            have hlt : formulaSize B < formulaSize (.all v B) := by simp [formulaSize]
            have htermTag : ∀ b, termTag (updB tag v b) s = termTag tag s := by
              intro b
              cases s with
              | var w =>
                  have hne : w ≠ v := fun h => hv_not_s (by subst h; simp [freeVarOccurrences])
                  simp [termTag, updB_ne _ _ _ _ hne]
              | _ => rfl
            simp only [V]
            refine forall_congr' fun u => forall_congr' fun b => forall_congr' fun _ => ?_
            rw [ih _ hlt (upd η v u) (updB tag v b) x hs]
            rw [eval_upd_of_not_mem η u hv_not_s x.ty, htermTag b]
            rw [upd_comm _ hvx, updB_comm _ hvx]
    | ex v B =>
        simp only [substFormula]
        by_cases hvx : v = x
        · subst hvx
          simp only [beq_self_eq_true, ↓reduceIte]
          exact (V_upd_of_not_mem η tag _ _ (by simp [freeVarsFormula])).symm
        · have hbeq : (v == x) = false := beq_false_of_ne hvx
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i hv_in_s
            set freshId := Nat.max (maxVarIdFormula B) (Nat.max (maxVarId s) x.id) + 1
            set v' : Var := ⟨freshId, v.ty⟩
            have hlt : formulaSize (renameFreeVarFormula B v v') < formulaSize (.ex v B) := by
              simp [formulaSize, renameFreeVarFormula_size]
            have hv'gt_all : v'.id > Nat.max (maxVarIdFormula B) (Nat.max (maxVarId s) x.id) :=
              Nat.lt_succ_self _
            have hv'gt_B : v'.id > maxVarIdFormula B := gt_max_left hv'gt_all
            have hv'gt_sx : v'.id > Nat.max (maxVarId s) x.id := gt_max_right hv'gt_all
            have hv'gt_s : v'.id > maxVarId s := gt_max_left hv'gt_sx
            have hv'gt_x : v'.id > x.id := gt_max_right hv'gt_sx
            have hv'x : v' ≠ x := fun heq => by have := congrArg Var.id heq; omega
            have hv'_not_s : v' ∉ freeVarOccurrences s := fun hmem => by
              have := mem_freeVarOccurrences_le_maxVarId hmem; omega
            have hv'_not_B : v' ∉ freeVarsFormula B := fun hmem => by
              have := mem_freeVarsFormula_le_maxVarIdFormula hmem; omega
            have htermTag : ∀ b, termTag (updB tag v' b) s = termTag tag s := by
              intro b
              cases s with
              | var w =>
                  have hne : w ≠ v' := fun h => hv'_not_s (by rw [h]; simp [freeVarOccurrences])
                  simp [termTag, updB_ne _ _ _ _ hne]
              | _ => rfl
            simp only [V]
            refine or_congr ?_ ?_
            · refine forall_congr' fun u => forall_congr' fun b => forall_congr' fun _ => ?_
              rw [ih _ hlt (upd η v' u) (updB tag v' b) x hs]
              rw [eval_upd_of_not_mem η u hv'_not_s x.ty, htermTag b]
              rw [V_renameFreeVarFormula _ _ B v v' rfl hv'gt_B]
              rw [upd_ne _ x v' _ hv'x, upd_self, updB_ne _ x v' _ hv'x, updB_self]
              apply V_eq_of_agree
              · intro w hw
                have hne : w ≠ v' := fun h => hv'_not_B (h ▸ hw)
                by_cases hwv : w = v
                · subst hwv; simp [upd]
                · by_cases hwx : w = x
                  · subst hwx; simp [upd, Ne.symm hvx]
                  · simp [upd, hwv, hwx, hne]
              · intro w hw
                have hne : w ≠ v' := fun h => hv'_not_B (h ▸ hw)
                by_cases hwv : w = v
                · subst hwv; simp [updB]
                · by_cases hwx : w = x
                  · subst hwx; simp [updB, Ne.symm hvx]
                  · simp [updB, hwv, hwx, hne]
            · constructor
              · rintro ⟨w, hwv', hv'd, htw, hEq⟩
                have hvd : v.ty = .diamond := hv'd
                cases B with
                | pred P rs =>
                    simp only [renameFreeVarFormula, substFormula, Formula.eqForm, Formula.pred.injEq] at hEq
                    rcases hEq with ⟨rfl, hrs⟩
                    cases rs with
                    | nil => simp at hrs
                    | cons r₁ tl =>
                        cases tl with
                        | nil => simp at hrs
                        | cons r₂ tl2 =>
                            cases tl2 with
                            | nil =>
                                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hrs
                                have hv'r2 : v'.id > maxVarId r₂ := gt_max_left (gt_max_right hv'gt_B)
                                have hs2 := substTerm_eq_var_iff.mp hrs.2
                                have hren2 : renameFreeVar r₂ v v' = .var v' := by
                                  rcases hs2 with ⟨_, hsv'⟩ | ⟨hr, _⟩
                                  · exfalso; exact hv'_not_s (by rw [hsv']; simp [freeVarOccurrences])
                                  · exact hr
                                have hr2 : r₂ = .var v := by
                                  rcases renameFreeVar_eq_var_iff.mp hren2 with ⟨hr2, _⟩ | ⟨hr2, _⟩
                                  · exact hr2
                                  · exfalso; rw [hr2] at hv'r2; simp [maxVarId] at hv'r2
                                rcases substTerm_eq_var_iff.mp hrs.1 with ⟨hren1, hsw⟩ | ⟨hren1, hwx⟩
                                · have hr1 : r₁ = .var x := by
                                    rcases renameFreeVar_eq_var_iff.mp hren1 with ⟨_, hxv'⟩ | ⟨hr1, _⟩
                                    · exact False.elim (hv'x hxv'.symm)
                                    · exact hr1
                                  refine ⟨x, Ne.symm hvx, hvd, ?_, by rw [hr1, hr2]; rfl⟩
                                  rw [updB_self, hsw]; exact htw
                                · rcases renameFreeVar_eq_var_iff.mp hren1 with ⟨_, hwv'eq⟩ | ⟨hr1, hwv⟩
                                  · exact False.elim (hwv' hwv'eq)
                                  · exact ⟨w, hwv, hvd, by rw [updB_ne _ _ _ _ hwx]; exact htw, by rw [hr1, hr2]; rfl⟩
                            | cons _ _ => simp at hrs
                | existPred _ _ => simp [renameFreeVarFormula, substFormula, Formula.eqForm] at hEq
                | imp _ _ => simp [renameFreeVarFormula, substFormula, Formula.eqForm] at hEq
                | tensor _ _ => simp [renameFreeVarFormula, substFormula, Formula.eqForm] at hEq
                | conj _ _ => simp [renameFreeVarFormula, substFormula, Formula.eqForm] at hEq
                | disj _ _ => simp [renameFreeVarFormula, substFormula, Formula.eqForm] at hEq
                | all _ _ => dsimp only [renameFreeVarFormula] at hEq; split_ifs at hEq <;> (simp only [substFormula] at hEq; split_ifs at hEq <;> simp [Formula.eqForm] at hEq)
                | ex _ _ => dsimp only [renameFreeVarFormula] at hEq; split_ifs at hEq <;> (simp only [substFormula] at hEq; split_ifs at hEq <;> simp [Formula.eqForm] at hEq)
              · rintro ⟨w, hwv, hvd, htw, hBeq⟩
                have hbeq_v' : (v' == x) = false := beq_false_of_ne hv'x
                by_cases hwx : w = x
                · rw [hwx, updB_self] at htw
                  rw [hwx] at hBeq hwv
                  cases s with
                  | var u =>
                      have huv' : u ≠ v' := fun h => hv'_not_s (by rw [h]; simp [freeVarOccurrences])
                      refine ⟨u, huv', hvd, htw, ?_⟩
                      have hbeq_xv : (x == v) = false := beq_false_of_ne (Ne.symm hvx)
                      rw [hBeq]
                      simp [renameFreeVarFormula, substFormula, Formula.eqForm, renameFreeVar, substTerm, hbeq_xv, hbeq_v']
                  | const _ => simp [termTag] at htw
                  | lam _ _ => simp [termTag] at htw
                  | app _ _ => simp [termTag] at htw
                  | iter _ _ => simp [termTag] at htw
                · simp only [updB_ne _ _ _ _ hwx] at htw
                  have hbeq_wv : (w == v) = false := beq_false_of_ne hwv
                  have hbeq_wx : (w == x) = false := beq_false_of_ne hwx
                  have hw_gt : v'.id > w.id := by
                    rw [hBeq] at hv'gt_B; exact gt_max_left hv'gt_B
                  have hwv' : w ≠ v' := fun h => by rw [h] at hw_gt; exact Nat.lt_irrefl _ hw_gt
                  refine ⟨w, hwv', hvd, htw, ?_⟩
                  rw [hBeq]
                  simp [renameFreeVarFormula, substFormula, Formula.eqForm, renameFreeVar, substTerm, hbeq_wv, hbeq_wx, hbeq_v']
          · rename_i hv_not_s
            have hlt : formulaSize B < formulaSize (.ex v B) := by simp [formulaSize]
            have htermTag : ∀ b, termTag (updB tag v b) s = termTag tag s := by
              intro b
              cases s with
              | var w =>
                  have hne : w ≠ v := fun h => hv_not_s (by subst h; simp [freeVarOccurrences])
                  simp [termTag, updB_ne _ _ _ _ hne]
              | _ => rfl
            simp only [V]
            refine or_congr ?_ ?_
            · refine forall_congr' fun u => forall_congr' fun b => forall_congr' fun _ => ?_
              rw [ih _ hlt (upd η v u) (updB tag v b) x hs]
              rw [eval_upd_of_not_mem η u hv_not_s x.ty, htermTag b]
              rw [upd_comm _ hvx, updB_comm _ hvx]
            · constructor
              · rintro ⟨w, hwv, hvd, htw, hEq⟩
                cases B with
                | pred P rs =>
                    simp only [substFormula, Formula.eqForm, Formula.pred.injEq] at hEq
                    rcases hEq with ⟨rfl, hrs⟩
                    cases rs with
                    | nil => simp at hrs
                    | cons r₁ tl =>
                        cases tl with
                        | nil => simp at hrs
                        | cons r₂ tl2 =>
                            cases tl2 with
                            | nil =>
                                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hrs
                                have hr2 : r₂ = .var v := by
                                  rcases substTerm_eq_var_iff.mp hrs.2 with ⟨_, hsv⟩ | ⟨hr2, _⟩
                                  · exfalso; exact hv_not_s (by rw [hsv]; simp [freeVarOccurrences])
                                  · exact hr2
                                subst hr2
                                rcases substTerm_eq_var_iff.mp hrs.1 with ⟨rfl, hsw⟩ | ⟨rfl, hwx⟩
                                · refine ⟨x, Ne.symm hvx, hvd, ?_, rfl⟩
                                  rw [updB_self, hsw]; exact htw
                                · exact ⟨w, hwv, hvd, by rw [updB_ne _ _ _ _ hwx]; exact htw, rfl⟩
                            | cons _ _ => simp at hrs
                | existPred _ _ => simp [substFormula, Formula.eqForm] at hEq
                | imp _ _ => simp [substFormula, Formula.eqForm] at hEq
                | tensor _ _ => simp [substFormula, Formula.eqForm] at hEq
                | conj _ _ => simp [substFormula, Formula.eqForm] at hEq
                | disj _ _ => simp [substFormula, Formula.eqForm] at hEq
                | all _ _ => simp only [substFormula] at hEq; split_ifs at hEq <;> simp [Formula.eqForm] at hEq
                | ex _ _ => simp only [substFormula] at hEq; split_ifs at hEq <;> simp [Formula.eqForm] at hEq
              · rintro ⟨w, hwv, hvd, htw, rfl⟩
                by_cases hwx : w = x
                · subst hwx
                  simp only [updB_self] at htw
                  cases s with
                  | var u =>
                      have huv : u ≠ v := fun h => hv_not_s (by subst h; simp [freeVarOccurrences])
                      refine ⟨u, huv, hvd, htw, ?_⟩
                      simp [substFormula, Formula.eqForm, substTerm, hbeq]
                  | const _ => simp [termTag] at htw
                  | lam _ _ => simp [termTag] at htw
                  | app _ _ => simp [termTag] at htw
                  | iter _ _ => simp [termTag] at htw
                · simp only [updB_ne _ _ _ _ hwx] at htw
                  have hbeq_wx : (w == x) = false := beq_false_of_ne hwx
                  refine ⟨w, hwv, hvd, htw, ?_⟩
                  simp [substFormula, Formula.eqForm, substTerm, hbeq_wx, hbeq]

private theorem V_eqChainImp_true {η : Env} {tag : Var → Bool}
    (ρs : List Ty) (xs ys : List Term) {B : Formula} (hB : V η tag B) :
    V η tag (eqChainImp ρs xs ys B) := by
  induction ρs generalizing xs ys with
  | nil => simpa [eqChainImp] using hB
  | cons ρ ρs ih =>
      cases xs with
      | nil => simpa [eqChainImp] using hB
      | cons x xs =>
          cases ys with
          | nil => simpa [eqChainImp] using hB
          | cons y ys =>
              intro _
              exact ih xs ys

private theorem V_axiom {η : Env} {tag : Var → Bool} (hinv : Inv η tag)
    {c : CoreAxiom} (hc : c.IsValid) : V η tag c.formula := by
  rcases hc with ⟨hside, _⟩
  cases c with
  | ax3 A B C => intro hCA hCB hC; exact ⟨hCA hC, hCB hC⟩
  | ax4_left A₀ A₁ => intro h; exact h.1
  | ax4_right A₀ A₁ => intro h; exact h.2
  | ax5 A B => intro hA hB; exact ⟨hA, hB⟩
  | ax6 A B C => intro hAB h; exact h hAB.1 hAB.2
  | ax7_left A₀ A₁ => intro h; exact Or.inl h
  | ax7_right A₀ A₁ => intro h; exact Or.inr h
  | ax8 A B C => rintro ⟨hAC, hBC⟩ (hA | hB); exact hAC hA; exact hBC hB
  | ax9 x A => intro hAll; exact Or.inl hAll
  | ax10 x A B =>
      simp only [CoreAxiom.SideConditions] at hside
      rintro (hAll | ⟨w, hwx, hxd, htw, rfl⟩) hImp
      · have hA := hAll (defaultVal x.ty) false (by intro h; simp at h)
        have hB := hImp (defaultVal x.ty) false (by intro h; simp at h) hA
        exact (V_upd_of_not_mem η tag _ _ hside).mp hB
      · obtain ⟨hwd, hwv⟩ := hinv w htw
        let hx_val : Val x.ty := castVal (ρ := .diamond) true
        have hok : TagOk x hx_val true := fun _ => ⟨hxd, by
          have hcc := castVal_castVal (ρ := .diamond) (σ := x.ty) (τ := .diamond) hxd.symm (true : Val .diamond)
          exact hcc.trans (castVal_self (ρ := .diamond) true)⟩
        have hEq : V (upd η x hx_val) (updB tag x true) (Formula.eqForm .diamond (.var w) (.var x)) := by
          simp only [V, Formula.eqForm]
          have hw_eval : eval (upd η x hx_val) (.var w) .diamond = true := by
            rw [eval_eq_of_agree (η₂ := η) (fun u hu => by
              simp [freeVarOccurrences] at hu; subst hu; exact upd_ne _ _ _ _ hwx)]
            have hew : eval η (.var w) .diamond = castVal (σ := .diamond) (η w) := by
              simp [eval, inferType, hwd, evalRaw]
            rw [hew]; exact hwv
          have hx_eval : eval (upd η x hx_val) (.var x) .diamond = true := by
            have hex : eval (upd η x hx_val) (.var x) .diamond = castVal (σ := .diamond) hx_val := by
              simp [eval, inferType, hxd, evalRaw, upd_self]
            rw [hex]; exact (hok rfl).2
          rw [hw_eval, hx_eval]
        have hB := hImp hx_val true hok hEq
        exact (V_upd_of_not_mem η tag _ _ hside).mp hB
  | ax11 P rs =>
      intro hbot
      simp only [V, Formula.bot, Formula.eqForm, Term.tt, Term.ff, Ty.bool] at hbot
      have h1 : eval η (.app (.const (.inl .unit .unit)) (.const .eps)) (.sum .unit .unit) = Sum.inl () := by
        rw [eval_app (rfl : inferType (.const (.inl .unit .unit)) = _) (rfl : inferType (.const .eps) = _),
            eval_inl, eval_eps]
        rfl
      have h2 : eval η (.app (.const (.inr .unit .unit)) (.const .eps)) (.sum .unit .unit) = Sum.inr () := by
        rw [eval_app (rfl : inferType (.const (.inr .unit .unit)) = _) (rfl : inferType (.const .eps) = _),
            eval_inr, eval_eps]
        rfl
      rw [h1, h2] at hbot
      cases hbot
  | ax12_refl ρ r => rfl
  | ax12_symm ρ r s => intro h; exact h.symm
  | ax12_trans ρ r s t => intro h1 h2; exact h1.trans h2
  | ax13 ρ r r' =>
      simp only [CoreAxiom.SideConditions] at hside
      exact eval_axiomConvEq hside
  | ax14 ρ σ f g x y =>
      simp only [CoreAxiom.SideConditions] at hside
      rcases hside with ⟨hf, hg, hx, hy⟩
      intro hfg hxy
      simp only [V, Formula.eqForm] at hfg hxy ⊢
      rw [eval_app (inferType_of_weaklyTyped hf) (inferType_of_weaklyTyped hx),
          eval_app (inferType_of_weaklyTyped hg) (inferType_of_weaklyTyped hy),
          hfg, hxy]
  | ax15 P xs ys =>
      simp only [CoreAxiom.SideConditions] at hside
      rcases hside with ⟨hxs, hys⟩
      cases P with
      | rel _ _ =>
          exact V_eqChainImp_true _ xs ys (fun _ => trivial)
      | eq ρ =>
          cases hxs with
          | cons hx1 hxs' =>
              cases hxs' with
              | cons hx2 hxs'' =>
                  cases hxs'' with
                  | nil =>
                      cases hys with
                      | cons hy1 hys' =>
                          cases hys' with
                          | cons hy2 hys'' =>
                              cases hys'' with
                              | nil =>
                                  intro h1 h2 h12
                                  simp only [V, Formula.eqForm] at h1 h2 h12 ⊢
                                  exact h1.symm.trans (h12.trans h2)
  | ax16 ρ x y => intro _ _; trivial
  | ax17 x =>
      show eval η x .unit = eval η (.const .eps) .unit
      exact Subsingleton.elim (α := Unit) _ _
  | ax18 ρ σ x f g =>
      simp only [CoreAxiom.SideConditions] at hside
      rcases hside with ⟨hxty, hxf, hxg, hf, hg⟩
      intro hall
      simp only [V, Formula.eqForm]
      have hxf' : x ∉ freeVarOccurrences f := fun h => hxf (List.mem_eraseDups.mpr h)
      have hxg' : x ∉ freeVarOccurrences g := fun h => hxg (List.mem_eraseDups.mpr h)
      funext v
      have hspec := hall (castVal (ρ := ρ) v) false (by intro h; simp at h)
      simp only [V, Formula.eqForm] at hspec
      have hfx : inferType (.var x) = some ρ := by simp [inferType, hxty]
      rw [eval_app (inferType_of_weaklyTyped hf) hfx,
          eval_app (inferType_of_weaklyTyped hg) hfx,
          eval_upd_of_not_mem _ _ hxf', eval_upd_of_not_mem _ _ hxg'] at hspec
      have hv_eq : eval (upd η x (castVal (ρ := ρ) v)) (.var x) ρ = v := by
        have he : eval (upd η x (castVal (ρ := ρ) v)) (.var x) ρ = castVal (σ := ρ) (castVal (ρ := ρ) (σ := x.ty) v) := by
          simp [eval, inferType, hxty, evalRaw, upd_self]
        rw [he, castVal_castVal hxty.symm, castVal_self]
      rw [hv_eq] at hspec
      exact hspec
  | ax19 ρ σ z z' =>
      simp only [CoreAxiom.SideConditions] at hside
      rcases hside with ⟨hz, hz'⟩
      rintro ⟨hfst, hsnd⟩
      simp only [V, Formula.eqForm] at hfst hsnd ⊢
      rw [eval_app (rfl : inferType (.const (.fst ρ σ)) = _) (inferType_of_weaklyTyped hz),
          eval_app (rfl : inferType (.const (.fst ρ σ)) = _) (inferType_of_weaklyTyped hz'),
          eval_fst] at hfst
      rw [eval_app (rfl : inferType (.const (.snd ρ σ)) = _) (inferType_of_weaklyTyped hz),
          eval_app (rfl : inferType (.const (.snd ρ σ)) = _) (inferType_of_weaklyTyped hz'),
          eval_snd] at hsnd
      exact Prod.ext hfst hsnd
  | ax20_imp _ _ _ _ => intro _ _ _ _ _; trivial
  | ax20_mpr _ _ _ _ => intro _; trivial
  | ax21_imp _ _ _ => intro _; exact ⟨trivial, trivial⟩
  | ax21_mpr _ _ _ => intro _; trivial
  | ax22 _ => trivial
  | ax23 ρ σ x y z A =>
      simp only [CoreAxiom.SideConditions] at hside
      rcases hside with ⟨hxty, hyty, hzty, hxy, hxz, hyz, hxA, hyA⟩
      intro hstep v b hbok _
      have hbf : b = false := by
        cases b with
        | false => rfl
        | true =>
            obtain ⟨hzd, _⟩ := hbok rfl
            rw [hzty] at hzd; cases hzd
      subst hbf
      let hv_pair : Val (.tensor ρ σ) := castVal v
      have hsp := hstep (castVal (ρ := ρ) hv_pair.1) false (by intro h; simp at h)
                        (castVal (ρ := σ) hv_pair.2) false (by intro h; simp at h) trivial trivial
      have hpair_ty : inferType (.app (.app (.const (.tensorIntro ρ σ)) (.var x)) (.var y)) = some z.ty := by
        simp [inferType, Const.ty, hxty, hyty, hzty]
      rw [V_substFormula _ _ A z _ hpair_ty] at hsp
      have htag_pair : termTag (updB (updB tag x false) y false)
          (.app (.app (.const (.tensorIntro ρ σ)) (.var x)) (.var y)) = false := rfl
      rw [htag_pair] at hsp
      have heval_pair : eval (upd (upd η x (castVal (ρ := ρ) hv_pair.1)) y (castVal (ρ := σ) hv_pair.2))
          (.app (.app (.const (.tensorIntro ρ σ)) (.var x)) (.var y)) z.ty = v := by
        rcases x with ⟨xid, xty⟩; rcases y with ⟨yid, yty⟩; rcases z with ⟨zid, zty⟩
        dsimp only at hxty hyty hzty
        subst hxty; subst hyty; subst hzty
        simp only [castVal_self]
        have h1 : inferType (.const (.tensorIntro xty yty)) = some (.lolli xty (.lolli yty (.tensor xty yty))) := rfl
        have h2 : inferType (.app (.const (.tensorIntro xty yty)) (.var ⟨xid, xty⟩)) = some (.lolli yty (.tensor xty yty)) := by
          simp [inferType, Const.ty]
        rw [eval_app h2 (rfl : inferType (.var ⟨yid, yty⟩) = _),
            eval_app h1 (rfl : inferType (.var ⟨xid, xty⟩) = _),
            eval_tensorIntro, eval_var, eval_var, upd_self, upd_ne _ _ _ _ hxy, upd_self]
        dsimp only [hv_pair]
        rw [castVal_self]
        exact Prod.ext rfl rfl
      rw [heval_pair] at hsp
      refine (V_eq_of_agree ?_ ?_).mp hsp
      · intro w hw
        have hwx : w ≠ x := fun h => hxA (h ▸ hw)
        have hwy : w ≠ y := fun h => hyA (h ▸ hw)
        by_cases hwz : w = z
        · subst hwz; simp [upd]
        · simp [upd, hwz, hwx, hwy]
      · intro w hw
        have hwx : w ≠ x := fun h => hxA (h ▸ hw)
        have hwy : w ≠ y := fun h => hyA (h ▸ hw)
        by_cases hwz : w = z
        · subst hwz; simp [updB]
        · simp [updB, hwz, hwx, hwy]
  | ax24 ρ σ x y z A =>
      simp only [CoreAxiom.SideConditions] at hside
      rcases hside with ⟨hxty, hyty, hzty, hxz, hyz, hxA, hyA⟩
      rintro ⟨hl, hr⟩ v b hbok _
      have hbf : b = false := by
        cases b with
        | false => rfl
        | true =>
            obtain ⟨hzd, _⟩ := hbok rfl
            rw [hzty] at hzd; cases hzd
      subst hbf
      rcases z with ⟨zid, zty⟩; dsimp only at hzty; subst hzty
      cases v with
      | inl vx =>
          have hsp := hl (castVal (ρ := ρ) vx) false (by intro h; simp at h) trivial
          have hinl_ty : inferType (.app (.const (.inl ρ σ)) (.var x)) = some (.sum ρ σ) := by
            simp [inferType, Const.ty, hxty]
          rw [V_substFormula _ _ A ⟨zid, .sum ρ σ⟩ _ hinl_ty] at hsp
          have heval_inl : eval (upd η x (castVal (ρ := ρ) vx)) (.app (.const (.inl ρ σ)) (.var x)) (.sum ρ σ) = Sum.inl vx := by
            rcases x with ⟨xid, xty⟩; dsimp only at hxty; subst hxty
            simp only [castVal_self]
            rw [eval_app (rfl : inferType (.const (.inl xty σ)) = _) (rfl : inferType (.var ⟨xid, xty⟩) = _),
                eval_inl, eval_var, upd_self]
          rw [heval_inl] at hsp
          refine (V_eq_of_agree ?_ ?_).mp hsp
          · intro w hw
            have hwx : w ≠ x := fun h => hxA (h ▸ hw)
            by_cases hwz : w = ⟨zid, .sum ρ σ⟩
            · subst hwz; simp [upd]; rfl
            · simp [upd, hwz, hwx]
          · intro w hw
            have hwx : w ≠ x := fun h => hxA (h ▸ hw)
            by_cases hwz : w = ⟨zid, .sum ρ σ⟩
            · subst hwz; simp [updB, termTag]
            · simp [updB, hwz, hwx]
      | inr vy =>
          have hsp := hr (castVal (ρ := σ) vy) false (by intro h; simp at h) trivial
          have hinr_ty : inferType (.app (.const (.inr ρ σ)) (.var y)) = some (.sum ρ σ) := by
            simp [inferType, Const.ty, hyty]
          rw [V_substFormula _ _ A ⟨zid, .sum ρ σ⟩ _ hinr_ty] at hsp
          have heval_inr : eval (upd η y (castVal (ρ := σ) vy)) (.app (.const (.inr ρ σ)) (.var y)) (.sum ρ σ) = Sum.inr vy := by
            rcases y with ⟨yid, yty⟩; dsimp only at hyty; subst hyty
            simp only [castVal_self]
            rw [eval_app (rfl : inferType (.const (.inr ρ yty)) = _) (rfl : inferType (.var ⟨yid, yty⟩) = _),
                eval_inr, eval_var, upd_self]
          rw [heval_inr] at hsp
          refine (V_eq_of_agree ?_ ?_).mp hsp
          · intro w hw
            have hwy : w ≠ y := fun h => hyA (h ▸ hw)
            by_cases hwz : w = ⟨zid, .sum ρ σ⟩
            · subst hwz; simp [upd]; rfl
            · simp [upd, hwz, hwy]
          · intro w hw
            have hwy : w ≠ y := fun h => hyA (h ▸ hw)
            by_cases hwz : w = ⟨zid, .sum ρ σ⟩
            · subst hwz; simp [updB, termTag]
            · simp [updB, hwz, hwy]
  | ax25 _ _ _ => intro h; exact h trivial

private theorem V_derives {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula}
    (hd : Derives Δ Γ M A) :
    ∀ {η : Env} {tag : Var → Bool}, Inv η tag →
      (∀ u ∈ Δ ++ Γ, V η tag u.formula) → V η tag A := by
  induction hd with
  | assumption Δ Γ Γ' u _ hU _ =>
      intro η tag _ hctx
      exact hctx u (List.mem_append.mpr (Or.inr ((hU.2.2 u).mpr (Or.inr (List.mem_singleton_self u)))))
  | axiomRule Δ Γ c _ _ hc =>
      intro η tag hinv _
      exact V_axiom hinv hc
  | impIntro hU _ ih =>
      intro η tag hinv hctx hA
      apply ih hinv
      intro w hw
      rcases List.mem_append.mp hw with hΔ | hΓ'
      · exact hctx w (List.mem_append.mpr (Or.inl hΔ))
      · rcases (hU.2.2 w).mp hΓ' with hΓ | hwu
        · exact hctx w (List.mem_append.mpr (Or.inr hΓ))
        · rw [List.mem_singleton.mp hwu]; exact hA
  | impElim hU _ _ ih1 ih2 =>
      intro η tag hinv hctx
      have h1 := ih1 hinv (fun w hw => by
        rcases List.mem_append.mp hw with hΔ | hΓ1
        · exact hctx w (List.mem_append.mpr (Or.inl hΔ))
        · exact hctx w (List.mem_append.mpr (Or.inr ((hU.2.2 w).mpr (Or.inl hΓ1)))))
      have h2 := ih2 hinv (fun w hw => by
        rcases List.mem_append.mp hw with hΔ | hΓ2
        · exact hctx w (List.mem_append.mpr (Or.inl hΔ))
        · exact hctx w (List.mem_append.mpr (Or.inr ((hU.2.2 w).mpr (Or.inr hΓ2)))))
      exact h1 h2
  | allIntro x _ hvc ih =>
      intro η tag hinv hctx v b hbok
      apply ih (inv_upd hinv hbok)
      intro w hw
      have hx_not : x ∉ freeVarsFormula w.formula := by
        rcases List.mem_append.mp hw with hΔ | hΓ
        · exact hvc.1 w hΔ
        · exact hvc.2 w hΓ
      exact (V_upd_of_not_mem η tag v b hx_not).mpr (hctx w hw)
  | allElim r _ hr ih =>
      intro η tag hinv hctx
      have hAll := ih hinv hctx
      have hr' := inferType_of_weaklyTyped hr
      have hok := tagOk_termTag hinv hr'
      exact (V_substFormula η tag _ _ r hr').mpr (hAll (eval η r _) (termTag tag r) hok)
  | passification hUΓ hUΔ _ _ ih =>
      intro η tag hinv hctx
      apply ih hinv
      intro w hw
      rcases List.mem_append.mp hw with hΔ | hΓ'
      · exact hctx w (List.mem_append.mpr (Or.inl ((hUΔ.2.2 w).mpr (Or.inl hΔ))))
      · rcases (hUΓ.2.2 w).mp hΓ' with hwu | hΓ
        · exact hctx w (List.mem_append.mpr (Or.inl ((hUΔ.2.2 w).mpr (Or.inr hwu))))
        · exact hctx w (List.mem_append.mpr (Or.inr hΓ))
  | contraction hform _ hUΔ hUΓ _ ih =>
      intro η tag hinv hctx
      apply ih hinv
      intro w hw
      rcases List.mem_append.mp hw with hΔ' | hΓ'
      · rcases (hUΔ.2.2 w).mp hΔ' with hwu | hΔ
        · rw [List.mem_singleton.mp hwu, hform]
          exact hctx _ (List.mem_append.mpr (Or.inr ((hUΓ.2.2 _).mpr (Or.inl (List.mem_singleton_self _)))))
        · exact hctx w (List.mem_append.mpr (Or.inl hΔ))
      · exact hctx w (List.mem_append.mpr (Or.inr hΓ'))
  | listInd τ t p x l A hpty hxty hlty hpx hpl hxl hpA hxA ht _ _ _ ihM =>
      intro η tag hinv hctx hbase
      have hstep := ihM hinv (fun w hw => by
        simp only [List.append_nil] at hw
        exact hctx w (List.mem_append.mpr (Or.inl hw)))
      rcases p with ⟨pid, pty⟩; rcases x with ⟨xid, xty⟩; rcases l with ⟨lid, lty⟩
      dsimp only at hpty hxty hlty
      subst hpty; subst hxty; subst hlty
      have hnil_ty : inferType (.const (.nil xty)) = some (.list xty) := rfl
      have ht_ty : inferType t = some (.list xty) := inferType_of_weaklyTyped ht
      rw [V_substFormula η tag A ⟨lid, .list xty⟩ (.const (.nil xty)) hnil_ty] at hbase
      rw [V_substFormula η tag A ⟨lid, .list xty⟩ t ht_ty]
      have htag_t : termTag tag t = false := by
        cases h : termTag tag t with
        | false => rfl
        | true =>
            have hok := tagOk_termTag (x := ⟨lid, .list xty⟩) hinv ht_ty
            obtain ⟨hld, _⟩ := hok h
            cases hld
      rw [htag_t]
      have hnil_val : eval η (.const (.nil xty)) (.list xty) = [] := eval_nil η xty
      rw [hnil_val] at hbase
      have htag_nil : termTag tag (.const (.nil xty)) = false := rfl
      rw [htag_nil] at hbase
      have hall_l : ∀ xs : List (Bool × Val xty), V (upd η ⟨lid, .list xty⟩ xs) (updB tag ⟨lid, .list xty⟩ false) A := by
        intro xs
        induction xs with
        | nil => exact hbase
        | cons hd tl ihxs =>
            rcases hd with ⟨d, vx⟩
            have hsp := hstep d false (by intro h; simp at h)
                              vx false (by intro h; simp at h)
                              tl false (by intro h; simp at h) trivial trivial
            have hpre : V (upd (upd (upd η ⟨pid, .diamond⟩ d) ⟨xid, xty⟩ vx) ⟨lid, .list xty⟩ tl)
                          (updB (updB (updB tag ⟨pid, .diamond⟩ false) ⟨xid, xty⟩ false) ⟨lid, .list xty⟩ false) A := by
              refine (V_eq_of_agree ?_ ?_).mpr ihxs
              · intro w hw
                have hwp : w ≠ ⟨pid, .diamond⟩ := fun h => hpA (h ▸ hw)
                have hwx : w ≠ ⟨xid, xty⟩ := fun h => hxA (h ▸ hw)
                by_cases hwl : w = ⟨lid, .list xty⟩
                · subst hwl; simp [upd]; rfl
                · simp [upd, hwl, hwp, hwx]
              · intro w hw
                have hwp : w ≠ ⟨pid, .diamond⟩ := fun h => hpA (h ▸ hw)
                have hwx : w ≠ ⟨xid, xty⟩ := fun h => hxA (h ▸ hw)
                by_cases hwl : w = ⟨lid, .list xty⟩
                · subst hwl; simp [updB]
                · simp [updB, hwl, hwp, hwx]
            have hpost := hsp hpre
            have hcons_ty : inferType (.app (.app (.app (.const (.cons xty)) (.var ⟨pid, .diamond⟩)) (.var ⟨xid, xty⟩)) (.var ⟨lid, .list xty⟩)) = some (.list xty) := by
              simp [inferType, Const.ty]
            rw [V_substFormula _ _ A ⟨lid, .list xty⟩ _ hcons_ty] at hpost
            have heval_cons : eval (upd (upd (upd η ⟨pid, .diamond⟩ d) ⟨xid, xty⟩ vx) ⟨lid, .list xty⟩ tl)
                (.app (.app (.app (.const (.cons xty)) (.var ⟨pid, .diamond⟩)) (.var ⟨xid, xty⟩)) (.var ⟨lid, .list xty⟩)) (.list xty) = (d, vx) :: tl := by
              have h0 : inferType (.const (.cons xty)) = some (.lolli .diamond (.lolli xty (.lolli (.list xty) (.list xty)))) := rfl
              have h1 : inferType (.app (.const (.cons xty)) (.var ⟨pid, .diamond⟩)) = some (.lolli xty (.lolli (.list xty) (.list xty))) := by
                simp [inferType, Const.ty]
              have h2 : inferType (.app (.app (.const (.cons xty)) (.var ⟨pid, .diamond⟩)) (.var ⟨xid, xty⟩)) = some (.lolli (.list xty) (.list xty)) := by
                simp [inferType, Const.ty]
              rw [eval_app h2 (rfl : inferType (.var ⟨lid, .list xty⟩) = _),
                  eval_app h1 (rfl : inferType (.var ⟨xid, xty⟩) = _),
                  eval_app h0 (rfl : inferType (.var ⟨pid, .diamond⟩) = _),
                  eval_cons]
              change ((eval _ (.var ⟨pid, .diamond⟩) .diamond, eval _ (.var ⟨xid, xty⟩) xty) ::
                eval _ (.var ⟨lid, .list xty⟩) (.list xty)) = (d, vx) :: tl
              have hp_v : eval (upd (upd (upd η ⟨pid, .diamond⟩ d) ⟨xid, xty⟩ vx) ⟨lid, .list xty⟩ tl) (.var ⟨pid, .diamond⟩) .diamond = d := by
                simp [eval, inferType, evalRaw, upd, hpl, hpx, castVal]; rfl
              have hx_v : eval (upd (upd (upd η ⟨pid, .diamond⟩ d) ⟨xid, xty⟩ vx) ⟨lid, .list xty⟩ tl) (.var ⟨xid, xty⟩) xty = vx := by
                simp [eval, inferType, evalRaw, upd, hxl, castVal]
              have hl_v : eval (upd (upd (upd η ⟨pid, .diamond⟩ d) ⟨xid, xty⟩ vx) ⟨lid, .list xty⟩ tl) (.var ⟨lid, .list xty⟩) (.list xty) = tl := by
                simp [eval, inferType, evalRaw, upd, castVal]; rfl
              rw [hp_v, hx_v, hl_v]
              rfl
            rw [heval_cons] at hpost
            refine (V_eq_of_agree ?_ ?_).mp hpost
            · intro w hw
              have hwp : w ≠ ⟨pid, .diamond⟩ := fun h => hpA (h ▸ hw)
              have hwx : w ≠ ⟨xid, xty⟩ := fun h => hxA (h ▸ hw)
              by_cases hwl : w = ⟨lid, .list xty⟩
              · subst hwl; simp [upd]; rfl
              · simp [upd, hwl, hwp, hwx]
            · intro w hw
              have hwp : w ≠ ⟨pid, .diamond⟩ := fun h => hpA (h ▸ hw)
              have hwx : w ≠ ⟨xid, xty⟩ := fun h => hxA (h ▸ hw)
              by_cases hwl : w = ⟨lid, .list xty⟩
              · subst hwl; simp [updB, termTag]
              · simp [updB, hwl, hwp, hwx]
      exact hall_l (eval η t (.list xty))

/-! ### Explicit 1-step counterexample to `ABHS2004V2.theorem_4_9` -/

private def p0 : Var := ⟨0, .diamond⟩
private def A0 : Formula := .ex p0 (.existPred .diamond (.var p0))
private def u0 : AssumpVar := ⟨0, A0⟩
private def M0 : ProofTerm := .appProof (.lamAssump u0 (.assump u0)) (.assump u0)

private theorem u0_wf : u0.formula.WellFormed := by
  simp [u0, A0, p0, Formula.WellFormed]
  exact WeaklyTyped.var p0

private theorem derives_M0 : Derives [] [u0] M0 A0 := by
  have hU_empty : IsDisjointCtxUnion [] [u0] [u0] := by
    refine ⟨(fun a ha => by cases ha), ?_, ?_⟩
    · intro a ha b hb _
      simp only [List.mem_singleton] at ha hb; rw [ha, hb]
    · intro w; simp
  have hAssump : Derives [] [u0] (.assump u0) A0 :=
    Derives.assumption [] [] [u0] u0
      (fun a ha => by cases ha)
      hU_empty
      (by intro w hw; simp only [List.nil_append, List.mem_singleton] at hw; subst hw; exact u0_wf)
  have hLam : Derives [] [] (.lamAssump u0 (.assump u0)) (.imp A0 A0) :=
    Derives.impIntro hU_empty hAssump
  exact Derives.impElim hU_empty hLam hAssump

private theorem fresh_M0 : FreshRealizerVars [] [u0] M0 A0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb _
    simp only [M0, allAssumpVars, List.nil_append, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> rfl
  · intro a _
    simp [A0, p0, freeVarsFormula, freeVars, freeVarOccurrences]
  · intro a _ w hw
    simp only [List.nil_append, List.mem_singleton] at hw
    subst hw
    simp [u0, A0, p0, freeVarsFormula, freeVars, freeVarOccurrences]

private def xu0 : Var := ⟨1, .diamond⟩

private def η0 : Env := upd (fun v => defaultVal v.ty) xu0 (true : Val xu0.ty)
private def tag0 : Var → Bool := updB (fun _ => false) xu0 true

private theorem inv0 : Inv η0 tag0 := by
  intro w hb
  by_cases hw : w = xu0
  · subst hw
    exact ⟨rfl, by simp [η0, xu0, upd, castVal]; rfl⟩
  · simp [tag0, updB_ne _ _ _ _ hw] at hb

private theorem not_provable_counterexample :
    ¬ Provable (mrContext ([] ++ [u0])) [] (mr (extractProof M0) A0) := by
  rintro ⟨P, hP⟩
  have hctx : ∀ w ∈ mrContext ([] ++ [u0]) ++ [], V η0 tag0 w.formula := by
    intro w hw
    simp only [List.nil_append, List.append_nil, mrContext, List.map_cons, List.map_nil,
      List.mem_singleton] at hw
    subst hw
    have hmr_eq : mr (.var (assumpRealizerVar u0)) u0.formula =
        .ex p0 (Formula.eqForm .diamond (.var xu0) (.var p0)) := by
      simp [mr, u0, A0, p0, xu0, assumpRealizerVar, tau, freeVarOccurrences]
    rw [hmr_eq]
    right
    refine ⟨xu0, by decide, rfl, by simp [tag0, updB_self], rfl⟩
  have hres := V_derives hP inv0 hctx
  have hmr_conc : mr (extractProof M0) A0 =
      .ex p0 (Formula.eqForm .diamond (.app (.lam xu0 (.var xu0)) (.var xu0)) (.var p0)) := by
    simp [mr, extractProof, M0, u0, A0, p0, xu0, assumpRealizerVar, tau, freeVarOccurrences]
  rw [hmr_conc] at hres
  rcases hres with hAll | ⟨w, _, _, _, hEq⟩
  · have hfalse := hAll (false : Val p0.ty) false (by intro h; simp at h)
    simp only [V, Formula.eqForm] at hfalse
    have hval_eq : eval (upd η0 p0 (false : Val p0.ty)) (.app (.lam xu0 (.var xu0)) (.var xu0)) .diamond = true := by
      simp [η0, xu0, p0, upd, eval, inferType, evalRaw, castVal]; rfl
    have hp0_eq : eval (upd η0 p0 (false : Val p0.ty)) (.var p0) .diamond = false := by
      simp [p0, upd, eval, inferType, evalRaw, castVal]; rfl
    rw [hval_eq, hp0_eq] at hfalse
    cases hfalse
  · simp [Formula.eqForm] at hEq

theorem counterexample :
    ¬ (∀ {Δ Γ : ProofContext} {M : ProofTerm} {A : Formula},
        Derives Δ Γ M A → FreshRealizerVars Δ Γ M A →
        Provable (mrContext (Δ ++ Γ)) [] (mr (extractProof M) A)) := by
  intro h
  exact not_provable_counterexample (h derives_M0 fresh_M0)

end ABHS2004V2Disprove49

theorem solution :
    ¬ (∀ {Δ Γ : ABHS2004V2.ProofContext} {M : ABHS2004V2.ProofTerm} {A : ABHS2004V2.Formula},
        ABHS2004V2.Derives Δ Γ M A →
        ABHS2004V2.FreshRealizerVars Δ Γ M A →
        ABHS2004V2.Provable (ABHS2004V2.mrContext (Δ ++ Γ)) []
          (ABHS2004V2.mr (ABHS2004V2.extractProof M) A)) :=
  ABHS2004V2Disprove49.counterexample
