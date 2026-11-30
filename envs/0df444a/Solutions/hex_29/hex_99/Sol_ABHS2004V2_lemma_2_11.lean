-- Prove2me | solution 1 for ABHS2004V2.lemma_2_11
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T15:11:30.906434+00:00
-- url     : https://prove2.me/submissions/f9927b49-2518-4127-9d59-d0d5bff3cf6d

import Definitions.hex_d8.hex_d2.Def_ABHS2004V2_TermSystem
namespace ABHS2004V2
open Term

local notation "FV" => freeVarOccurrences

theorem mv_lam (x : Var) (b : Term) : x.id ≤ maxVarId (.lam x b) ∧ maxVarId b ≤ maxVarId (.lam x b) :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
theorem mv_app (t u : Term) : maxVarId t ≤ maxVarId (.app t u) ∧ maxVarId u ≤ maxVarId (.app t u) :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
theorem mv_iter (t u : Term) : maxVarId t ≤ maxVarId (.iter t u) ∧ maxVarId u ≤ maxVarId (.iter t u) :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

theorem fv_le (r : Term) : ∀ v ∈ FV r, v.id ≤ maxVarId r := by
  induction r with
  | var x => intro v hv; simp [freeVarOccurrences] at hv; subst hv; simp [maxVarId]
  | const c => intro v hv; simp [freeVarOccurrences] at hv
  | lam x b ih =>
    intro v hv; simp [freeVarOccurrences] at hv
    have := ih v hv.1; have := mv_lam x b; omega
  | app t u iht ihu =>
    intro v hv; simp [freeVarOccurrences] at hv; have := mv_app t u
    rcases hv with h | h
    · have := iht v h; omega
    · have := ihu v h; omega
  | iter t u iht ihu =>
    intro v hv; simp [freeVarOccurrences] at hv; have := mv_iter t u
    rcases hv with h | h
    · have := iht v h; omega
    · have := ihu v h; omega

theorem fv_rename (r : Term) (x y : Var) :
    ∀ v ∈ FV (renameFreeVar r x y), (v ∈ FV r ∧ v ≠ x) ∨ (v = y ∧ x ∈ FV r) := by
  induction r with
  | var w =>
    intro v hv
    by_cases h : w = x
    · subst h; simp [renameFreeVar, freeVarOccurrences] at hv; simp [freeVarOccurrences, hv]
    · simp [renameFreeVar, freeVarOccurrences, h] at hv; subst hv; simp [freeVarOccurrences, h]
  | const c => intro v hv; simp [renameFreeVar, freeVarOccurrences] at hv
  | lam w b ih =>
    intro v hv
    by_cases h : w = x
    · subst h; simp [renameFreeVar, freeVarOccurrences] at hv ⊢; exact hv
    · simp [renameFreeVar, freeVarOccurrences, h] at hv
      rcases ih v hv.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp [freeVarOccurrences, h1, hv.2, h2]
      · right; refine ⟨h1, ?_⟩; simp [freeVarOccurrences, h2]; exact fun e => h e.symm
  | app t u iht ihu =>
    intro v hv; simp only [renameFreeVar, freeVarOccurrences, List.mem_append] at hv ⊢
    rcases hv with hv | hv
    · rcases iht v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
    · rcases ihu v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr ⟨h1, Or.inr h2⟩
  | iter t u iht ihu =>
    intro v hv; simp only [renameFreeVar, freeVarOccurrences, List.mem_append] at hv ⊢
    rcases hv with hv | hv
    · rcases iht v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
    · rcases ihu v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr ⟨h1, Or.inr h2⟩

theorem closed_of {r : Term} (h : ∀ v, v ∉ FV r) : IsClosed r := by
  unfold IsClosed; cases hr : FV r with
  | nil => rfl
  | cons a l => exact absurd (by rw [hr]; exact List.mem_cons_self) (h a)

theorem type_rename {r : Term} {T : Ty} (ht : HasType r T) (x y : Var) (hty : y.ty = x.ty)
    (hy : maxVarId r < y.id) : HasType (renameFreeVar r x y) T := by
  induction ht with
  | var w =>
    by_cases h : w = x
    · subst h; simp [renameFreeVar]; rw [← hty]; exact HasType.var y
    · simp [renameFreeVar, h]; exact HasType.var w
  | const c => exact HasType.const c
  | @lam w rb σb hb ih =>
    by_cases h : w = x
    · subst h; simp [renameFreeVar]; exact HasType.lam _ hb
    · simp [renameFreeVar, h]; exact HasType.lam _ (ih (by have := mv_lam w rb; omega))
  | @app t u A B ht hu hd iht ihu =>
    have := mv_app t u
    refine HasType.app (iht (by omega)) (ihu (by omega)) ?_
    intro v hv1 hv2
    rcases fv_rename t x y v hv1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases fv_rename u x y v hv2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact hd v a1 b1
    · subst b1; have := fv_le t _ a1; omega
    · subst a1; have := fv_le u _ b1; omega
    · exact hd x a2 b2
  | @iter t u A B ht hu hc iht ihu =>
    have := mv_iter t u
    refine HasType.iter (iht (by omega)) (ihu (by omega)) (closed_of fun v hv => ?_)
    unfold IsClosed at hc
    rcases fv_rename u x y v hv with ⟨a1, -⟩ | ⟨-, a2⟩ <;> simp [hc] at *

theorem fv_substN (N : Nat) : ∀ r, rawSize r < N → ∀ (x : Var) (s : Term) v,
    v ∈ FV (substTerm r x s) → (v ∈ FV r ∧ v ≠ x) ∨ (v ∈ FV s ∧ x ∈ FV r) := by
  induction N with
  | zero => intro r h; omega
  | succ N ih =>
    intro r hr x s v hv
    match r with
    | .var w =>
      by_cases h : w = x
      · subst h; simp [substTerm] at hv; exact Or.inr ⟨hv, by simp [freeVarOccurrences]⟩
      · simp [substTerm, h, freeVarOccurrences] at hv; subst hv
        exact Or.inl ⟨by simp [freeVarOccurrences], h⟩
    | .const c => simp [substTerm, freeVarOccurrences] at hv
    | .lam w b =>
      by_cases h1 : w = x
      · subst h1; simp [substTerm, freeVarOccurrences] at hv ⊢; exact hv
      · by_cases h2 : w ∈ FV s
        · simp only [substTerm, beq_iff_eq, h1, h2, if_false, if_true, freeVarOccurrences,
            List.mem_filter, bne_iff_ne, ne_eq] at hv
          obtain ⟨hv1, hv2⟩ := hv
          have hsz : rawSize (renameFreeVar b w ⟨Nat.max (maxVarId b) (Nat.max (maxVarId s) x.id) + 1, w.ty⟩) < N := by
            rw [renameFreeVar_rawSize]; simp only [rawSize] at hr; omega
          rcases ih _ hsz x s v hv1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · rcases fv_rename b w _ v a1 with ⟨b1, b2⟩ | ⟨b1, -⟩
            · left; simp [freeVarOccurrences, b1, b2, a2]
            · exact absurd b1 hv2
          · rcases fv_rename b w _ x a2 with ⟨b1, b2⟩ | ⟨b1, -⟩
            · right; simp [freeVarOccurrences, b1, b2, a1]
            · have e : x.id = Nat.max (maxVarId b) (Nat.max (maxVarId s) x.id) + 1 := congrArg Var.id b1
              have h3 : x.id ≤ Nat.max (maxVarId b) (Nat.max (maxVarId s) x.id) :=
                Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
              omega
        · simp only [substTerm, beq_iff_eq, h1, h2, if_false, freeVarOccurrences,
            List.mem_filter, bne_iff_ne, ne_eq] at hv
          obtain ⟨hv1, hv2⟩ := hv
          have hsz : rawSize b < N := by simp only [rawSize] at hr; omega
          rcases ih b hsz x s v (by simpa using hv1) with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · left; simp [freeVarOccurrences, a1, a2]; simpa using hv2
          · right; simp [freeVarOccurrences, a1, a2]; exact fun e => h1 e.symm
    | .app t u =>
      simp only [substTerm, freeVarOccurrences, List.mem_append] at hv ⊢
      simp only [rawSize] at hr
      rcases hv with hv | hv
      · rcases ih t (by omega) x s v hv with ⟨a, b⟩ | ⟨a, b⟩ <;> grind
      · rcases ih u (by omega) x s v hv with ⟨a, b⟩ | ⟨a, b⟩ <;> grind
    | .iter t u =>
      simp only [substTerm, freeVarOccurrences, List.mem_append] at hv ⊢
      simp only [rawSize] at hr
      rcases hv with hv | hv
      · rcases ih t (by omega) x s v hv with ⟨a, b⟩ | ⟨a, b⟩ <;> grind
      · rcases ih u (by omega) x s v hv with ⟨a, b⟩ | ⟨a, b⟩ <;> grind

theorem fv_subst (r : Term) (x : Var) (s : Term) v (hv : v ∈ FV (substTerm r x s)) :
    (v ∈ FV r ∧ v ≠ x) ∨ (v ∈ FV s ∧ x ∈ FV r) :=
  fv_substN (rawSize r + 1) r (Nat.lt_succ_self _) x s v hv

theorem type_substN (N : Nat) : ∀ r, rawSize r < N → ∀ (T : Ty) (x : Var) (s : Term),
    HasType r T → HasType s x.ty → (∀ v ∈ FV r, v ≠ x → v ∉ FV s) →
    HasType (substTerm r x s) T := by
  induction N with
  | zero => intro r h; omega
  | succ N ih =>
    intro r hr T x s ht hs hc
    match r, ht with
    | .var w, .var _ =>
      by_cases h : w = x
      · subst h; simp [substTerm]; exact hs
      · simp [substTerm, h]; exact HasType.var w
    | .const c, .const _ => simp [substTerm]; exact HasType.const c
    | .lam w b, .lam _ hb =>
      by_cases h1 : w = x
      · subst h1; simp [substTerm]; exact HasType.lam _ hb
      · by_cases h2 : w ∈ FV s
        · simp only [substTerm, beq_iff_eq, h1, h2, if_false, if_true]
          have hsz : rawSize (renameFreeVar b w ⟨Nat.max (maxVarId b) (Nat.max (maxVarId s) x.id) + 1, w.ty⟩) < N := by
            rw [renameFreeVar_rawSize]; simp only [rawSize] at hr; omega
          refine HasType.lam _ (ih _ hsz _ x s (type_rename hb w _ rfl ?_) hs ?_)
          · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
          · intro v hv hvx
            rcases fv_rename b w _ v hv with ⟨b1, b2⟩ | ⟨b1, -⟩
            · exact hc v (by simp [freeVarOccurrences, b1, b2]) hvx
            · intro hvs
              have := fv_le s v hvs
              have e : v.id = Nat.max (maxVarId b) (Nat.max (maxVarId s) x.id) + 1 := congrArg Var.id b1
              have h3 : maxVarId s ≤ Nat.max (maxVarId b) (Nat.max (maxVarId s) x.id) :=
                Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
              omega
        · simp only [substTerm, beq_iff_eq, h1, h2, if_false]
          have hsz : rawSize b < N := by simp only [rawSize] at hr; omega
          refine HasType.lam _ (ih b hsz _ x s hb hs ?_)
          intro v hv hvx
          by_cases hvw : v = w
          · subst hvw; exact h2
          · exact hc v (by simp [freeVarOccurrences, hv, hvw]) hvx
    | .app t u, .app h1 h2 hd =>
      simp only [substTerm]
      simp only [rawSize] at hr
      refine HasType.app (ih t (by omega) _ x s h1 hs ?_) (ih u (by omega) _ x s h2 hs ?_) ?_
      · intro v hv; exact hc v (by simp [freeVarOccurrences, hv])
      · intro v hv; exact hc v (by simp [freeVarOccurrences, hv])
      · intro v hv1 hv2
        have c1 := fv_subst t x s v hv1
        have c2 := fv_subst u x s v hv2
        have hd' := hd v
        have hx := hd x
        have hcv := hc v
        simp only [freeVarOccurrences, List.mem_append] at hcv
        grind
    | .iter t u, .iter h1 h2 hcl =>
      simp only [substTerm]
      simp only [rawSize] at hr
      refine HasType.iter (ih t (by omega) _ x s h1 hs ?_) (ih u (by omega) _ x s h2 hs ?_) ?_
      · intro v hv; exact hc v (by simp [freeVarOccurrences, hv])
      · intro v hv; exact hc v (by simp [freeVarOccurrences, hv])
      · apply closed_of; intro v hv
        unfold IsClosed at hcl
        rcases fv_subst u x s v hv with ⟨a, -⟩ | ⟨-, a⟩ <;> simp [hcl] at a

theorem inv_app {r s : Term} {σ : Ty} (h : HasType (.app r s) σ) :
    ∃ ρ, HasType r (.lolli ρ σ) ∧ HasType s ρ ∧ DisjointFV r s := by
  cases h; exact ⟨_, ‹_›, ‹_›, ‹_›⟩

theorem inv_const {c : Const} {T : Ty} (h : HasType (.const c) T) : c.ty = T := by
  cases h; rfl

theorem conv_case {r s : Term} (h : ConvStep r s) {ρ : Ty} (ht : HasType r ρ) :
    HasType s ρ ∧ ∀ v ∈ FV s, v ∈ FV r := by
  cases h with
  | beta x b u =>
    obtain ⟨A, h1, h2, hd⟩ := inv_app ht
    cases h1 with
    | lam _ hb =>
      refine ⟨type_substN (rawSize b + 1) b (Nat.lt_succ_self _) ρ x u hb h2
        (fun v hv hvx => hd v (by simp [freeVarOccurrences, hv, hvx])), ?_⟩
      intro v hv
      rcases fv_subst b x u v hv with ⟨a, c⟩ | ⟨a, c⟩ <;> simp [freeVarOccurrences, a, c]
  | tensorBeta X Y Z a b t =>
    obtain ⟨B, h1, ht', d1⟩ := inv_app ht
    obtain ⟨A, h2, hP, d2⟩ := inv_app h1
    have e := inv_const h2; simp only [Const.ty, Ty.lolli.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨D, h3, hb, d3⟩ := inv_app hP
    obtain ⟨C, h4, ha, d4⟩ := inv_app h3
    have e := inv_const h4; simp only [Const.ty, Ty.lolli.injEq] at e; obtain ⟨rfl, rfl, -⟩ := e
    refine ⟨HasType.app (HasType.app ht' ha ?_) hb ?_, ?_⟩ <;>
    simp only [DisjointFV, freeVarOccurrences, List.mem_append, List.not_mem_nil, false_or,
      or_false] at d1 d2 d3 d4 ⊢ <;> grind
  | fstBeta X Y Z a b t =>
    obtain ⟨A, h1, hP, d1⟩ := inv_app ht
    have e := inv_const h1; simp only [Const.ty, Ty.lolli.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨C, h2, htt, d2⟩ := inv_app hP
    obtain ⟨B, h3, hb, d3⟩ := inv_app h2
    obtain ⟨A', h4, ha, d4⟩ := inv_app h3
    have e := inv_const h4; simp only [Const.ty, Ty.lolli.injEq] at e; obtain ⟨rfl, rfl, rfl, -⟩ := e
    refine ⟨HasType.app ha htt ?_, ?_⟩ <;>
    simp only [DisjointFV, freeVarOccurrences, List.mem_append, List.not_mem_nil, false_or,
      or_false] at d1 d2 d3 d4 ⊢ <;> grind
  | sndBeta X Y Z a b t =>
    obtain ⟨A, h1, hP, d1⟩ := inv_app ht
    have e := inv_const h1; simp only [Const.ty, Ty.lolli.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    obtain ⟨C, h2, htt, d2⟩ := inv_app hP
    obtain ⟨B, h3, hb, d3⟩ := inv_app h2
    obtain ⟨A', h4, ha, d4⟩ := inv_app h3
    have e := inv_const h4; simp only [Const.ty, Ty.lolli.injEq] at e; obtain ⟨rfl, rfl, rfl, -⟩ := e
    refine ⟨HasType.app hb htt ?_, ?_⟩ <;>
    simp only [DisjointFV, freeVarOccurrences, List.mem_append, List.not_mem_nil, false_or,
      or_false] at d1 d2 d3 d4 ⊢ <;> grind
  | inlBeta X Y Z a b =>
    obtain ⟨B, h1, hb, d1⟩ := inv_app ht
    obtain ⟨A, h2, hP, d2⟩ := inv_app h1
    have e := inv_const h2; simp only [Const.ty, Ty.lolli.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨C, h3, ha, d3⟩ := inv_app hP
    have e := inv_const h3; simp only [Const.ty, Ty.lolli.injEq] at e; obtain ⟨rfl, -⟩ := e
    refine ⟨HasType.app (HasType.app (HasType.const (.fst (.lolli X Z) (.lolli Y Z))) hb ?_) ha ?_, ?_⟩ <;>
    simp only [DisjointFV, freeVarOccurrences, List.mem_append, List.not_mem_nil, false_or,
      or_false] at d1 d2 d3 ⊢ <;> grind
  | inrBeta X Y Z a b =>
    obtain ⟨B, h1, hb, d1⟩ := inv_app ht
    obtain ⟨A, h2, hP, d2⟩ := inv_app h1
    have e := inv_const h2; simp only [Const.ty, Ty.lolli.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨C, h3, ha, d3⟩ := inv_app hP
    have e := inv_const h3; simp only [Const.ty, Ty.lolli.injEq] at e; obtain ⟨rfl, -⟩ := e
    refine ⟨HasType.app (HasType.app (HasType.const (.snd (.lolli X Z) (.lolli Y Z))) hb ?_) ha ?_, ?_⟩ <;>
    simp only [DisjointFV, freeVarOccurrences, List.mem_append, List.not_mem_nil, false_or,
      or_false] at d1 d2 d3 ⊢ <;> grind
  | iterNil P b t =>
    obtain ⟨A, h1, htt, d1⟩ := inv_app ht
    cases h1 with
    | iter _ _ _ =>
      refine ⟨htt, ?_⟩
      intro v hv; simp [freeVarOccurrences, hv]
  | iterCons P d a l b t hl =>
    obtain ⟨A, h1, htt, d1⟩ := inv_app ht
    cases h1 with
    | iter hL hs hc =>
      obtain ⟨C, h2, hlt, d2⟩ := inv_app hL
      obtain ⟨B, h3, hat, d3⟩ := inv_app h2
      obtain ⟨A', h4, hdt, d4⟩ := inv_app h3
      have e := inv_const h4; simp only [Const.ty, Ty.lolli.injEq, Ty.list.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      unfold IsClosed at hc
      refine ⟨HasType.app (HasType.app (HasType.app hs hdt ?_) hat ?_)
        (HasType.app (HasType.iter hlt hs hc) htt ?_) ?_, ?_⟩ <;>
      simp only [DisjointFV, freeVarOccurrences, List.mem_append, List.not_mem_nil, false_or,
        or_false, hc] at d1 d2 d3 d4 ⊢ <;> grind

theorem sr {r s : Term} (hred : RedStep r s) : ∀ {ρ : Ty}, HasType r ρ →
    HasType s ρ ∧ ∀ v ∈ FV s, v ∈ FV r := by
  induction hred with
  | conv h => intro ρ ht; exact conv_case h ht
  | appLeft u h ih =>
    intro ρ ht
    obtain ⟨A, h1, h2, hd⟩ := inv_app ht
    obtain ⟨t1, f1⟩ := ih h1
    refine ⟨HasType.app t1 h2 (fun v hv => hd v (f1 v hv)), ?_⟩
    intro v hv; simp only [freeVarOccurrences, List.mem_append] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl (f1 v hv)
    · exact Or.inr hv
  | appRight u h ih =>
    intro ρ ht
    obtain ⟨A, h1, h2, hd⟩ := inv_app ht
    obtain ⟨t1, f1⟩ := ih h2
    refine ⟨HasType.app h1 t1 (fun v hv hv2 => hd v hv (f1 v hv2)), ?_⟩
    intro v hv; simp only [freeVarOccurrences, List.mem_append] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (f1 v hv)
  | iterLeft u h ih =>
    intro ρ ht
    cases ht with
    | iter h1 h2 hc =>
      obtain ⟨t1, f1⟩ := ih h1
      refine ⟨HasType.iter t1 h2 hc, ?_⟩
      intro v hv; simp only [freeVarOccurrences, List.mem_append] at hv ⊢
      rcases hv with hv | hv
      · exact Or.inl (f1 v hv)
      · exact Or.inr hv
  | iterRight u h ih =>
    intro ρ ht
    cases ht with
    | iter h1 h2 hc =>
      obtain ⟨t1, f1⟩ := ih h2
      unfold IsClosed at hc
      refine ⟨HasType.iter h1 t1 (closed_of fun v hv => by simpa [hc] using f1 v hv), ?_⟩
      intro v hv; simp only [freeVarOccurrences, List.mem_append] at hv ⊢
      rcases hv with hv | hv
      · exact Or.inl hv
      · exact Or.inr (f1 v hv)

theorem lemma_2_11 {r s : Term} {ρ : Ty}
    (ht : HasType r ρ) (hred : RedStep r s) :
    HasType s ρ ∧ ∀ v ∈ freeVarOccurrences s, v ∈ freeVarOccurrences r :=
  sr hred ht

end ABHS2004V2

open ABHS2004V2

theorem solution {r s : Term} {ρ : Ty}
    (ht : HasType r ρ) (hred : RedStep r s) :
    HasType s ρ ∧ ∀ v ∈ freeVarOccurrences s, v ∈ freeVarOccurrences r :=
  ABHS2004V2.lemma_2_11 ht hred
