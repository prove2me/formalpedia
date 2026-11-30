-- Prove2me | solution 1 for ABHS2004V2.proposition_2_13
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T15:07:12.837587+00:00
-- url     : https://prove2.me/submissions/2eabd7a9-da43-4803-9795-1465c37f0166

import Definitions.hex_d8.hex_d2.Def_ABHS2004V2_TermSystem
namespace ABHS2004V2
open Term

def Pr (t : Term) : Prop :=
  ∀ τ, HasType t τ → IsAlmostClosed t → IsNormal t → HasCanonicalNormalForm τ t

theorem inv_app {r s : Term} {σ : Ty} (h : HasType (.app r s) σ) :
    ∃ ρ, HasType r (.lolli ρ σ) ∧ HasType s ρ ∧ DisjointFV r s := by
  cases h; exact ⟨_, ‹_›, ‹_›, ‹_›⟩

theorem inv_const {c : Const} {T : Ty} (h : HasType (.const c) T) : c.ty = T := by
  cases h; rfl

theorem am_append (t : Term) (L : List Term) (s : Term) :
    appMany t (L ++ [s]) = .app (appMany t L) s := by
  induction L generalizing t with
  | nil => rfl
  | cons a L ih => exact ih _

theorem am_typed {t : Term} {L : List Term} {T : Ty} (h : HasType (appMany t L) T) :
    ∃ T', HasType t T' := by
  induction L generalizing t T with
  | nil => exact ⟨_, h⟩
  | cons a L ih =>
    obtain ⟨T', h'⟩ := ih h
    obtain ⟨_, h1, -⟩ := inv_app h'
    exact ⟨_, h1⟩

theorem am_red {t t' : Term} {L : List Term} (h : RedStep t t') :
    RedStep (appMany t L) (appMany t' L) := by
  induction L generalizing t t' with
  | nil => exact h
  | cons a L ih => exact ih (RedStep.appLeft a h)

theorem am_normal {t : Term} {L : List Term} (h : IsNormal (appMany t L)) : IsNormal t :=
  fun ⟨_, ht⟩ => h ⟨_, am_red ht⟩

theorem am_fv {t : Term} {L : List Term} :
    ∀ v ∈ freeVarOccurrences t, v ∈ freeVarOccurrences (appMany t L) := by
  induction L generalizing t with
  | nil => intro v hv; exact hv
  | cons a L ih => intro v hv; exact ih v (by simp [freeVarOccurrences, hv])

theorem am_ac {t : Term} {L : List Term} (h : IsAlmostClosed (appMany t L)) :
    IsAlmostClosed t := fun v hv => h v (am_fv v hv)

theorem am_size {t : Term} {L : List Term} : rawSize t ≤ rawSize (appMany t L) := by
  induction L generalizing t with
  | nil => exact Nat.le_refl _
  | cons a L ih => exact Nat.le_trans (by simp [rawSize]; omega) (ih (t := .app t a))

theorem normal_left {r s : Term} (h : IsNormal (.app r s)) : IsNormal r :=
  fun ⟨_, hr⟩ => h ⟨_, RedStep.appLeft s hr⟩
theorem normal_right {r s : Term} (h : IsNormal (.app r s)) : IsNormal s :=
  fun ⟨_, hr⟩ => h ⟨_, RedStep.appRight r hr⟩
theorem normal_iter {r s : Term} (h : IsNormal (.iter r s)) : IsNormal r :=
  fun ⟨_, hr⟩ => h ⟨_, RedStep.iterLeft s hr⟩
theorem ac_left {r s : Term} (h : IsAlmostClosed (.app r s)) : IsAlmostClosed r :=
  fun v hv => h v (by simp [freeVarOccurrences, hv])
theorem ac_right {r s : Term} (h : IsAlmostClosed (.app r s)) : IsAlmostClosed s :=
  fun v hv => h v (by simp [freeVarOccurrences, hv])
theorem ac_iter {r s : Term} (h : IsAlmostClosed (.iter r s)) : IsAlmostClosed r :=
  fun v hv => h v (by simp [freeVarOccurrences, hv])

theorem list_shape (a : Term) (n : Nat) (h : listEntryCount a = some n) :
    (∃ ρ, a = .const (.nil ρ)) ∨
    ∃ ρ d x l, a = .app (.app (.app (.const (.cons ρ)) d) x) l ∧ IsListTerm l := by
  match a, h with
  | .const (.nil ρ), _ => exact Or.inl ⟨ρ, rfl⟩
  | .app (.app (.app (.const (.cons ρ)) d) x) l, h =>
    refine Or.inr ⟨ρ, d, x, l, rfl, ?_⟩
    simp only [listEntryCount] at h
    cases hl : listEntryCount l with
    | none => rw [hl] at h; simp at h
    | some k => exact ⟨k, hl⟩

theorem inv1 {c : Const} {a : Term} {T : Ty} (h : HasType (.app (.const c) a) T) :
    ∃ A, c.ty = .lolli A T ∧ HasType a A := by
  obtain ⟨A, h1, h2, -⟩ := inv_app h
  exact ⟨A, inv_const h1, h2⟩
theorem inv2 {c : Const} {a b : Term} {T : Ty} (h : HasType (.app (.app (.const c) a) b) T) :
    ∃ A B, c.ty = .lolli A (.lolli B T) ∧ HasType a A ∧ HasType b B := by
  obtain ⟨B, h1, h2, -⟩ := inv_app h
  obtain ⟨A, h3, h4⟩ := inv1 h1
  exact ⟨A, B, h3, h4, h2⟩
theorem inv3 {c : Const} {a b d : Term} {T : Ty}
    (h : HasType (.app (.app (.app (.const c) a) b) d) T) :
    ∃ A B C, c.ty = .lolli A (.lolli B (.lolli C T)) ∧ HasType a A ∧ HasType b B ∧ HasType d C := by
  obtain ⟨C, h1, h2, -⟩ := inv_app h
  obtain ⟨A, B, h3, h4, h5⟩ := inv2 h1
  exact ⟨A, B, C, h3, h4, h5, h2⟩
theorem inv4 {c : Const} {a b d e : Term} {T : Ty}
    (h : HasType (.app (.app (.app (.app (.const c) a) b) d) e) T) :
    ∃ A B C D, c.ty = .lolli A (.lolli B (.lolli C (.lolli D T))) := by
  obtain ⟨D, h1, -, -⟩ := inv_app h
  obtain ⟨A, B, C, h3, -⟩ := inv3 h1
  exact ⟨A, B, C, D, h3⟩


theorem constCase (c : Const) (L : List Term) (τ : Ty)
    (IH : ∀ t, rawSize t < rawSize (appMany (.const c) L) → Pr t)
    (ht : HasType (appMany (.const c) L) τ) (hac : IsAlmostClosed (appMany (.const c) L))
    (hn : IsNormal (appMany (.const c) L)) : HasCanonicalNormalForm τ (appMany (.const c) L) := by
  cases c with
  | eps =>
    rcases L with _ | ⟨a, rest⟩
    · cases inv_const ht; rfl
    · obtain ⟨T, hT⟩ := am_typed (t := .app (.const _) a) (L := rest) ht
      obtain ⟨A, h, -⟩ := inv1 hT; simp [Const.ty] at h
  | nil ρ =>
    rcases L with _ | ⟨a, rest⟩
    · cases inv_const ht; exact ⟨0, rfl⟩
    · obtain ⟨T, hT⟩ := am_typed (t := .app (.const _) a) (L := rest) ht
      obtain ⟨A, h, -⟩ := inv1 hT; simp [Const.ty] at h
  | cons ρ =>
    rcases L with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩
    · cases inv_const ht; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, h, -⟩ := inv1 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, B, h, -⟩ := inv2 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, B, C, h, -, -, hl⟩ := inv3 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have hs : rawSize a3 < rawSize (appMany (.const (.cons ρ)) [a1, a2, a3]) := by
        simp only [appMany, rawSize]; omega
      obtain ⟨k, hk⟩ := IH a3 hs _ hl (ac_right hac) (normal_right hn)
      exact ⟨k + 1, by simp [appMany, listEntryCount, hk]⟩
    · obtain ⟨T, hT⟩ := am_typed (t := .app (.app (.app (.app (.const _) a1) a2) a3) a4) (L := rest) ht
      obtain ⟨A, B, C, D, h⟩ := inv4 hT; simp [Const.ty] at h
  | tensorIntro X Y =>
    rcases L with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩
    · cases inv_const ht; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, h, -⟩ := inv1 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, B, h, -⟩ := inv2 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨_, _, rfl⟩
    · obtain ⟨T, hT⟩ := am_typed (t := .app (.app (.app (.const _) a1) a2) a3) (L := rest) ht
      obtain ⟨A, B, C, h, -⟩ := inv3 hT; simp [Const.ty] at h
  | prodIntro X Y Z =>
    rcases L with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩
    · cases inv_const ht; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, h, -⟩ := inv1 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, B, h, -⟩ := inv2 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, B, C, h, -⟩ := inv3 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨_, _, _, _, rfl⟩
    · obtain ⟨T, hT⟩ := am_typed (t := .app (.app (.app (.app (.const _) a1) a2) a3) a4) (L := rest) ht
      obtain ⟨A, B, C, D, h⟩ := inv4 hT; simp [Const.ty] at h
  | inl X Y =>
    rcases L with _ | ⟨a1, _ | ⟨a2, rest⟩⟩
    · cases inv_const ht; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, h, -⟩ := inv1 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact Or.inl ⟨_, rfl⟩
    · obtain ⟨T, hT⟩ := am_typed (t := .app (.app (.const _) a1) a2) (L := rest) ht
      obtain ⟨A, B, h, -⟩ := inv2 hT; simp [Const.ty] at h
  | inr X Y =>
    rcases L with _ | ⟨a1, _ | ⟨a2, rest⟩⟩
    · cases inv_const ht; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, h, -⟩ := inv1 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact Or.inr ⟨_, rfl⟩
    · obtain ⟨T, hT⟩ := am_typed (t := .app (.app (.const _) a1) a2) (L := rest) ht
      obtain ⟨A, B, h, -⟩ := inv2 hT; simp [Const.ty] at h
  | fst X Y =>
    rcases L with _ | ⟨p, rest⟩
    · cases inv_const ht; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · exfalso
      obtain ⟨T, hT⟩ := am_typed (t := .app (.const _) p) (L := rest) ht
      obtain ⟨A, h, hp⟩ := inv1 hT; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have h1 := am_size (t := .app (.const (.fst X Y)) p) (L := rest)
      simp only [rawSize] at h1
      obtain ⟨ν, x, y, z, rfl⟩ := IH p (by show _ < rawSize (appMany _ rest); omega) _ hp
        (ac_right (am_ac (t := .app (.const _) p) (L := rest) hac))
        (normal_right (am_normal (t := .app (.const _) p) (L := rest) hn))
      exact hn ⟨_, am_red (L := rest) (RedStep.conv (ConvStep.fstBeta X Y ν x y z))⟩
  | snd X Y =>
    rcases L with _ | ⟨p, rest⟩
    · cases inv_const ht; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · exfalso
      obtain ⟨T, hT⟩ := am_typed (t := .app (.const _) p) (L := rest) ht
      obtain ⟨A, h, hp⟩ := inv1 hT; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have h1 := am_size (t := .app (.const (.snd X Y)) p) (L := rest)
      simp only [rawSize] at h1
      obtain ⟨ν, x, y, z, rfl⟩ := IH p (by show _ < rawSize (appMany _ rest); omega) _ hp
        (ac_right (am_ac (t := .app (.const _) p) (L := rest) hac))
        (normal_right (am_normal (t := .app (.const _) p) (L := rest) hn))
      exact hn ⟨_, am_red (L := rest) (RedStep.conv (ConvStep.sndBeta X Y ν x y z))⟩
  | tensorElim X Y Z =>
    rcases L with _ | ⟨p, _ | ⟨f, rest⟩⟩
    · cases inv_const ht; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, h, -⟩ := inv1 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · exfalso
      obtain ⟨T, hT⟩ := am_typed (t := .app (.app (.const _) p) f) (L := rest) ht
      obtain ⟨A, B, h, hp, -⟩ := inv2 hT; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have h1 := am_size (t := .app (.app (.const (.tensorElim X Y Z)) p) f) (L := rest)
      simp only [rawSize] at h1
      obtain ⟨x, y, rfl⟩ := IH p (by show _ < rawSize (appMany _ rest); omega) _ hp
        (ac_right (ac_left (am_ac (t := .app (.app (.const _) p) f) (L := rest) hac)))
        (normal_right (normal_left (am_normal (t := .app (.app (.const _) p) f) (L := rest) hn)))
      exact hn ⟨_, am_red (L := rest) (RedStep.conv (ConvStep.tensorBeta X Y Z x y f))⟩
  | sumElim X Y Z =>
    rcases L with _ | ⟨p, _ | ⟨f, rest⟩⟩
    · cases inv_const ht; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · obtain ⟨A, h, -⟩ := inv1 ht; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; (simp only [HasCanonicalNormalForm]; exact Or.inr (Or.inl ⟨_, _, rfl⟩))
    · exfalso
      obtain ⟨T, hT⟩ := am_typed (t := .app (.app (.const _) p) f) (L := rest) ht
      obtain ⟨A, B, h, hp, -⟩ := inv2 hT; simp only [Const.ty, Ty.lolli.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have h1 := am_size (t := .app (.app (.const (.sumElim X Y Z)) p) f) (L := rest)
      simp only [rawSize] at h1
      rcases IH p (by show _ < rawSize (appMany _ rest); omega) _ hp
        (ac_right (ac_left (am_ac (t := .app (.app (.const _) p) f) (L := rest) hac)))
        (normal_right (normal_left (am_normal (t := .app (.app (.const _) p) f) (L := rest) hn)))
        with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact hn ⟨_, am_red (L := rest) (RedStep.conv (ConvStep.inlBeta X Y Z x f))⟩
      · exact hn ⟨_, am_red (L := rest) (RedStep.conv (ConvStep.inrBeta X Y Z x f))⟩

theorem mainN (N : Nat) : ∀ w, rawSize w < N → Pr w := by
  induction N with
  | zero => intro w h; omega
  | succ N ih =>
    intro w hw τ ht hac hn
    match w, ht with
    | .var x, .var _ =>
      have hx : x.ty = .diamond := hac x (by simp [freeVarOccurrences])
      rw [hx]; exact ⟨x, hx, rfl⟩
    | .const c, ht =>
      exact constCase c [] τ (fun t h => ih t (by simp only [appMany] at h; omega)) ht hac hn
    | .lam x b, .lam _ _ => exact Or.inl ⟨x, b, rfl⟩
    | .iter a b, .iter _ _ _ => exact Or.inr (Or.inr ⟨a, b, rfl⟩)
    | .app r s, ht =>
      obtain ⟨ρ, hr, hs, -⟩ := inv_app ht
      have hrs : rawSize r < N := by simp only [rawSize] at hw; omega
      rcases ih r hrs _ hr (ac_left hac) (normal_left hn) with
        ⟨x, b, rfl⟩ | ⟨c, args, rfl⟩ | ⟨a, b, rfl⟩
      · exact absurd ⟨_, RedStep.conv (ConvStep.beta x b s)⟩ hn
      · rw [← am_append] at ht hac hn hw ⊢
        exact constCase c (args ++ [s]) τ (fun t h => ih t (by omega)) ht hac hn
      · exfalso
        cases hr with
        | iter ha _ _ =>
          have has : rawSize a < N := by simp only [rawSize] at hrs; omega
          obtain ⟨k, hk⟩ := ih a has _ ha (ac_iter (ac_left hac)) (normal_iter (normal_left hn))
          rcases list_shape a k hk with ⟨ρ', rfl⟩ | ⟨ρ', d, x, l, rfl, hl⟩
          · exact hn ⟨_, RedStep.conv (ConvStep.iterNil ρ' b s)⟩
          · exact hn ⟨_, RedStep.conv (ConvStep.iterCons ρ' d x l b s hl)⟩

theorem proposition_2_13 {w : Term} {τ : Ty}
    (ht : HasType w τ) (hac : IsAlmostClosed w) (hnorm : IsNormal w) :
    HasCanonicalNormalForm τ w :=
  mainN (rawSize w + 1) w (Nat.lt_succ_self _) τ ht hac hnorm

end ABHS2004V2

open ABHS2004V2

theorem solution {w : Term} {τ : Ty}
    (ht : HasType w τ) (hac : IsAlmostClosed w) (hnorm : IsNormal w) :
    HasCanonicalNormalForm τ w :=
  ABHS2004V2.proposition_2_13 ht hac hnorm
