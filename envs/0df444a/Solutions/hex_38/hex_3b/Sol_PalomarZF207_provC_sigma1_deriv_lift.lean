-- Prove2me | solution 1 for PalomarZF207.provC_sigma1_deriv_lift
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-30T04:26:24.275123+00:00
-- url     : https://prove2.me/submissions/25585bab-d616-41bd-9e68-02b5bce50a40

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate
import Theorems.hex_02.hex_64.Thm_PalomarZF207_zf_beta_coding
import Theorems.hex_95.hex_2e.Thm_PalomarZF207_internal_calc_arith_sys
import Theorems.hex_de.hex_5c.Thm_PalomarZF207_provC_num_code_bridge

open PalomarZF207
open PalomarZF207History
open PalomarZF207Calc
open PalomarZF207Internal
open PalomarZF207ChiGate

namespace SolSigma1Lift

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Compact `HilbSys` & Formula Helpers -/

private structure HilbSys (α : Type) where
  zero : α
  one : α
  ic : α → α → α
  uc : α → α → α
  prov : α → Prop
  mp : ∀ {a b}, prov (ic a b) → prov a → prov b
  gen : ∀ a {b}, prov b → prov (uc a b)
  pc_K : ∀ a b, prov (ic a (ic b a))
  pc_S : ∀ a b c, prov (ic (ic a (ic b c)) (ic (ic a b) (ic a c)))
  pc_Peirce : ∀ a b, prov (ic (ic (ic a b) a) a)
  pc_efq : ∀ a, prov (ic one a)
  ax_h1 : ∀ x y, prov (ic (ic (uc y (ic (uc y x) one)) one) x)
  ax_h2 : ∀ x y z, prov (ic (uc y (uc z x)) (uc z (uc y x)))
  ax_h6 : ∀ x y z, prov (ic (uc y z) (ic (uc y (ic z x)) (uc y x)))

namespace HilbSys
section Ops
variable {α : Type} (S : HilbSys α)

def nc (b : α) : α := S.ic b S.one
def andC (a b : α) : α := S.nc (S.ic a (S.nc b))
def orC (a b : α) : α := S.ic (S.nc a) b
def exC (v b : α) : α := S.nc (S.uc v (S.nc b))
def Vac (v a : α) : Prop := S.prov (S.ic a (S.uc v a))
abbrev ProvCtx (Γ : List α) (a : α) : Prop := S.prov (Γ.foldr S.ic a)
def VacUnder (E0 v a : α) : Prop := S.ProvCtx [E0] (S.ic a (S.uc v a))

theorem pc_I (a : α) : S.prov (S.ic a a) :=
  S.mp (S.mp (S.pc_S a (S.ic a a) a) (S.pc_K a (S.ic a a))) (S.pc_K a a)

theorem pc_B' (a b c : α) : S.prov (S.ic (S.ic b c) (S.ic (S.ic a b) (S.ic a c))) :=
  S.mp (S.mp (S.pc_S (S.ic b c) (S.ic a (S.ic b c)) (S.ic (S.ic a b) (S.ic a c)))
    (S.mp (S.pc_K _ (S.ic b c)) (S.pc_S a b c))) (S.pc_K (S.ic b c) a)

theorem pc_Swap (a b c : α) : S.prov (S.ic (S.ic a (S.ic b c)) (S.ic b (S.ic a c))) :=
  S.mp (S.mp (S.pc_S (S.ic a (S.ic b c)) (S.ic b (S.ic a b)) (S.ic b (S.ic a c)))
    (S.mp (S.mp (S.pc_B' (S.ic a (S.ic b c)) (S.ic (S.ic a b) (S.ic a c)) _)
      (S.pc_B' b (S.ic a b) (S.ic a c))) (S.pc_S a b c)))
    (S.mp (S.pc_K _ (S.ic a (S.ic b c))) (S.pc_K b a))

theorem pc_B (a b c : α) : S.prov (S.ic (S.ic a b) (S.ic (S.ic b c) (S.ic a c))) :=
  S.mp (S.pc_Swap (S.ic b c) (S.ic a b) (S.ic a c)) (S.pc_B' a b c)

theorem pc_B_mp {a b c : α} (h1 : S.prov (S.ic a b)) (h2 : S.prov (S.ic b c)) : S.prov (S.ic a c) :=
  S.mp (S.mp (S.pc_B a b c) h1) h2

theorem ctx_lift {Γ : List α} {a : α} (h : S.prov a) : S.ProvCtx Γ a := by
  induction Γ with | nil => exact h | cons g gs ih => exact S.mp (S.pc_K _ g) ih

theorem pc_lift_imp2 {g x y z : α} (h : S.prov (S.ic x (S.ic y z))) :
    S.prov (S.ic (S.ic g x) (S.ic (S.ic g y) (S.ic g z))) :=
  S.pc_B_mp (S.mp (S.pc_B' g x (S.ic y z)) h) (S.pc_S g y z)

theorem ctx_mp_gen (Γ : List α) (a b : α) :
    S.prov (S.ic (Γ.foldr S.ic (S.ic a b)) (S.ic (Γ.foldr S.ic a) (Γ.foldr S.ic b))) := by
  induction Γ with | nil => exact S.pc_I _ | cons g gs ih => exact S.pc_lift_imp2 ih

theorem ctx_impE {Γ : List α} {a b : α} (h1 : S.ProvCtx Γ (S.ic a b)) (h2 : S.ProvCtx Γ a) : S.ProvCtx Γ b :=
  S.mp (S.mp (S.ctx_mp_gen Γ a b) h1) h2

theorem ctx_impI_gen (Γ : List α) (a b : α) :
    S.prov (S.ic (S.ic a (Γ.foldr S.ic b)) (Γ.foldr S.ic (S.ic a b))) := by
  induction Γ with
  | nil => exact S.pc_I _
  | cons g gs ih => exact S.pc_B_mp (S.pc_Swap a g (gs.foldr S.ic b)) (S.mp (S.pc_B' g _ _) ih)

theorem ctx_impI {Γ : List α} {a b : α} (h : S.ProvCtx (a :: Γ) b) : S.ProvCtx Γ (S.ic a b) :=
  S.mp (S.ctx_impI_gen Γ a b) h

theorem ctx_impE_gen (Γ : List α) (a b : α) :
    S.prov (S.ic (Γ.foldr S.ic (S.ic a b)) (S.ic a (Γ.foldr S.ic b))) := by
  induction Γ with
  | nil => exact S.pc_I _
  | cons g gs ih => exact S.pc_B_mp (S.mp (S.pc_B' g _ _) ih) (S.pc_Swap g a (gs.foldr S.ic b))

theorem ctx_impE_head {Γ : List α} {a b : α} (h : S.ProvCtx Γ (S.ic a b)) : S.ProvCtx (a :: Γ) b :=
  S.mp (S.ctx_impE_gen Γ a b) h

theorem ctx_mem {Γ : List α} {a : α} (h : a ∈ Γ) : S.ProvCtx Γ a := by
  induction Γ with
  | nil => cases h
  | cons g gs ih =>
    cases h with
    | head => exact S.ctx_impE_head (S.ctx_lift (S.pc_I a))
    | tail _ h' => exact S.mp (S.pc_K _ g) (ih h')

theorem ctx_wk {Γ Δ : List α} {a : α} (hsub : ∀ x, x ∈ Γ → x ∈ Δ) (h : S.ProvCtx Γ a) : S.ProvCtx Δ a := by
  induction Γ generalizing a with
  | nil => exact S.ctx_lift h
  | cons g gs ih =>
    exact S.ctx_impE (ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (S.ctx_impI h)) (S.ctx_mem (hsub g List.mem_cons_self))

theorem ctx_cut_list {Δ Γ : List α} {c : α} (h : S.ProvCtx Δ c) (hΔ : ∀ d, d ∈ Δ → S.ProvCtx Γ d) : S.ProvCtx Γ c := by
  induction Δ generalizing c with
  | nil => exact S.ctx_lift h
  | cons d ds ih => exact S.ctx_impE (ih (S.ctx_impI h) (fun x hx => hΔ x (List.mem_cons_of_mem _ hx))) (hΔ d List.mem_cons_self)

theorem ctx_efq {Γ : List α} {a : α} (h : S.ProvCtx Γ S.one) : S.ProvCtx Γ a := S.ctx_impE (S.ctx_lift (S.pc_efq a)) h
theorem ctx_byContra {Γ : List α} {a : α} (h : S.ProvCtx (S.nc a :: Γ) S.one) : S.ProvCtx Γ a :=
  S.ctx_impE (S.ctx_lift (S.pc_Peirce a S.one)) (S.ctx_impI (S.ctx_efq h))
theorem ctx_notI {Γ : List α} {a : α} (h : S.ProvCtx (a :: Γ) S.one) : S.ProvCtx Γ (S.nc a) := S.ctx_impI h
theorem ctx_notE {Γ : List α} {a : α} (hn : S.ProvCtx Γ (S.nc a)) (ha : S.ProvCtx Γ a) : S.ProvCtx Γ S.one := S.ctx_impE hn ha
theorem ctx_andI {Γ : List α} {a b : α} (ha : S.ProvCtx Γ a) (hb : S.ProvCtx Γ b) : S.ProvCtx Γ (S.andC a b) :=
  S.ctx_notI (S.ctx_notE (S.ctx_impE (S.ctx_mem List.mem_cons_self) (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) ha))
    (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hb))
theorem ctx_andE1 {Γ : List α} {a b : α} (h : S.ProvCtx Γ (S.andC a b)) : S.ProvCtx Γ a :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h)
    (S.ctx_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_mem List.mem_cons_self)))))
theorem ctx_andE2 {Γ : List α} {a b : α} (h : S.ProvCtx Γ (S.andC a b)) : S.ProvCtx Γ b :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h)
    (S.ctx_impI (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))))
theorem pc_impI {a b : α} (h : S.ProvCtx [a] b) : S.prov (S.ic a b) := h

theorem uc_gen_ctx (v : α) {Γ : List α} {a : α}
    (hvac : ∀ g, g ∈ Γ → S.Vac v g) (h : S.ProvCtx Γ a) : S.ProvCtx Γ (S.uc v a) := by
  induction Γ generalizing a with
  | nil => exact S.gen v h
  | cons g gs ih =>
    have h1 := ih (fun x hx => hvac x (List.mem_cons_of_mem _ hx)) (S.ctx_impI h)
    have h2 : S.ProvCtx gs (S.ic (S.uc v g) (S.uc v a)) :=
      S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 a v g))) h1
    exact S.ctx_impE_head (S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
      (S.ctx_impE (S.ctx_lift (hvac g List.mem_cons_self)) (S.ctx_mem List.mem_cons_self))))

theorem uc_gen_under {E0 v : α} (hE0 : S.Vac v E0) {Γ : List α} {a : α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (h : S.ProvCtx (Γ ++ [E0]) a) :
    S.ProvCtx (Γ ++ [E0]) (S.uc v a) := by
  induction Γ generalizing a with
  | nil => exact S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) h
  | cons g gs ih =>
    have h1 := ih (fun x hx => hvac x (List.mem_cons_of_mem _ hx)) (S.ctx_impI h)
    have h2 : S.ProvCtx (gs ++ [E0]) (S.ic (S.uc v g) (S.uc v a)) :=
      S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 a v g))) h1
    have hvg : S.ProvCtx (g :: (gs ++ [E0])) (S.ic g (S.uc v g)) :=
      S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_of_mem _ (List.mem_append_right gs List.mem_cons_self) | tail _ h => cases h) (hvac g List.mem_cons_self)
    exact S.ctx_impE_head (S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
      (S.ctx_impE hvg (S.ctx_mem List.mem_cons_self))))

theorem vacUnder_neg {E0 v a : α} (hE0 : S.Vac v E0) (ha : S.VacUnder E0 v a) : S.VacUnder E0 v (S.nc a) := by
  have h1 : S.ProvCtx [E0] (S.ic (S.nc (S.uc v a)) (S.nc a)) :=
    S.ctx_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) ha) (S.ctx_mem List.mem_cons_self))))
  have h2 : S.ProvCtx [E0] (S.ic (S.uc v (S.nc (S.uc v a))) (S.uc v (S.nc a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.nc a) v (S.nc (S.uc v a)))))
      (S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) h1)
  have h3 : S.prov (S.ic (S.nc a) (S.uc v (S.nc (S.uc v a)))) :=
    S.pc_impI (S.ctx_byContra (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_impE (S.ctx_lift (S.ax_h1 a v)) (S.ctx_mem List.mem_cons_self))))
  exact S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
    (S.ctx_impE (S.ctx_lift h3) (S.ctx_mem List.mem_cons_self)))

theorem ex_elim_under {E0 v : α} (hE0 : S.Vac v E0) {Γ : List α} {a c : α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (hvacC : S.VacUnder E0 v c)
    (hex : S.ProvCtx (Γ ++ [E0]) (S.exC v a)) (hbody : S.ProvCtx (a :: (Γ ++ [E0])) c) :
    S.ProvCtx (Γ ++ [E0]) c := by
  apply S.ctx_byContra
  have hna : S.ProvCtx ((S.nc c :: Γ) ++ [E0]) (S.nc a) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hbody))
  have huc : S.ProvCtx ((S.nc c :: Γ) ++ [E0]) (S.uc v (S.nc a)) :=
    S.uc_gen_under hE0 (fun x hx => by cases hx with | head => exact S.vacUnder_neg hE0 hvacC | tail _ h => exact hvac x h) hna
  exact S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hex) huc

end Ops
end HilbSys

/-! #### Formula `eval`, `Bound`, `rename`, `chi` Helpers -/

private theorem eval_congr_bound {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (n : Nat) (s1 s2 : Nat → V),
      Bound f n → (∀ i, i < n → s1 i = s2 i) → (eval E f s1 ↔ eval E f s2)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => by simp [eval, h i hi, h j hj]
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => by simp [eval, h i hi, h j hj]
  | .and a b, n, s1, s2, ⟨ha, hb⟩, h => and_congr (eval_congr_bound E a n s1 s2 ha h) (eval_congr_bound E b n s1 s2 hb h)
  | .or a b, n, s1, s2, ⟨ha, hb⟩, h => or_congr (eval_congr_bound E a n s1 s2 ha h) (eval_congr_bound E b n s1 s2 hb h)
  | .imp a b, n, s1, s2, ⟨ha, hb⟩, h => imp_congr (eval_congr_bound E a n s1 s2 ha h) (eval_congr_bound E b n s1 s2 hb h)
  | .all a, n, s1, s2, ha, h => forall_congr' fun x =>
      eval_congr_bound E a (n + 1) (pushValue s1 x) (pushValue s2 x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))
  | .ex a, n, s1, s2, ha, h => exists_congr fun x =>
      eval_congr_bound E a (n + 1) (pushValue s1 x) (pushValue s2 x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))

private theorem eval_rename {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (r : Nat → Nat) (s : Nat → V),
      eval E (rename r f) s ↔ eval E f (fun i => s (r i))
  | .bot, _, _ => Iff.rfl
  | .mem _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .and a b, r, s => and_congr (eval_rename E a r s) (eval_rename E b r s)
  | .or a b, r, s => or_congr (eval_rename E a r s) (eval_rename E b r s)
  | .imp a b, r, s => imp_congr (eval_rename E a r s) (eval_rename E b r s)
  | .all a, r, s => forall_congr' fun x => by
      rw [eval_rename E a (lift r) (pushValue s x)]
      have h : (fun i => pushValue s x (lift r i)) = pushValue (fun i => s (r i)) x := by funext i; cases i <;> rfl
      rw [h]
  | .ex a, r, s => exists_congr fun x => by
      rw [eval_rename E a (lift r) (pushValue s x)]
      have h : (fun i => pushValue s x (lift r i)) = pushValue (fun i => s (r i)) x := by funext i; cases i <;> rfl
      rw [h]

private theorem rename_congr : ∀ (f : Formula) (n : Nat) (σ τ : Nat → Nat),
    Bound f n → (∀ i, i < n → σ i = τ i) → rename σ f = rename τ f
  | .bot, _, _, _, _, _ => rfl
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => by simp [rename, h i hi, h j hj]
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => by simp [rename, h i hi, h j hj]
  | .and a b, n, σ, τ, ⟨ha, hb⟩, h => by simp [rename, rename_congr a n σ τ ha h, rename_congr b n σ τ hb h]
  | .or a b, n, σ, τ, ⟨ha, hb⟩, h => by simp [rename, rename_congr a n σ τ ha h, rename_congr b n σ τ hb h]
  | .imp a b, n, σ, τ, ⟨ha, hb⟩, h => by simp [rename, rename_congr a n σ τ ha h, rename_congr b n σ τ hb h]
  | .all a, n, σ, τ, ha, h => by
      simp only [rename]; congr 1
      exact rename_congr a (n + 1) _ _ ha (fun i hi => by cases i with | zero => rfl | succ k => simp [lift, h k (Nat.lt_of_succ_lt_succ hi)])
  | .ex a, n, σ, τ, ha, h => by
      simp only [rename]; congr 1
      exact rename_congr a (n + 1) _ _ ha (fun i hi => by cases i with | zero => rfl | succ k => simp [lift, h k (Nat.lt_of_succ_lt_succ hi)])

private theorem rename_id : ∀ (f : Formula), rename id f = f
  | .bot => rfl
  | .mem _ _ => rfl
  | .eq _ _ => rfl
  | .and a b => by simp [rename, rename_id a, rename_id b]
  | .or a b => by simp [rename, rename_id a, rename_id b]
  | .imp a b => by simp [rename, rename_id a, rename_id b]
  | .all a => by
      simp only [rename]; congr 1
      have h : lift id = id := by funext i; cases i <;> rfl
      rw [h, rename_id a]
  | .ex a => by
      simp only [rename]; congr 1
      have h : lift id = id := by funext i; cases i <;> rfl
      rw [h, rename_id a]

private theorem bound_mono : ∀ (f : Formula) {m n : Nat}, Bound f m → m ≤ n → Bound f n
  | .bot, _, _, _, _ => trivial
  | .mem _ _, _, _, ⟨h1, h2⟩, hle => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .eq _ _, _, _, ⟨h1, h2⟩, hle => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .and a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .or a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .imp a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .all a, _, _, h1, hle => bound_mono a h1 (Nat.succ_le_succ hle)
  | .ex a, _, _, h1, hle => bound_mono a h1 (Nat.succ_le_succ hle)

private theorem bound_rename : ∀ (f : Formula) (m n : Nat) (σ : Nat → Nat),
    Bound f m → (∀ i, i < m → σ i < n) → Bound (rename σ f) n
  | .bot, _, _, _, _, _ => trivial
  | .mem i j, _, _, _, ⟨h1, h2⟩, h => ⟨h i h1, h j h2⟩
  | .eq i j, _, _, _, ⟨h1, h2⟩, h => ⟨h i h1, h j h2⟩
  | .and a b, m, n, σ, ⟨h1, h2⟩, h => ⟨bound_rename a m n σ h1 h, bound_rename b m n σ h2 h⟩
  | .or a b, m, n, σ, ⟨h1, h2⟩, h => ⟨bound_rename a m n σ h1 h, bound_rename b m n σ h2 h⟩
  | .imp a b, m, n, σ, ⟨h1, h2⟩, h => ⟨bound_rename a m n σ h1 h, bound_rename b m n σ h2 h⟩
  | .all a, m, n, σ, h1, h => bound_rename a (m + 1) (n + 1) (lift σ) h1 (fun i hi => by
      cases i with | zero => exact Nat.zero_lt_succ _ | succ k => exact Nat.succ_lt_succ (h k (Nat.lt_of_succ_lt_succ hi)))
  | .ex a, m, n, σ, h1, h => bound_rename a (m + 1) (n + 1) (lift σ) h1 (fun i hi => by
      cases i with | zero => exact Nat.zero_lt_succ _ | succ k => exact Nat.succ_lt_succ (h k (Nat.lt_of_succ_lt_succ hi)))

private theorem eval_fEmpty {V : Type} (E : V → V → Prop) (a : Nat) (s : Nat → V) : eval E (fEmpty a) s ↔ Empty E (s a) := Iff.rfl
private theorem eval_fSucc {V : Type} (E : V → V → Prop) (a b : Nat) (s : Nat → V) : eval E (fSucc a b) s ↔ Succ E (s a) (s b) := by
  simp only [fSucc, fIff, eval, pushValue, Succ, iff_iff_implies_and_implies]
private theorem eval_fPair {V : Type} (E : V → V → Prop) (a b p : Nat) (s : Nat → V) : eval E (fPair a b p) s ↔ Pair E (s a) (s b) (s p) := by
  simp only [fPair, fIff, eval, pushValue, Pair, iff_iff_implies_and_implies]
private theorem eval_fOrderedPair {V : Type} (E : V → V → Prop) (a b p : Nat) (s : Nat → V) : eval E (fOrderedPair a b p) s ↔ OrderedPair E (s a) (s b) (s p) := by
  simp only [fOrderedPair, eval, eval_fPair, pushValue, OrderedPair]
private theorem eval_fAt {V : Type} (E : V → V → Prop) (f x y : Nat) (s : Nat → V) : eval E (fAt f x y) s ↔ At E (s f) (s x) (s y) := by
  simp only [fAt, eval, eval_fOrderedPair, pushValue, At]
private theorem eval_fFunctionOn {V : Type} (E : V → V → Prop) (f d : Nat) (s : Nat → V) : eval E (fFunctionOn f d) s ↔ FunctionOn E (s f) (s d) := by
  simp only [fFunctionOn, eval, eval_fAt, eval_fOrderedPair, pushValue, FunctionOn]
private theorem eval_fInductive {V : Type} (E : V → V → Prop) (a : Nat) (s : Nat → V) : eval E (fInductive a) s ↔ Inductive E (s a) := by
  simp only [fInductive, eval, eval_fEmpty, eval_fSucc, pushValue, Inductive]
private theorem eval_fOmega {V : Type} (E : V → V → Prop) (w : Nat) (s : Nat → V) : eval E (fOmega w) s ↔ Omega E (s w) := by
  simp only [fOmega, eval, eval_fInductive, pushValue, Omega]
private theorem eval_fNatObject {V : Type} (E : V → V → Prop) (x : Nat) (s : Nat → V) : eval E (fNatObject x) s ↔ NatObject E (s x) := by
  simp only [fNatObject, eval, eval_fOmega, pushValue, NatObject]
private theorem eval_fNum {V : Type} (E : V → V → Prop) : ∀ (k a : Nat) (s : Nat → V), eval E (fNum k a) s ↔ Numeral E k (s a)
  | 0, a, s => eval_fEmpty E a s
  | k + 1, a, s => by simp only [fNum, eval, eval_fNum E k 0, eval_fSucc, pushValue, Numeral]
private theorem eval_fAdd {V : Type} (E : V → V → Prop) (a b c : Nat) (s : Nat → V) : eval E (fAdd a b c) s ↔ PalomarZF207History.Add E (s a) (s b) (s c) := by
  simp only [fAdd, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, pushValue, PalomarZF207History.Add]
private theorem eval_fMul {V : Type} (E : V → V → Prop) (a b c : Nat) (s : Nat → V) : eval E (fMul a b c) s ↔ PalomarZF207History.Mul E (s a) (s b) (s c) := by
  simp only [fMul, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, eval_fAdd, pushValue, PalomarZF207History.Mul]
private theorem eval_fCantor {V : Type} (E : V → V → Prop) (a b z : Nat) (s : Nat → V) : eval E (fCantor a b z) s ↔ Cantor E (s a) (s b) (s z) := by
  simp only [fCantor, eval, eval_fNatObject, eval_fNum, eval_fAdd, eval_fSucc, eval_fMul, pushValue, Cantor]
  constructor
  · rintro ⟨h1, h2, h3, two, sum, next, prod, tb, tz, htwo, hadd, hsucc, hmul1, hmul2, hmul3, hadd2⟩
    exact ⟨h1, h2, h3, two, sum, next, prod, tb, tz, tz, htwo, hadd, hsucc, hmul1, hmul2, hmul3, hadd2, rfl⟩
  · rintro ⟨h1, h2, h3, two, sum, next, prod, tb, tz, tot, htwo, hadd, hsucc, hmul1, hmul2, hmul3, hadd2, rfl⟩
    exact ⟨h1, h2, h3, two, sum, next, prod, tb, tz, htwo, hadd, hsucc, hmul1, hmul2, hmul3, hadd2⟩
private theorem eval_fCalcIc {V : Type} (E : V → V → Prop) (a b r : Nat) (s : Nat → V) : eval E (fCalcIc a b r) s ↔ CalcIc E (s a) (s b) (s r) := by
  simp only [fCalcIc, eval, eval_fCantor, eval_fNum, eval_fMul, pushValue, CalcIc]
private theorem eval_fCalcUc {V : Type} (E : V → V → Prop) (a b r : Nat) (s : Nat → V) : eval E (fCalcUc a b r) s ↔ CalcUc E (s a) (s b) (s r) := by
  simp only [fCalcUc, eval, eval_fCantor, eval_fNum, eval_fMul, eval_fAdd, pushValue, CalcUc]
private theorem eval_fCalcNc {V : Type} (E : V → V → Prop) (a r : Nat) (s : Nat → V) : eval E (fCalcNc a r) s ↔ CalcNc E (s a) (s r) := by
  simp only [fCalcNc, eval, eval_fNum, eval_fCalcIc, pushValue, CalcNc]

private theorem bound_fEmpty (a n : Nat) (ha : a < n) : Bound (fEmpty a) n := by simp [fEmpty, fNot, Bound]; omega
private theorem bound_fSucc (a b n : Nat) (ha : a < n) (hb : b < n) : Bound (fSucc a b) n := by simp [fSucc, fIff, Bound]; omega
private theorem bound_fAt (f x y n : Nat) (hf : f < n) (hx : x < n) (hy : y < n) : Bound (fAt f x y) n := by simp [fAt, fOrderedPair, fPair, fIff, Bound]; omega
private theorem bound_fFunctionOn (f d n : Nat) (hf : f < n) (hd : d < n) : Bound (fFunctionOn f d) n := by simp [fFunctionOn, fAt, fOrderedPair, fPair, fIff, Bound]; omega
private theorem bound_fNatObject (x n : Nat) (hx : x < n) : Bound (fNatObject x) n := by simp [fNatObject, fOmega, fInductive, fEmpty, fSucc, fIff, fNot, Bound]; omega
private theorem bound_fDomE (e x n : Nat) (he : e < n) (hx : x < n) : Bound (fDomE e x) n := by
  simp [fDomE, fIsTransE, fMemE, fTag, fSing, fIff, fNot, Bound]; omega
private theorem bound_fNum_local : ∀ (k a n : Nat), a < n → Bound (fNum k a) n
  | 0, _, _, ha => bound_fEmpty _ _ ha
  | k + 1, _, _, ha => ⟨bound_fNum_local k 0 _ (by omega), bound_fSucc 0 _ _ (by omega) (by omega)⟩
private theorem bound_fAdd (a b c n : Nat) (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fAdd a b c) n :=
  ⟨bound_fNatObject _ _ ha, bound_fNatObject _ _ hb, bound_fNatObject _ _ hc,
   bound_fEmpty _ _ (by omega), bound_fSucc _ _ _ (by omega) (by omega),
   bound_fFunctionOn _ _ _ (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
   bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
   ⟨⟨by omega, by omega⟩, bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fNatObject _ _ (by omega)⟩,
   ⟨⟨by omega, by omega⟩, bound_fSucc _ _ _ (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
    bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fSucc _ _ _ (by omega) (by omega)⟩⟩
private theorem bound_fMul (a b c n : Nat) (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fMul a b c) n :=
  ⟨bound_fNatObject _ _ ha, bound_fNatObject _ _ hb, bound_fNatObject _ _ hc,
   bound_fEmpty _ _ (by omega), bound_fSucc _ _ _ (by omega) (by omega),
   bound_fFunctionOn _ _ _ (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
   bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
   ⟨⟨by omega, by omega⟩, bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fNatObject _ _ (by omega)⟩,
   ⟨⟨by omega, by omega⟩, bound_fSucc _ _ _ (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
    bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fAdd _ _ _ _ (by omega) (by omega) (by omega)⟩⟩
private theorem bound_fCantor (a b z n : Nat) (ha : a < n) (hb : b < n) (hz : z < n) : Bound (fCantor a b z) n :=
  ⟨bound_fNatObject _ _ ha, bound_fNatObject _ _ hb, bound_fNatObject _ _ hz,
   bound_fNum_local 2 5 _ (by omega), bound_fAdd _ _ _ _ (by omega) (by omega) (by omega),
   bound_fSucc _ _ _ (by omega) (by omega), bound_fMul _ _ _ _ (by omega) (by omega) (by omega),
   bound_fMul _ _ _ _ (by omega) (by omega) (by omega), bound_fMul _ _ _ _ (by omega) (by omega) (by omega),
   bound_fAdd _ _ _ _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcIc (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcIc a b r) n :=
  ⟨bound_fCantor _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 4 0 _ (by omega),
   bound_fMul _ _ _ _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcUc (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcUc a b r) n :=
  ⟨bound_fCantor _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 4 2 _ (by omega),
   bound_fMul _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 2 0 _ (by omega),
   bound_fAdd _ _ _ _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcNc (a r n : Nat) (ha : a < n) (hr : r < n) : Bound (fCalcNc a r) n :=
  ⟨bound_fNum_local 1 0 _ (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩

private def fProv (a : Nat) : Formula := rename (fun _ => a) fArithProvC1Var
private def fCalcAndC (a b r : Nat) : Formula := .ex (.ex (.and (fCalcNc (b + 2) 1) (.and (fCalcIc (a + 2) 1 0) (fCalcNc 0 (r + 2)))))
private def fCalcExC (v b r : Nat) : Formula := .ex (.ex (.and (fCalcNc (b + 2) 1) (.and (fCalcUc (v + 2) 1 0) (fCalcNc 0 (r + 2)))))
private def fFoldIcAux (d : Nat) : List Nat → Nat → Nat → Formula
  | [], a, r => .eq (a + d) r
  | g :: gs, a, r => .ex (.and (fFoldIcAux (d + 1) gs a 0) (fCalcIc (g + d + 1) 0 (r + 1)))
private def fProvCtx (Γ : List Nat) (a : Nat) : Formula := .ex (.and (fFoldIcAux 1 Γ a 0) (fProv 0))
private def fIsNumRel (fP : Formula) (psBase kIdx v11Idx d11Idx eqIdx outIdx : Nat) : Formula :=
  .ex (.ex (.ex (.ex
    (.and (rename (fun i => if i = 0 then 2 else if i = 1 then 3 else if i = 2 then kIdx + 4 else psBase + (i - 3) + 4) fP)
    (.and (fCalcAndC 3 (eqIdx + 4) 1)
    (.and (fCalcAndC (d11Idx + 4) 1 0)
          (fCalcExC (v11Idx + 4) 0 (outIdx + 4))))))))

private theorem bound_fProv (a n : Nat) (ha : a < n) : Bound (fProv a) n :=
  bound_rename fArithProvC1Var 1 n (fun _ => a) provC_num_code_bridge.2.2.2.2.1 (fun _ _ => ha)
private theorem bound_fCalcAndC (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcAndC a b r) n :=
  ⟨bound_fCalcNc _ _ _ (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcNc _ _ _ (by omega) (by omega)⟩
private theorem bound_fCalcExC (v b r n : Nat) (hv : v < n) (hb : b < n) (hr : r < n) : Bound (fCalcExC v b r) n :=
  ⟨bound_fCalcNc _ _ _ (by omega) (by omega), bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcNc _ _ _ (by omega) (by omega)⟩
private theorem bound_fFoldIcAux : ∀ (Γ : List Nat) (d a r n : Nat),
    (∀ g, g ∈ Γ → g + d < n) → a + d < n → r < n → Bound (fFoldIcAux d Γ a r) n
  | [], _, _, _, _, _, ha, hr => ⟨ha, hr⟩
  | g :: gs, d, a, r, n, hΓ, ha, hr =>
    ⟨bound_fFoldIcAux gs (d + 1) a 0 (n + 1) (fun x hx => by have := hΓ x (List.mem_cons_of_mem _ hx); omega) (by omega) (Nat.zero_lt_succ _),
     bound_fCalcIc _ _ _ _ (by have := hΓ g List.mem_cons_self; omega) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hr)⟩
private theorem bound_fProvCtx (Γ : List Nat) (a n : Nat) (hΓ : ∀ g, g ∈ Γ → g < n) (ha : a < n) : Bound (fProvCtx Γ a) n :=
  ⟨bound_fFoldIcAux Γ 1 a 0 (n + 1) (fun x hx => by have := hΓ x hx; omega) (by omega) (Nat.zero_lt_succ _), bound_fProv 0 (n + 1) (Nat.zero_lt_succ _)⟩
private theorem bound_fIsNumRel (fP : Formula) (hfP : Bound fP 11) (psBase kIdx v11Idx d11Idx eqIdx outIdx n : Nat)
    (hps : psBase + 8 ≤ n) (hk : kIdx < n) (hv11 : v11Idx < n) (hd11 : d11Idx < n) (heq : eqIdx < n) (hout : outIdx < n) :
    Bound (fIsNumRel fP psBase kIdx v11Idx d11Idx eqIdx outIdx) n :=
  ⟨bound_rename fP 11 (n + 4) _ hfP (fun i hi => by
      match i with | 0 => dsimp; omega | 1 => dsimp; omega | 2 => dsimp; omega | j + 3 => dsimp; omega),
   bound_fCalcAndC 3 (eqIdx + 4) 1 (n + 4) (by omega) (by omega) (by omega),
   bound_fCalcAndC (d11Idx + 4) 1 0 (n + 4) (by omega) (by omega) (by omega),
   bound_fCalcExC (v11Idx + 4) 0 (outIdx + 4) (n + 4) (by omega) (by omega) (by omega)⟩

private def C_empty : Nat := chi [10] (fEmpty 0)
private def D_lbl (v : Nat) : Nat := chi [v, 10] (fDomE 1 0)
private def Eq_lbl (v w : Nat) : Nat := chi [v, w, 10] (fEqE 2 0 1)
private def S_lbl (v w : Nat) : Nat := chi [v, w, 10] (J_trans 2 (fSucc 0 1))

private theorem chi_imp (env : List Nat) (a b : Formula) : chi env (.imp a b) = Ic (chi env a) (chi env b) := rfl
private theorem chi_and (env : List Nat) (a b : Formula) : chi env (.and a b) = AndC (chi env a) (chi env b) := rfl
private theorem J_trans_imp (e : Nat) (a b : Formula) : J_trans e (.imp a b) = .imp (J_trans e a) (J_trans e b) := rfl
private theorem J_trans_and (e : Nat) (a b : Formula) : J_trans e (.and a b) = .and (J_trans e a) (J_trans e b) := rfl

private theorem zf_irrefl {V' : Type} (E' : V' → V' → Prop) (hM' : Model E') (x : V') (h : E' x x) : False := by
  have hpair := hM' fixedPair (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (fun _ => x)
  have hfound := hM' fixedFoundation (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) (fun _ => x)
  simp only [fixedPair, fixedFoundation, eval, pushValue] at hpair hfound
  obtain ⟨s, hs⟩ := hpair x x
  have hxs : E' x s := (hs x).2 (Or.inl rfl)
  obtain ⟨y, hys, hmin⟩ := hfound s ⟨x, hxs⟩
  have hyx : y = x := by rcases (hs y).1 hys with rfl | rfl <;> rfl
  rw [hyx] at hmin
  exact hmin x h hxs

private def freshLabel (env : List Nat) : Nat := env.foldr max 13 + 1

private theorem freshLabel_ge14 (env : List Nat) : 14 ≤ freshLabel env := by
  have aux : ∀ l : List Nat, 13 ≤ l.foldr max 13 := by
    intro l; induction l with | nil => simp | cons a as ih => simp only [List.foldr_cons]; omega
  unfold freshLabel; have := aux env; omega

private theorem freshLabel_gt (env : List Nat) (u : Nat) (hu : u ∈ env) : u < freshLabel env := by
  have aux : ∀ l : List Nat, ∀ x ∈ l, x ≤ l.foldr max 13 := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons a as ih =>
      intro x hx; simp only [List.foldr_cons]
      cases hx with | head => exact Nat.le_max_left _ _ | tail _ h => exact Nat.le_trans (ih x h) (Nat.le_max_right _ _)
  unfold freshLabel; have := aux env u hu; omega

private theorem freshLabel_not_mem (env : List Nat) : freshLabel env ∉ env :=
  fun h => Nat.lt_irrefl _ (freshLabel_gt env _ h)

private theorem chi_J_trans_rename (env1 env2 : List Nat) (φ : Formula) (r : Nat → Nat)
    (hφ : Bound φ env1.length)
    (hr_lt : ∀ i, i < env1.length → r i < env2.length)
    (hr_eq : ∀ i, i < env1.length → env2.getD (r i) 0 = env1.getD i 0) :
    chi (env2 ++ [10]) (J_trans env2.length (rename r φ)) = chi (env1 ++ [10]) (J_trans env1.length φ) := by
  let r' : Nat → Nat := fun i => if i < env1.length then r i else env2.length
  have hren : rename r' (J_trans env1.length φ) = J_trans env2.length (rename r φ) := by
    rw [provC_num_code_bridge.2.2.1 φ r' env1.length]
    simp only [r', Nat.lt_irrefl, ↓reduceIte]
    exact congrArg (J_trans env2.length) (rename_congr φ env1.length r' r hφ (fun i hi => if_pos hi))
  rw [← hren]
  exact provC_num_code_bridge.2.1 (J_trans env1.length φ) (env1 ++ [10]) (env2 ++ [10]) r'
    (by simpa [List.length_append] using provC_num_code_bridge.2.2.2.1 φ env1.length (env1.length + 1) (bound_mono φ hφ (Nat.le_succ _)) (Nat.lt_succ_self _))
    (fun i hi => by
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < env1.length
      · simp only [r', if_pos hlt, List.getD_eq_getElem?_getD, List.getElem?_append_left (hr_lt i hlt), List.getElem?_append_left hlt]
        have := hr_eq i hlt; simpa [List.getD_eq_getElem?_getD] using this
      · have hieq : i = env1.length := by omega
        subst hieq; simp [r', List.getD_eq_getElem?_getD])
    (fun i hi => by
      simp only [List.length_append, List.length_singleton] at hi ⊢
      by_cases hlt : i < env1.length
      · simp only [r', if_pos hlt]; have := hr_lt i hlt; omega
      · simp only [r', if_neg hlt]; omega)

private theorem mem_zipWith_iff {α β γ : Type} (f : α → β → γ) :
    ∀ (l1 : List α) (l2 : List β) (z : γ), z ∈ List.zipWith f l1 l2 ↔
      ∃ i, ∃ (h1 : i < l1.length) (h2 : i < l2.length), f l1[i] l2[i] = z
  | [], _, z => by simp
  | _ :: _, [], z => by simp
  | a :: as, b :: bs, z => by
    simp only [List.zipWith_cons_cons, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨i, h1, h2, heq⟩ := (mem_zipWith_iff f as bs z).mp h
        exact ⟨i + 1, Nat.succ_lt_succ h1, Nat.succ_lt_succ h2, heq⟩
    · rintro ⟨i, h1, h2, heq⟩
      cases i with
      | zero => exact Or.inl heq.symm
      | succ j => exact Or.inr ((mem_zipWith_iff f as bs z).mpr ⟨j, Nat.lt_of_succ_lt_succ h1, Nat.lt_of_succ_lt_succ h2, heq⟩)

private theorem pushValue_2 {α : Type} (s : Nat → α) (x y : α) (i : Nat) :
    pushValue (pushValue s x) y (2 + i) = s i := by rw [Nat.add_comm]; rfl
private theorem pushValue_4 {α : Type} (s : Nat → α) (a b c d : α) (i : Nat) :
    pushValue (pushValue (pushValue (pushValue s a) b) c) d (4 + i) = s i := by rw [Nat.add_comm]; rfl

/-! ### Part 2: Model Context, `IsNumPkg`, `HoldsAt`, and Base Predicates -/

section LiftCtx
variable (V : Type) (E : V → V → Prop) (hNE : Nonempty V) (hM : Model E)
include hNE hM

private abbrev NatV := { x : V // NatObject E x }

private theorem omega_ind (n : Nat) (body : Formula) (hb : Bound body (n + 1)) (params : Nat → V)
    (h0 : ∀ z, Empty E z → eval E body (pushValue params z))
    (hs : ∀ k k', NatObject E k → Succ E k k' → eval E body (pushValue params k) → eval E body (pushValue params k'))
    (k : V) (hk : NatObject E k) : eval E body (pushValue params k) :=
  (internal_calc_arith_sys V E hNE hM).2.1 n body hb params h0 hs k hk

private theorem nat_mem_nat {k j : V} (hk : NatObject E k) (hj : E j k) : NatObject E j :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.1.1 k j hk hj
private theorem nat_mem_trans {k i j : V} (hk : NatObject E k) (h1 : E i j) (h2 : E j k) : E i k :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.1.2.1 k i j hk h1 h2
private theorem nat_trich {a b : V} (ha : NatObject E a) (hb : NatObject E b) : E a b ∨ a = b ∨ E b a :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.1.2.2.1 a b ha hb
private theorem empty_uniq {z1 z2 : V} (h1 : Empty E z1) (h2 : Empty E z2) : z1 = z2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.1 z1 z2 h1 h2
private theorem succ_exists {a : V} (ha : NatObject E a) : ∃ b, Succ E a b ∧ NatObject E b :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.1 a ha
private theorem succ_uniq {a b1 b2 : V} (h1 : Succ E a b1) (h2 : Succ E a b2) : b1 = b2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.1 a b1 b2 h1 h2
private theorem succ_nat {a b : V} (ha : NatObject E a) (h : Succ E a b) : NatObject E b := by
  obtain ⟨b', hb', hbn⟩ := succ_exists V E hNE hM ha
  exact (succ_uniq V E hNE hM h hb').symm ▸ hbn
private theorem add_exists {a b : V} (ha : NatObject E a) (hb : NatObject E b) : ∃ c, PalomarZF207History.Add E a b c :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.1 a b ha hb
private theorem add_uniq {a b c1 c2 : V} (h1 : PalomarZF207History.Add E a b c1) (h2 : PalomarZF207History.Add E a b c2) : c1 = c2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.1 a b c1 c2 h1 h2
private theorem add_zero {a z : V} (ha : NatObject E a) (hz : Empty E z) : PalomarZF207History.Add E a z a :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.1 a z ha hz
private theorem add_succ {a b c b' c' : V} (h : PalomarZF207History.Add E a b c) (hb : Succ E b b') (hc : Succ E c c') : PalomarZF207History.Add E a b' c' :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.1 a b c b' c' h hb hc
private theorem mul_uniq {a b c1 c2 : V} (h1 : PalomarZF207History.Mul E a b c1) (h2 : PalomarZF207History.Mul E a b c2) : c1 = c2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 a b c1 c2 h1 h2
private theorem mul_zero {a z : V} (ha : NatObject E a) (hz : Empty E z) : PalomarZF207History.Mul E a z z :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 a z ha hz
private theorem mul_succ {a b p b' c : V} (h : PalomarZF207History.Mul E a b p) (hb : Succ E b b') (hc : PalomarZF207History.Add E p a c) : PalomarZF207History.Mul E a b' c :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1 a b p b' c h hb hc
private theorem cantor_uniq {a b z1 z2 : V} (h1 : Cantor E a b z1) (h2 : Cantor E a b z2) : z1 = z2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b z1 z2 h1 h2

private noncomputable def numV (m : Nat) : NatV V E :=
  let h := (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩
private theorem numV_spec (m : Nat) : Numeral E m (numV V E hNE hM m).val :=
  (Classical.choose_spec ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m)).2
private theorem numeral_uniq (m : Nat) {x y : V} (hx : Numeral E m x) (hy : Numeral E m y) : x = y :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m x y hx hy
private theorem numeral_eq_numV {m : Nat} {x : V} (hx : Numeral E m x) : x = (numV V E hNE hM m).val :=
  numeral_uniq V E hNE hM m hx (numV_spec V E hNE hM m)

private noncomputable def icV (a b : NatV V E) : NatV V E :=
  let h := ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).1
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩
private theorem icV_spec (a b : NatV V E) : CalcIc E a.val b.val (icV V E hNE hM a b).val :=
  (Classical.choose_spec ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).1).2
private noncomputable def ucV (a b : NatV V E) : NatV V E :=
  let h := ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).2.1
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩
private theorem ucV_spec (a b : NatV V E) : CalcUc E a.val b.val (ucV V E hNE hM a b).val :=
  (Classical.choose_spec ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).2.1).2
private noncomputable def ncV (a : NatV V E) : NatV V E := icV V E hNE hM a (numV V E hNE hM 1)
private theorem ncV_spec (a : NatV V E) : CalcNc E a.val (ncV V E hNE hM a).val :=
  ⟨(numV V E hNE hM 1).val, numV_spec V E hNE hM 1, icV_spec V E hNE hM a (numV V E hNE hM 1)⟩

private theorem calcIc_uniq {a b r1 r2 : V} (h1 : CalcIc E a b r1) (h2 : CalcIc E a b r2) : r1 = r2 := by
  obtain ⟨p1, f1, hp1, hf1, hm1⟩ := h1; obtain ⟨p2, f2, hp2, hf2, hm2⟩ := h2
  have hp := cantor_uniq V E hNE hM hp1 hp2; have hf := numeral_uniq V E hNE hM 4 hf1 hf2
  subst hp; subst hf; exact mul_uniq V E hNE hM hm1 hm2
private theorem calcUc_uniq {a b r1 r2 : V} (h1 : CalcUc E a b r1) (h2 : CalcUc E a b r2) : r1 = r2 := by
  obtain ⟨p1, f1, q1, t1, hp1, hf1, hm1, ht1, ha1⟩ := h1; obtain ⟨p2, f2, q2, t2, hp2, hf2, hm2, ht2, ha2⟩ := h2
  have hp := cantor_uniq V E hNE hM hp1 hp2; have hf := numeral_uniq V E hNE hM 4 hf1 hf2
  subst hp; subst hf
  have hq := mul_uniq V E hNE hM hm1 hm2; have ht := numeral_uniq V E hNE hM 2 ht1 ht2
  subst hq; subst ht; exact add_uniq V E hNE hM ha1 ha2
private theorem calcNc_uniq {a r1 r2 : V} (h1 : CalcNc E a r1) (h2 : CalcNc E a r2) : r1 = r2 := by
  obtain ⟨o1, ho1, hi1⟩ := h1; obtain ⟨o2, ho2, hi2⟩ := h2
  have ho := numeral_uniq V E hNE hM 1 ho1 ho2; subst ho; exact calcIc_uniq V E hNE hM hi1 hi2

private theorem icV_num (a b : Nat) : icV V E hNE hM (numV V E hNE hM a) (numV V E hNE hM b) = numV V E hNE hM (Ic a b) :=
  Subtype.ext (calcIc_uniq V E hNE hM (icV_spec V E hNE hM _ _)
    ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b _ _ _
      (numV_spec V E hNE hM a) (numV_spec V E hNE hM b) (numV_spec V E hNE hM (Ic a b))))
private theorem ucV_num (a b : Nat) : ucV V E hNE hM (numV V E hNE hM a) (numV V E hNE hM b) = numV V E hNE hM (Uc a b) :=
  Subtype.ext (calcUc_uniq V E hNE hM (ucV_spec V E hNE hM _ _)
    ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a b _ _ _
      (numV_spec V E hNE hM a) (numV_spec V E hNE hM b) (numV_spec V E hNE hM (Uc a b))))

private noncomputable def hilbSysV : HilbSys (NatV V E) where
  zero := numV V E hNE hM 0
  one := numV V E hNE hM 1
  ic := icV V E hNE hM
  uc := ucV V E hNE hM
  prov := fun x => InternalProvC E x.val
  mp := fun {a b} h1 h2 => zf_beta_coding.2.2.1 V E hNE hM a.val b.val _ b.2 (icV_spec V E hNE hM a b) h1 h2
  gen := fun a {b} h => zf_beta_coding.2.2.2 V E hNE hM a.val b.val _ a.2 (ucV V E hNE hM a b).2 (ucV_spec V E hNE hM a b) h
  pc_K := fun a b => (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.1 a.val b.val _ _ a.2 b.2 (icV_spec V E hNE hM b a) (icV_spec V E hNE hM a _)
  pc_S := fun a b c => (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.2.1 a.val b.val c.val _ _ _ _ _ _ a.2 b.2 c.2
      (icV_spec V E hNE hM b c) (icV_spec V E hNE hM a _) (icV_spec V E hNE hM a b) (icV_spec V E hNE hM a c) (icV_spec V E hNE hM _ _) (icV_spec V E hNE hM _ _)
  pc_Peirce := fun a b => (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.2.2.1 a.val b.val _ _ _ a.2 b.2
      (icV_spec V E hNE hM a b) (icV_spec V E hNE hM _ a) (icV_spec V E hNE hM _ a)
  pc_efq := fun a => (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.2.2.2.1 _ a.val _ (numV_spec V E hNE hM 1) a.2 (icV_spec V E hNE hM (numV V E hNE hM 1) a)
  ax_h1 := fun x y => zf_beta_coding.2.1 V E hNE hM _ (icV V E hNE hM _ x).2
      (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, x.2, y.2, _, _, _, _, ucV_spec V E hNE hM y x, ncV_spec V E hNE hM _, ucV_spec V E hNE hM y _, ncV_spec V E hNE hM _, icV_spec V E hNE hM _ x⟩)))
  ax_h2 := fun x y z => zf_beta_coding.2.1 V E hNE hM _ (icV V E hNE hM _ _).2
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, z.val, x.2, y.2, z.2, _, _, _, _, ucV_spec V E hNE hM z x, ucV_spec V E hNE hM y _, ucV_spec V E hNE hM y x, ucV_spec V E hNE hM z _, icV_spec V E hNE hM _ _⟩))))
  ax_h6 := fun x y z => zf_beta_coding.2.1 V E hNE hM _ (icV V E hNE hM _ _).2
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, z.val, x.2, y.2, z.2, _, _, _, _, _, ucV_spec V E hNE hM y z, icV_spec V E hNE hM z x, ucV_spec V E hNE hM y _, ucV_spec V E hNE hM y x, icV_spec V E hNE hM _ _, icV_spec V E hNE hM _ _⟩))))))))

private theorem andCV_num (a b : Nat) : (hilbSysV V E hNE hM).andC (numV V E hNE hM a) (numV V E hNE hM b) = numV V E hNE hM (AndC a b) := by
  dsimp only [HilbSys.andC, HilbSys.nc, hilbSysV]; rw [icV_num, icV_num, icV_num]; rfl
private theorem foldr_icV_num : ∀ (L : List Nat) (a : Nat),
    (L.map (numV V E hNE hM)).foldr (hilbSysV V E hNE hM).ic (numV V E hNE hM a) = numV V E hNE hM (L.foldr Ic a)
  | [], _ => rfl
  | g :: gs, a => by simp only [List.map_cons, List.foldr_cons]; rw [foldr_icV_num gs a]; exact icV_num V E hNE hM g _

private noncomputable def C_emptyV : NatV V E := numV V E hNE hM C_empty
private noncomputable def D_lblV (v : Nat) : NatV V E := numV V E hNE hM (D_lbl v)
private noncomputable def Eq_lblV (v w : Nat) : NatV V E := numV V E hNE hM (Eq_lbl v w)
private noncomputable def S_lblV (v w : Nat) : NatV V E := numV V E hNE hM (S_lbl v w)

private theorem vac_chi (env : List Nat) (henv : ∀ x, x ∈ env → 10 ≤ x)
    (θ : Formula) (hθ : Bound θ env.length) (v : Nat) (hv : 10 ≤ v) (hvnot : v ∉ env) :
    (hilbSysV V E hNE hM).Vac (numV V E hNE hM v) (numV V E hNE hM (chi env θ)) := by
  have hpr := provC_num_code_bridge.2.2.2.2.2.1 V E hNE hM env henv θ hθ v hv hvnot
    (numV V E hNE hM (Ic (chi env θ) (Uc v (chi env θ)))).val (numV_spec V E hNE hM _)
  change InternalProvC E _
  dsimp only [hilbSysV]; rw [ucV_num, icV_num]; exact hpr

private theorem vac_C_empty (v : Nat) (hv : 11 ≤ v) :
    (hilbSysV V E hNE hM).Vac (numV V E hNE hM v) (C_emptyV V E hNE hM) :=
  vac_chi V E hNE hM [10] (fun x hx => by simp at hx; omega) (fEmpty 0) (bound_fEmpty 0 1 (by omega)) v (by omega) (by simp; omega)

private theorem vac_D_lbl (v w : Nat) (hv : 11 ≤ v) (hw : 11 ≤ w) (hne : v ≠ w) :
    (hilbSysV V E hNE hM).Vac (numV V E hNE hM v) (D_lblV V E hNE hM w) :=
  vac_chi V E hNE hM [w, 10] (fun x hx => by simp at hx; omega) (fDomE 1 0) (bound_fDomE 1 0 2 (by omega) (by omega)) v (by omega) (by simp [hne]; omega)

private theorem zf_to_V_ctx (env : List Nat) (henv : ∀ x, x ∈ env → 11 ≤ x)
    (φ : Formula) (hφ : Bound φ env.length)
    (hvalid : ∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V', eval E' φ s) :
    (hilbSysV V E hNE hM).ProvCtx (env.map (D_lblV V E hNE hM) ++ [C_emptyV V E hNE hM])
      (numV V E hNE hM (chi (env ++ [10]) (J_trans env.length φ))) := by
  let L : List Nat := env.map (fun w => chi [w, 10] (fDomE 1 0)) ++ [chi [10] (fEmpty 0)]
  have hpr := provC_num_code_bridge.2.2.2.2.2.2.1 V E hNE hM env henv φ hφ hvalid
    (numV V E hNE hM (L.foldr Ic (chi (env ++ [10]) (J_trans env.length φ)))).val (numV_spec V E hNE hM _)
  have hmap : L.map (numV V E hNE hM) = env.map (D_lblV V E hNE hM) ++ [C_emptyV V E hNE hM] := by
    simp only [L, List.map_append, List.map_map, List.map_cons, List.map_nil]; rfl
  change InternalProvC E _
  rw [← hmap, foldr_icV_num V E hNE hM L]
  exact hpr

/-! #### `eval` Bridge for `fProv`, `fCalcAndC`, `fCalcExC`, `fProvCtx`, `fIsNumRel` -/

private theorem eval_fProv (a : Nat) (s : Nat → V) : eval E (fProv a) s ↔ InternalProvC E (s a) := by
  rw [fProv, eval_rename, (internal_calc_arith_sys V E hNE hM).1]

private theorem eval_fCalcAndC (a b r : Nat) (s : Nat → V) (aV bV : NatV V E) (ha : s a = aV.val) (hb : s b = bV.val) :
    eval E (fCalcAndC a b r) s ↔ s r = ((hilbSysV V E hNE hM).andC aV bV).val := by
  simp only [fCalcAndC, eval, eval_fCalcNc, eval_fCalcIc, pushValue, ha, hb]
  constructor
  · rintro ⟨w1, w0, hw1, hw0, hres⟩
    have h1 := calcNc_uniq V E hNE hM hw1 (ncV_spec V E hNE hM bV); subst h1
    have h0 := calcIc_uniq V E hNE hM hw0 (icV_spec V E hNE hM aV _); subst h0
    exact calcNc_uniq V E hNE hM hres (ncV_spec V E hNE hM _)
  · intro heq; rw [heq]
    exact ⟨_, _, ncV_spec V E hNE hM bV, icV_spec V E hNE hM aV _, ncV_spec V E hNE hM _⟩

private theorem eval_fCalcExC (v b r : Nat) (s : Nat → V) (vV bV : NatV V E) (hv : s v = vV.val) (hb : s b = bV.val) :
    eval E (fCalcExC v b r) s ↔ s r = ((hilbSysV V E hNE hM).exC vV bV).val := by
  simp only [fCalcExC, eval, eval_fCalcNc, eval_fCalcUc, pushValue, hv, hb]
  constructor
  · rintro ⟨w1, w0, hw1, hw0, hres⟩
    have h1 := calcNc_uniq V E hNE hM hw1 (ncV_spec V E hNE hM bV); subst h1
    have h0 := calcUc_uniq V E hNE hM hw0 (ucV_spec V E hNE hM vV _); subst h0
    exact calcNc_uniq V E hNE hM hres (ncV_spec V E hNE hM _)
  · intro heq; rw [heq]
    exact ⟨_, _, ncV_spec V E hNE hM bV, ucV_spec V E hNE hM vV _, ncV_spec V E hNE hM _⟩

private theorem eval_fFoldIcAux : ∀ (Γ : List Nat) (ΓV : List (NatV V E)) (d a r : Nat) (s : Nat → V) (aV : NatV V E),
    Γ.map (fun g => s (g + d)) = ΓV.map Subtype.val → s (a + d) = aV.val →
    (eval E (fFoldIcAux d Γ a r) s ↔ s r = (ΓV.foldr (hilbSysV V E hNE hM).ic aV).val)
  | [], [], _, _, _, _, _, _, ha => by simp only [fFoldIcAux, eval, List.foldr_nil, ha]; exact eq_comm
  | [], _ :: _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _ => by simp at h
  | g :: gs, gV :: gsV, d, a, r, s, aV, hΓ, ha => by
    simp only [List.map_cons, List.cons.injEq] at hΓ
    simp only [fFoldIcAux, eval, eval_fCalcIc, List.foldr_cons, pushValue]
    constructor
    · rintro ⟨w, hw, hic⟩
      have hw' := (eval_fFoldIcAux gs gsV (d + 1) a 0 (pushValue s w) aV (by simpa [pushValue] using hΓ.2) (by simpa [pushValue] using ha)).mp hw
      simp only [pushValue] at hw'
      rw [hΓ.1, hw'] at hic; exact calcIc_uniq V E hNE hM hic (icV_spec V E hNE hM gV _)
    · intro heq
      refine ⟨(gsV.foldr (hilbSysV V E hNE hM).ic aV).val,
        (eval_fFoldIcAux gs gsV (d + 1) a 0 (pushValue s _) aV (by simpa [pushValue] using hΓ.2) (by simpa [pushValue] using ha)).mpr rfl, ?_⟩
      rw [hΓ.1, heq]; exact icV_spec V E hNE hM gV _

private theorem eval_fProvCtx (Γ : List Nat) (ΓV : List (NatV V E)) (a : Nat) (s : Nat → V) (aV : NatV V E)
    (hΓ : Γ.map s = ΓV.map Subtype.val) (ha : s a = aV.val) :
    eval E (fProvCtx Γ a) s ↔ (hilbSysV V E hNE hM).ProvCtx ΓV aV := by
  simp only [fProvCtx, eval]
  constructor
  · rintro ⟨w, hw, hpr⟩
    have hw' := (eval_fFoldIcAux V E hNE hM Γ ΓV 1 a 0 (pushValue s w) aV (by simpa [pushValue] using hΓ) (by simpa [pushValue] using ha)).mp hw
    have hpr' := (eval_fProv V E hNE hM 0 (pushValue s w)).mp hpr
    simp only [pushValue] at hpr'; change InternalProvC E _; exact hw' ▸ hpr'
  · intro hpr
    exact ⟨_, (eval_fFoldIcAux V E hNE hM Γ ΓV 1 a 0 (pushValue s _) aV (by simpa [pushValue] using hΓ) (by simpa [pushValue] using ha)).mpr rfl,
      (eval_fProv V E hNE hM 0 (pushValue s _)).mpr hpr⟩

/-! #### `IsNumPkg` and `HoldsAt` Combinators -/

private structure IsNumPkg where
  n11 : V → V
  n12 : V → V
  fP : Formula
  ps : Nat → V
  hfPb : Bound fP 11
  hn_nat : ∀ k, NatObject E k → NatObject E (n11 k) ∧ NatObject E (n12 k)
  hfP_iff : ∀ k r11 r12, NatObject E k →
    (eval E fP (pushValue (pushValue (pushValue ps k) r11) r12) ↔
      NatObject E r11 ∧ NatObject E r12 ∧ r11 = n11 k ∧ r12 = n12 k)
  isNumV : Nat → NatV V E → NatV V E
  isNumV_def : ∀ v, 14 ≤ v → ∀ k : NatV V E,
    isNumV v k = (hilbSysV V E hNE hM).exC (numV V E hNE hM 11)
      ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM 11)
        ((hilbSysV V E hNE hM).andC ⟨n11 k.val, (hn_nat k.val k.2).1⟩ (Eq_lblV V E hNE hM 11 v)))
  isNumV_vac : ∀ w v, 12 ≤ w → 14 ≤ v → w ≠ v → ∀ k : NatV V E,
    (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM w) (isNumV v k)
  isNumV_exists : ∀ v, 14 ≤ v → ∀ k : NatV V E,
    (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).exC (numV V E hNE hM v) ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM v) (isNumV v k)))
  isNumV_uniq : ∀ v w, 14 ≤ v → 14 ≤ w → v ≠ w → ∀ k : NatV V E,
    (hilbSysV V E hNE hM).ProvCtx [isNumV v k, isNumV w k, D_lblV V E hNE hM v, D_lblV V E hNE hM w, C_emptyV V E hNE hM]
      (Eq_lblV V E hNE hM v w)
  isNumV_zero : ∀ v, 14 ≤ v → ∀ z : NatV V E, Empty E z.val →
    (hilbSysV V E hNE hM).ProvCtx [isNumV v z, D_lblV V E hNE hM v, C_emptyV V E hNE hM]
      (numV V E hNE hM (chi [v, 10] (J_trans 1 (fEmpty 0))))
  isNumV_succ : ∀ u v, 14 ≤ u → 14 ≤ v → u ≠ v → ∀ k k' : NatV V E, Succ E k.val k'.val →
    (hilbSysV V E hNE hM).ProvCtx [isNumV u k, isNumV v k', D_lblV V E hNE hM u, D_lblV V E hNE hM v, C_emptyV V E hNE hM]
      (S_lblV V E hNE hM u v)

private theorem eval_fIsNumRel (P : IsNumPkg V E hNE hM) (v : Nat) (hv : 14 ≤ v)
    (psBase kIdx v11Idx d11Idx eqIdx outIdx : Nat) (s : Nat → V) (k : NatV V E)
    (hps : ∀ i, i < 8 → s (psBase + i) = P.ps i)
    (hk : s kIdx = k.val)
    (hv11 : s v11Idx = (numV V E hNE hM 11).val)
    (hd11 : s d11Idx = (D_lblV V E hNE hM 11).val)
    (heq : s eqIdx = (Eq_lblV V E hNE hM 11 v).val) :
    eval E (fIsNumRel P.fP psBase kIdx v11Idx d11Idx eqIdx outIdx) s ↔ s outIdx = (P.isNumV v k).val := by
  let S := hilbSysV V E hNE hM
  let n11V : NatV V E := ⟨P.n11 k.val, (P.hn_nat k.val k.2).1⟩
  let a1V := S.andC n11V (Eq_lblV V E hNE hM 11 v)
  let a2V := S.andC (D_lblV V E hNE hM 11) a1V
  have his : P.isNumV v k = S.exC (numV V E hNE hM 11) a2V := P.isNumV_def v hv k
  simp only [fIsNumRel, eval]
  constructor
  · rintro ⟨r11, r12, a1, a2, hp, ha1, ha2, hex⟩
    let s4 := pushValue (pushValue (pushValue (pushValue s r11) r12) a1) a2
    rw [eval_rename] at hp
    have hp' := (eval_congr_bound E P.fP 11 _ (pushValue (pushValue (pushValue P.ps k.val) r11) r12) P.hfPb (fun i hi => by
      match i with
      | 0 => rfl | 1 => rfl | 2 => simpa [s4, pushValue] using hk
      | j + 3 => simpa [s4, pushValue] using hps j (by omega))).mp hp
    obtain ⟨_, _, rfl, rfl⟩ := (P.hfP_iff k.val r11 r12 k.2).mp hp'
    have ha1' : a1 = a1V.val := (eval_fCalcAndC V E hNE hM 3 (eqIdx + 4) 1 s4 n11V (Eq_lblV V E hNE hM 11 v) rfl (by simpa [s4, pushValue] using heq)).mp ha1
    have ha2' : a2 = a2V.val := (eval_fCalcAndC V E hNE hM (d11Idx + 4) 1 0 s4 (D_lblV V E hNE hM 11) a1V (by simpa [s4, pushValue] using hd11) (by simpa [s4, pushValue] using ha1')).mp ha2
    have hex' := (eval_fCalcExC V E hNE hM (v11Idx + 4) 0 (outIdx + 4) s4 (numV V E hNE hM 11) a2V (by simpa [s4, pushValue] using hv11) (by simpa [s4, pushValue] using ha2')).mp hex
    simpa [s4, pushValue, his] using hex'
  · intro hout
    refine ⟨n11V.val, P.n12 k.val, a1V.val, a2V.val, ?_, ?_, ?_, ?_⟩
    · rw [eval_rename]
      exact (eval_congr_bound E P.fP 11 _ (pushValue (pushValue (pushValue P.ps k.val) n11V.val) (P.n12 k.val)) P.hfPb (fun i hi => by
        match i with
        | 0 => rfl | 1 => rfl | 2 => simpa [pushValue] using hk
        | j + 3 => simpa [pushValue] using hps j (by omega))).mpr
        ((P.hfP_iff k.val n11V.val (P.n12 k.val) k.2).mpr ⟨n11V.2, (P.hn_nat k.val k.2).2, rfl, rfl⟩)
    · exact (eval_fCalcAndC V E hNE hM 3 (eqIdx + 4) 1 _ n11V (Eq_lblV V E hNE hM 11 v) rfl (by simpa [pushValue] using heq)).mpr rfl
    · exact (eval_fCalcAndC V E hNE hM (d11Idx + 4) 1 0 _ (D_lblV V E hNE hM 11) a1V (by simpa [pushValue] using hd11) rfl).mpr rfl
    · exact (eval_fCalcExC V E hNE hM (v11Idx + 4) 0 (outIdx + 4) _ (numV V E hNE hM 11) a2V (by simpa [pushValue] using hv11) rfl).mpr (by simpa [pushValue, his] using hout)

private def HoldsAt (P : IsNumPkg V E hNE hM) (env : List Nat) (φ : Formula) (ks : List (NatV V E)) : Prop :=
  (hilbSysV V E hNE hM).ProvCtx
    (List.zipWith P.isNumV env ks ++ env.map (D_lblV V E hNE hM) ++ [C_emptyV V E hNE hM])
    (numV V E hNE hM (chi (env ++ [10]) (J_trans env.length φ)))

private theorem holdsAt_1_iff (P : IsNumPkg V E hNE hM) (v0 : Nat) (φ : Formula) (k0 : NatV V E) :
    HoldsAt V E hNE hM P [v0] φ [k0] ↔
    (hilbSysV V E hNE hM).ProvCtx [P.isNumV v0 k0, D_lblV V E hNE hM v0, C_emptyV V E hNE hM]
      (numV V E hNE hM (chi [v0, 10] (J_trans 1 φ))) := Iff.rfl

private theorem holdsAt_2_iff (P : IsNumPkg V E hNE hM) (v0 v1 : Nat) (φ : Formula) (k0 k1 : NatV V E) :
    HoldsAt V E hNE hM P [v0, v1] φ [k0, k1] ↔
    (hilbSysV V E hNE hM).ProvCtx [P.isNumV v0 k0, P.isNumV v1 k1, D_lblV V E hNE hM v0, D_lblV V E hNE hM v1, C_emptyV V E hNE hM]
      (numV V E hNE hM (chi [v0, v1, 10] (J_trans 2 φ))) := Iff.rfl

private theorem holdsAt_3_iff (P : IsNumPkg V E hNE hM) (v0 v1 v2 : Nat) (φ : Formula) (k0 k1 k2 : NatV V E) :
    HoldsAt V E hNE hM P [v0, v1, v2] φ [k0, k1, k2] ↔
    (hilbSysV V E hNE hM).ProvCtx [P.isNumV v0 k0, P.isNumV v1 k1, P.isNumV v2 k2, D_lblV V E hNE hM v0, D_lblV V E hNE hM v1, D_lblV V E hNE hM v2, C_emptyV V E hNE hM]
      (numV V E hNE hM (chi [v0, v1, v2, 10] (J_trans 3 φ))) := Iff.rfl

private theorem holds_zf (P : IsNumPkg V E hNE hM) (env : List Nat) (henv : ∀ u, u ∈ env → 14 ≤ u)
    (φ : Formula) (hφ : Bound φ env.length) (ks : List (NatV V E))
    (hvalid : ∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V', eval E' φ s) :
    HoldsAt V E hNE hM P env φ ks := by
  have h := zf_to_V_ctx V E hNE hM env (fun u hu => by have := henv u hu; omega) φ hφ hvalid
  refine (hilbSysV V E hNE hM).ctx_wk (fun x hx => ?_) h
  simp only [List.mem_append] at hx ⊢
  rcases hx with h1 | h2
  · exact Or.inl (Or.inr h1)
  · exact Or.inr h2

private theorem holds_mp (P : IsNumPkg V E hNE hM) {env : List Nat} {φ ψ : Formula} {ks : List (NatV V E)}
    (h1 : HoldsAt V E hNE hM P env (.imp φ ψ) ks) (h2 : HoldsAt V E hNE hM P env φ ks) :
    HoldsAt V E hNE hM P env ψ ks := by
  unfold HoldsAt at h1 h2 ⊢
  rw [J_trans_imp, chi_imp, ← icV_num V E hNE hM] at h1
  exact (hilbSysV V E hNE hM).ctx_impE h1 h2

private theorem holds_and (P : IsNumPkg V E hNE hM) {env : List Nat} {φ ψ : Formula} {ks : List (NatV V E)}
    (h1 : HoldsAt V E hNE hM P env φ ks) (h2 : HoldsAt V E hNE hM P env ψ ks) :
    HoldsAt V E hNE hM P env (.and φ ψ) ks := by
  unfold HoldsAt at h1 h2 ⊢
  rw [J_trans_and, chi_and, ← andCV_num V E hNE hM]
  exact (hilbSysV V E hNE hM).ctx_andI h1 h2

private theorem holds_zf1 (P : IsNumPkg V E hNE hM) {env : List Nat} (henv : ∀ u, u ∈ env → 14 ≤ u)
    {φ ψ : Formula} (hφ : Bound φ env.length) (hψ : Bound ψ env.length) {ks : List (NatV V E)}
    (hvalid : ∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V', eval E' φ s → eval E' ψ s)
    (h1 : HoldsAt V E hNE hM P env φ ks) : HoldsAt V E hNE hM P env ψ ks :=
  holds_mp V E hNE hM P (holds_zf V E hNE hM P env henv (.imp φ ψ) ⟨hφ, hψ⟩ ks hvalid) h1

private theorem holds_zf2 (P : IsNumPkg V E hNE hM) {env : List Nat} (henv : ∀ u, u ∈ env → 14 ≤ u)
    {φ1 φ2 ψ : Formula} (h1b : Bound φ1 env.length) (h2b : Bound φ2 env.length) (hψ : Bound ψ env.length) {ks : List (NatV V E)}
    (hvalid : ∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V', eval E' φ1 s → eval E' φ2 s → eval E' ψ s)
    (h1 : HoldsAt V E hNE hM P env φ1 ks) (h2 : HoldsAt V E hNE hM P env φ2 ks) : HoldsAt V E hNE hM P env ψ ks :=
  holds_mp V E hNE hM P (holds_mp V E hNE hM P (holds_zf V E hNE hM P env henv (.imp φ1 (.imp φ2 ψ)) ⟨h1b, h2b, hψ⟩ ks hvalid) h1) h2

private theorem holds_zf3 (P : IsNumPkg V E hNE hM) {env : List Nat} (henv : ∀ u, u ∈ env → 14 ≤ u)
    {φ1 φ2 φ3 ψ : Formula} (h1b : Bound φ1 env.length) (h2b : Bound φ2 env.length) (h3b : Bound φ3 env.length) (hψ : Bound ψ env.length) {ks : List (NatV V E)}
    (hvalid : ∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V', eval E' φ1 s → eval E' φ2 s → eval E' φ3 s → eval E' ψ s)
    (h1 : HoldsAt V E hNE hM P env φ1 ks) (h2 : HoldsAt V E hNE hM P env φ2 ks) (h3 : HoldsAt V E hNE hM P env φ3 ks) : HoldsAt V E hNE hM P env ψ ks :=
  holds_mp V E hNE hM P (holds_mp V E hNE hM P (holds_mp V E hNE hM P (holds_zf V E hNE hM P env henv (.imp φ1 (.imp φ2 (.imp φ3 ψ))) ⟨h1b, h2b, h3b, hψ⟩ ks hvalid) h1) h2) h3

private theorem holds_or1 (P : IsNumPkg V E hNE hM) {env : List Nat} (henv : ∀ u, u ∈ env → 14 ≤ u)
    {φ ψ : Formula} (hφ : Bound φ env.length) (hψ : Bound ψ env.length) {ks : List (NatV V E)}
    (h : HoldsAt V E hNE hM P env φ ks) : HoldsAt V E hNE hM P env (.or φ ψ) ks :=
  holds_zf1 V E hNE hM P henv (ψ := .or φ ψ) hφ ⟨hφ, hψ⟩ (fun _ _ _ _ _ h1 => Or.inl h1) h

private theorem holds_or2 (P : IsNumPkg V E hNE hM) {env : List Nat} (henv : ∀ u, u ∈ env → 14 ≤ u)
    {φ ψ : Formula} (hφ : Bound φ env.length) (hψ : Bound ψ env.length) {ks : List (NatV V E)}
    (h : HoldsAt V E hNE hM P env ψ ks) : HoldsAt V E hNE hM P env (.or φ ψ) ks :=
  holds_zf1 V E hNE hM P henv (ψ := .or φ ψ) hψ ⟨hφ, hψ⟩ (fun _ _ _ _ _ h2 => Or.inr h2) h

private theorem holds_rename (P : IsNumPkg V E hNE hM) {env1 env2 : List Nat} {ks1 ks2 : List (NatV V E)}
    {φ : Formula} (r : Nat → Nat) (hφ : Bound φ env1.length)
    (hr_lt : ∀ i, i < env1.length → r i < env2.length)
    (hr_eq : ∀ i, i < env1.length → env2.getD (r i) 0 = env1.getD i 0)
    (hzip : ∀ g, g ∈ List.zipWith P.isNumV env1 ks1 → g ∈ List.zipWith P.isNumV env2 ks2)
    (hD : ∀ u, u ∈ env1 → u ∈ env2)
    (h : HoldsAt V E hNE hM P env1 φ ks1) : HoldsAt V E hNE hM P env2 (rename r φ) ks2 := by
  unfold HoldsAt at h ⊢
  rw [chi_J_trans_rename env1 env2 φ r hφ hr_lt hr_eq]
  refine (hilbSysV V E hNE hM).ctx_wk (fun x hx => ?_) h
  simp only [List.mem_append, List.mem_map] at hx ⊢
  rcases hx with (h1 | ⟨u, hu, rfl⟩) | h3
  · exact Or.inl (Or.inl (hzip x h1))
  · exact Or.inl (Or.inr ⟨u, hD u hu, rfl⟩)
  · exact Or.inr h3

private theorem holds_shift (P : IsNumPkg V E hNE hM) {env : List Nat} {ks : List (NatV V E)}
    {φ : Formula} (v : Nat) (w : NatV V E) (hφ : Bound φ env.length)
    (h : HoldsAt V E hNE hM P env φ ks) : HoldsAt V E hNE hM P (v :: env) (shift φ) (w :: ks) :=
  holds_rename V E hNE hM P Nat.succ hφ
    (fun _ hi => Nat.succ_lt_succ hi)
    (fun _ _ => rfl)
    (fun _ hg => List.mem_cons_of_mem _ hg)
    (fun _ hu => List.mem_cons_of_mem _ hu) h

private theorem holds_elim_head (P : IsNumPkg V E hNE hM) {v : Nat} (hv : 14 ≤ v)
    {env : List Nat} (hvnot : v ∉ env) (henv : ∀ u, u ∈ env → 14 ≤ u)
    {ks : List (NatV V E)} {w : NatV V E} {ψ : Formula} (hψ : Bound ψ env.length)
    (h : HoldsAt V E hNE hM P (v :: env) (shift ψ) (w :: ks)) :
    HoldsAt V E hNE hM P env ψ ks := by
  let S := hilbSysV V E hNE hM
  let E0 := C_emptyV V E hNE hM
  unfold HoldsAt at h ⊢
  rw [show shift ψ = rename Nat.succ ψ from rfl] at h
  rw [chi_J_trans_rename env (v :: env) ψ Nat.succ hψ (fun _ hi => Nat.succ_lt_succ hi) (fun _ _ => rfl)] at h
  let Γ := List.zipWith P.isNumV env ks ++ env.map (D_lblV V E hNE hM)
  have hbody : S.ProvCtx (S.andC (D_lblV V E hNE hM v) (P.isNumV v w) :: (Γ ++ [E0]))
      (numV V E hNE hM (chi (env ++ [10]) (J_trans env.length ψ))) := by
    have hD : S.ProvCtx (S.andC (D_lblV V E hNE hM v) (P.isNumV v w) :: (Γ ++ [E0])) (D_lblV V E hNE hM v) :=
      S.ctx_andE1 (S.ctx_mem List.mem_cons_self)
    have hI : S.ProvCtx (S.andC (D_lblV V E hNE hM v) (P.isNumV v w) :: (Γ ++ [E0])) (P.isNumV v w) :=
      S.ctx_andE2 (S.ctx_mem List.mem_cons_self)
    refine S.ctx_cut_list h (fun d hd => ?_)
    simp only [List.zipWith_cons_cons, List.map_cons, List.cons_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | (h1 | rfl | h2) | rfl
    · exact hI
    · exact S.ctx_mem (List.mem_cons_of_mem _ (List.mem_append_left [E0] (List.mem_append_left _ h1)))
    · exact hD
    · exact S.ctx_mem (List.mem_cons_of_mem _ (List.mem_append_left [E0] (List.mem_append_right _ h2)))
    · exact S.ctx_mem (List.mem_cons_of_mem _ (List.mem_append_right Γ List.mem_cons_self))
  refine S.ex_elim_under (E0 := E0) (v := numV V E hNE hM v) (Γ := Γ) (vac_C_empty V E hNE hM v (by omega))
    (fun g hg => ?_) ?_
    (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_append_right Γ List.mem_cons_self | tail _ h => cases h)
      (P.isNumV_exists v hv w))
    hbody
  · simp only [Γ, List.mem_append, List.mem_map] at hg
    rcases hg with hz | ⟨u, hu, rfl⟩
    · obtain ⟨i, h1, h2, rfl⟩ := (mem_zipWith_iff P.isNumV env ks g).mp hz
      have hu : env[i] ∈ env := List.getElem_mem h1
      have hne : v ≠ env[i] := fun heq => hvnot (heq ▸ hu)
      exact P.isNumV_vac v env[i] (by omega) (henv _ hu) hne ks[i]
    · have hne : v ≠ u := fun heq => hvnot (heq ▸ hu)
      exact S.ctx_lift (vac_D_lbl V E hNE hM v u (by omega) (by have := henv u hu; omega) hne)
  · refine S.ctx_lift (vac_chi V E hNE hM (env ++ [10])
      (fun x hx => by simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with h1 | rfl; have := henv x h1; omega; omega)
      (J_trans env.length ψ)
      ((by simp : env.length + 1 = (env ++ [10]).length) ▸
        provC_num_code_bridge.2.2.2.1 ψ env.length (env.length + 1) (bound_mono ψ hψ (Nat.le_succ _)) (Nat.lt_succ_self _))
      v (by omega) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hvnot, by omega⟩))

private theorem holds_exI (P : IsNumPkg V E hNE hM) {v : Nat} (hv : 14 ≤ v)
    {env : List Nat} (hvnot : v ∉ env) (henv : ∀ u, u ∈ env → 14 ≤ u)
    {ks : List (NatV V E)} {w : NatV V E} {α : Formula} (hα : Bound α (env.length + 1))
    (h : HoldsAt V E hNE hM P (v :: env) α (w :: ks)) :
    HoldsAt V E hNE hM P env (.ex α) ks := by
  have henv' : ∀ u, u ∈ v :: env → 14 ≤ u := fun u hu => by cases hu with | head => exact hv | tail _ h => exact henv u h
  have hsh : HoldsAt V E hNE hM P (v :: env) (shift (.ex α)) (w :: ks) :=
    holds_zf1 V E hNE hM P henv' hα
      (bound_rename (.ex α) env.length (env.length + 1) Nat.succ hα (fun _ hi => Nat.succ_lt_succ hi))
      (fun _ E' _ _ s ha => by
        rw [eval_rename]; refine ⟨s 0, ?_⟩
        have hs : pushValue (fun i => s (i + 1)) (s 0) = s := by funext i; cases i <;> rfl
        rw [hs]; exact ha) h
  exact holds_elim_head V E hNE hM P hv hvnot henv hα hsh

private theorem holds_eq_at_distinct (P : IsNumPkg V E hNE hM) {env : List Nat} (henv : ∀ u, u ∈ env → 14 ≤ u)
    {ks : List (NatV V E)} (hlen : env.length = ks.length) {i j : Nat}
    (hi : i < env.length) (hj : j < env.length) (hne : env[i] ≠ env[j])
    (hk : ks[i]'(hlen ▸ hi) = ks[j]'(hlen ▸ hj)) :
    HoldsAt V E hNE hM P env (.eq i j) ks := by
  let u := env[i]; let w := env[j]; let k := ks[i]'(hlen ▸ hi)
  have hu : 14 ≤ u := henv u (List.getElem_mem hi)
  have hw : 14 ≤ w := henv w (List.getElem_mem hj)
  have h1 : HoldsAt V E hNE hM P [u, w] (.eq 0 1) [k, k] := P.isNumV_uniq u w hu hw hne k
  have hren : rename (fun t => if t = 0 then i else j) (.eq 0 1) = .eq i j := rfl
  rw [← hren]
  refine holds_rename V E hNE hM P (env1 := [u, w]) (fun t => if t = 0 then i else j) (by simp [Bound])
    (fun t ht => by match t with | 0 => exact hi | 1 => exact hj | _ + 2 => simp at ht; omega)
    (fun t ht => by
      match t with
      | 0 => simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, u]
      | 1 => simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, w]
      | _ + 2 => simp at ht; omega)
    (fun g hg => by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hg
      rw [mem_zipWith_iff]
      rcases hg with rfl | rfl
      · exact ⟨i, hi, hlen ▸ hi, rfl⟩
      · exact ⟨j, hj, hlen ▸ hj, by simp [w, k, hk]⟩)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact List.getElem_mem hi
      · exact List.getElem_mem hj) h1

private theorem holds_relabel_1 (P : IsNumPkg V E hNE hM) {v : Nat} (hv : 14 ≤ v)
    {env : List Nat} (hvnot : v ∉ env) (henv : ∀ u, u ∈ env → 14 ≤ u)
    {ks : List (NatV V E)} (hlen : env.length = ks.length) {idx : Nat} (hidx : idx < env.length)
    {φ : Formula} (hφ : Bound φ (env.length + 1))
    (h : HoldsAt V E hNE hM P (v :: env) φ (ks[idx]'(hlen ▸ hidx) :: ks)) :
    HoldsAt V E hNE hM P env (rename (fun i => if i = 0 then idx else i - 1) φ) ks := by
  let r : Nat → Nat := fun i => if i = 0 then idx else i - 1
  have henv' : ∀ u, u ∈ v :: env → 14 ≤ u := fun u hu => by cases hu with | head => exact hv | tail _ h => exact henv u h
  have hne : (v :: env)[0]'(Nat.zero_lt_succ _) ≠ (v :: env)[idx + 1]'(Nat.succ_lt_succ hidx) := fun heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact hvnot (heq ▸ List.getElem_mem hidx)
  have heq0 : HoldsAt V E hNE hM P (v :: env) (.eq 0 (idx + 1)) (ks[idx]'(hlen ▸ hidx) :: ks) :=
    holds_eq_at_distinct V E hNE hM P henv' (by simp [hlen]) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) hne rfl
  have hrφ_b : Bound (rename r φ) env.length :=
    bound_rename φ (env.length + 1) env.length r hφ (fun i hi => by cases i with | zero => exact hidx | succ k => simp [r]; omega)
  have hsh : HoldsAt V E hNE hM P (v :: env) (shift (rename r φ)) (ks[idx]'(hlen ▸ hidx) :: ks) :=
    holds_zf2 V E hNE hM P henv' (φ1 := .eq 0 (idx + 1)) ⟨Nat.zero_lt_succ _, Nat.succ_lt_succ hidx⟩ hφ
      (bound_rename _ env.length (env.length + 1) Nat.succ hrφ_b (fun _ hi => Nat.succ_lt_succ hi))
      (fun _ E' _ _ s heq hφs => by
        have hs0 : s 0 = s (idx + 1) := heq
        rw [eval_rename, eval_rename]
        exact (eval_congr_bound E' φ (env.length + 1) s _ hφ (fun i _ => by
          cases i with | zero => exact hs0 | succ k => rfl)).mp hφs)
      heq0 h
  exact holds_elim_head V E hNE hM P hv hvnot henv hrφ_b hsh

private theorem holds_transfer_1 (P : IsNumPkg V E hNE hM) {φ : Formula} (hφ : Bound φ 1)
    {env : List Nat} (henv : ∀ u, u ∈ env → 14 ≤ u) {ks : List (NatV V E)} (hlen : env.length = ks.length)
    (i : Nat) (hi : i < env.length)
    (h14 : HoldsAt V E hNE hM P [14] φ [ks[i]'(hlen ▸ hi)]) :
    HoldsAt V E hNE hM P env (rename (fun _ => i) φ) ks := by
  let k := ks[i]'(hlen ▸ hi)
  let w := freshLabel (14 :: env)
  have hw14 : 14 ≤ w := freshLabel_ge14 _
  have hw_not_env : w ∉ env := fun hm => freshLabel_not_mem (14 :: env) (List.mem_cons_of_mem _ hm)
  have h14_ne_w : 14 ≠ w := fun heq => by
    have hm : w ∈ (14 :: env) := by rw [← heq]; exact List.mem_cons_self
    exact freshLabel_not_mem (14 :: env) hm
  have h14w : HoldsAt V E hNE hM P [14, w] (rename id φ) [k, k] :=
    holds_rename V E hNE hM P (env1 := [14]) id hφ (fun t ht => by simp at ht ⊢; omega) (fun t ht => by simp at ht; have ht0 : t = 0 := (by omega); subst ht0; rfl)
      (fun _ hg => by simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢; exact Or.inl hg)
      (fun _ hu => by simp at hu ⊢; exact Or.inl hu) h14
  rw [rename_id] at h14w
  have hw_only : HoldsAt V E hNE hM P [w] (rename (fun t => if t = 0 then 0 else t - 1) φ) [k] :=
    holds_relabel_1 V E hNE hM P (by omega) (by simp [h14_ne_w]) (fun u hu => by simp at hu; subst hu; exact hw14) rfl (by simp)
      (bound_mono φ hφ (by omega)) h14w
  have hren0 : rename (fun t => if t = 0 then 0 else t - 1) φ = φ := by
    rw [rename_congr φ 1 _ id hφ (fun t ht => by have ht0 : t = 0 := (by omega); subst ht0; rfl), rename_id]
  rw [hren0] at hw_only
  have hw_env : HoldsAt V E hNE hM P (w :: env) (rename id φ) (k :: ks) :=
    holds_rename V E hNE hM P (env1 := [w]) id hφ (fun t ht => by simp at ht ⊢; omega) (fun t ht => by simp at ht; have ht0 : t = 0 := (by omega); subst ht0; rfl)
      (fun _ hg => by simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢; exact Or.inl hg)
      (fun _ hu => by simp at hu ⊢; exact Or.inl hu) hw_only
  rw [rename_id] at hw_env
  have hfin := holds_relabel_1 V E hNE hM P hw14 hw_not_env henv hlen hi (bound_mono φ hφ (by omega)) hw_env
  have hren_fin : rename (fun t => if t = 0 then i else t - 1) φ = rename (fun _ => i) φ :=
    rename_congr φ 1 _ _ hφ (fun t ht => by have ht0 : t = 0 := (by omega); subst ht0; rfl)
  rw [hren_fin] at hfin; exact hfin

private theorem holds_transfer_2 (P : IsNumPkg V E hNE hM) {φ : Formula} (hφ : Bound φ 2)
    {env : List Nat} (henv : ∀ u, u ∈ env → 14 ≤ u) {ks : List (NatV V E)} (hlen : env.length = ks.length)
    (i j : Nat) (hi : i < env.length) (hj : j < env.length)
    (h14 : HoldsAt V E hNE hM P [14, 15] φ [ks[i]'(hlen ▸ hi), ks[j]'(hlen ▸ hj)]) :
    HoldsAt V E hNE hM P env (rename (fun t => if t = 0 then i else j) φ) ks := by
  have hcomp : ∀ (g : Formula) (σ τ : Nat → Nat), rename σ (rename τ g) = rename (fun t => σ (τ t)) g := by
    intro g; induction g with
    | bot => intro _ _; rfl | mem _ _ => intro _ _; rfl | eq _ _ => intro _ _; rfl
    | and a b iha ihb => intro σ τ; simp [rename, iha, ihb]
    | or a b iha ihb => intro σ τ; simp [rename, iha, ihb]
    | imp a b iha ihb => intro σ τ; simp [rename, iha, ihb]
    | all a iha => intro σ τ; simp only [rename]; congr 1; rw [iha]; congr 1; funext t; cases t <;> rfl
    | ex a iha => intro σ τ; simp only [rename]; congr 1; rw [iha]; congr 1; funext t; cases t <;> rfl
  let ki := ks[i]'(hlen ▸ hi); let kj := ks[j]'(hlen ▸ hj)
  let w1 := freshLabel (14 :: 15 :: env); let w2 := w1 + 1
  have hw1 : 14 ≤ w1 := freshLabel_ge14 _
  have hw1_gt : ∀ u ∈ (14 :: 15 :: env), u < w1 := freshLabel_gt _
  have hw1_not : w1 ∉ env := fun hm => Nat.lt_irrefl _ (hw1_gt w1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
  have hw2_not : w2 ∉ env := fun hm => by have := hw1_gt w2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)); omega
  have h14_lt : 14 < w1 := hw1_gt 14 List.mem_cons_self
  have h15_lt : 15 < w1 := hw1_gt 15 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hstep0 : HoldsAt V E hNE hM P [14, 15, w1, w2] (rename id φ) [ki, kj, ki, kj] :=
    holds_rename V E hNE hM P (env1 := [14, 15]) id hφ (fun t ht => by simp at ht ⊢; omega)
      (fun t ht => by match t with | 0 => rfl | 1 => rfl | _ + 2 => simp at ht; omega)
      (fun _ hg => by simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢; rcases hg with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (fun _ hu => by simp at hu ⊢; rcases hu with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) h14
  rw [rename_id] at hstep0
  have hstep1 := holds_relabel_1 V E hNE hM P (v := 14) (env := [15, w1, w2]) (ks := [kj, ki, kj]) (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, w2]; rintro (h | h | h) <;> omega)
    (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl <;> omega) rfl (idx := 1) (by simp)
    (bound_mono φ hφ (by simp)) hstep0
  have hstep2 := holds_relabel_1 V E hNE hM P (v := 15) (env := [w1, w2]) (ks := [ki, kj]) (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, w2]; rintro (h | h) <;> omega)
    (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> omega) rfl (idx := 1) (by simp)
    (bound_rename _ 4 3 _ (bound_mono φ hφ (by simp)) (fun t ht => by match t with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | _ + 4 => omega)) hstep1
  rw [hcomp, rename_congr φ 2 _ id hφ (fun t ht => by match t with | 0 => rfl | 1 => rfl | _ + 2 => omega), rename_id] at hstep2
  have hstep3 : HoldsAt V E hNE hM P (w1 :: w2 :: env) (rename id φ) (ki :: kj :: ks) :=
    holds_rename V E hNE hM P (env1 := [w1, w2]) id hφ (fun t ht => by simp at ht ⊢; omega)
      (fun t ht => by match t with | 0 => rfl | 1 => rfl | _ + 2 => simp at ht; omega)
      (fun _ hg => by simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢; rcases hg with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (fun _ hu => by simp at hu ⊢; rcases hu with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) hstep2
  rw [rename_id] at hstep3
  have hstep4 := holds_relabel_1 V E hNE hM P (v := w1) (env := w2 :: env) (ks := kj :: ks) hw1 (by simp [hw1_not]; omega)
    (fun u hu => by cases hu with | head => omega | tail _ h => exact henv u h) (by simp [hlen]) (idx := i + 1) (Nat.succ_lt_succ hi)
    (bound_mono φ hφ (by simp)) hstep3
  have hstep5 := holds_relabel_1 V E hNE hM P (v := w2) (env := env) (ks := ks) (by omega) hw2_not henv hlen (idx := j) hj
    (bound_rename _ (env.length + 2) (env.length + 1) _ (bound_mono φ hφ (by simp))
      (fun t ht => by cases t with | zero => exact Nat.succ_lt_succ hi | succ m => simp; omega)) hstep4
  rw [hcomp, rename_congr φ 2 _ (fun t => if t = 0 then i else j) hφ (fun t ht => by
    match t with | 0 => simp | 1 => simp | _ + 2 => omega)] at hstep5
  exact hstep5

private theorem holds_transfer_3 (P : IsNumPkg V E hNE hM) {φ : Formula} (hφ : Bound φ 3)
    {env : List Nat} (henv : ∀ u, u ∈ env → 14 ≤ u) {ks : List (NatV V E)} (hlen : env.length = ks.length)
    (i j l : Nat) (hi : i < env.length) (hj : j < env.length) (hl : l < env.length)
    (h14 : HoldsAt V E hNE hM P [14, 15, 16] φ [ks[i]'(hlen ▸ hi), ks[j]'(hlen ▸ hj), ks[l]'(hlen ▸ hl)]) :
    HoldsAt V E hNE hM P env (rename (fun t => if t = 0 then i else if t = 1 then j else l) φ) ks := by
  have hcomp : ∀ (g : Formula) (σ τ : Nat → Nat), rename σ (rename τ g) = rename (fun t => σ (τ t)) g := by
    intro g; induction g with
    | bot => intro _ _; rfl | mem _ _ => intro _ _; rfl | eq _ _ => intro _ _; rfl
    | and a b iha ihb => intro σ τ; simp [rename, iha, ihb]
    | or a b iha ihb => intro σ τ; simp [rename, iha, ihb]
    | imp a b iha ihb => intro σ τ; simp [rename, iha, ihb]
    | all a iha => intro σ τ; simp only [rename]; congr 1; rw [iha]; congr 1; funext t; cases t <;> rfl
    | ex a iha => intro σ τ; simp only [rename]; congr 1; rw [iha]; congr 1; funext t; cases t <;> rfl
  let ki := ks[i]'(hlen ▸ hi); let kj := ks[j]'(hlen ▸ hj); let kl := ks[l]'(hlen ▸ hl)
  let w1 := freshLabel (14 :: 15 :: 16 :: env); let w2 := w1 + 1; let w3 := w1 + 2
  have hw1 : 14 ≤ w1 := freshLabel_ge14 _
  have hw1_gt : ∀ u ∈ (14 :: 15 :: 16 :: env), u < w1 := freshLabel_gt _
  have hw1_not : w1 ∉ env := fun hm => Nat.lt_irrefl _ (hw1_gt w1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))
  have hw2_not : w2 ∉ env := fun hm => by have := hw1_gt w2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))); omega
  have hw3_not : w3 ∉ env := fun hm => by have := hw1_gt w3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))); omega
  have h14_lt : 14 < w1 := hw1_gt 14 List.mem_cons_self
  have h15_lt : 15 < w1 := hw1_gt 15 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h16_lt : 16 < w1 := hw1_gt 16 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h0 : HoldsAt V E hNE hM P [14, 15, 16, w1, w2, w3] (rename id φ) [ki, kj, kl, ki, kj, kl] :=
    holds_rename V E hNE hM P (env1 := [14, 15, 16]) id hφ (fun t ht => by simp at ht ⊢; omega)
      (fun t ht => by match t with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => simp at ht; omega)
      (fun _ hg => by simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢; rcases hg with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)))
      (fun _ hu => by simp at hu ⊢; rcases hu with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))) h14
  rw [rename_id] at h0
  have h1 := holds_relabel_1 V E hNE hM P (v := 14) (env := [15, 16, w1, w2, w3]) (ks := [kj, kl, ki, kj, kl]) (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, w2, w3]; rintro (h | h | h | h | h) <;> omega)
    (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega) rfl (idx := 2) (by simp) (bound_mono φ hφ (by simp)) h0
  have h2 := holds_relabel_1 V E hNE hM P (v := 15) (env := [16, w1, w2, w3]) (ks := [kl, ki, kj, kl]) (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, w2, w3]; rintro (h | h | h | h) <;> omega)
    (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl <;> omega) rfl (idx := 2) (by simp)
    (bound_rename _ 6 5 _ (bound_mono φ hφ (by simp)) (fun t ht => by cases t <;> simp <;> omega)) h1
  have h3 := holds_relabel_1 V E hNE hM P (v := 16) (env := [w1, w2, w3]) (ks := [ki, kj, kl]) (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, w2, w3]; rintro (h | h | h) <;> omega)
    (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl <;> omega) rfl (idx := 2) (by simp)
    (bound_rename _ 5 4 _ (bound_rename _ 6 5 _ (bound_mono φ hφ (by simp)) (fun t ht => by cases t <;> simp <;> omega)) (fun t ht => by cases t <;> simp <;> omega)) h2
  rw [hcomp, hcomp, rename_congr φ 3 _ id hφ (fun t ht => by match t with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega), rename_id] at h3
  have h4 : HoldsAt V E hNE hM P (w1 :: w2 :: w3 :: env) (rename id φ) (ki :: kj :: kl :: ks) :=
    holds_rename V E hNE hM P (env1 := [w1, w2, w3]) id hφ (fun t ht => by simp at ht ⊢; omega)
      (fun t ht => by match t with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => simp at ht; omega)
      (fun _ hg => by simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢; rcases hg with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)))
      (fun _ hu => by simp at hu ⊢; rcases hu with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))) h3
  rw [rename_id] at h4
  have h5 := holds_relabel_1 V E hNE hM P (v := w1) (env := w2 :: w3 :: env) (ks := kj :: kl :: ks) hw1 (by simp [hw1_not]; omega)
    (fun u hu => by simp at hu; rcases hu with rfl | rfl | h; omega; omega; exact henv u h) (by simp [hlen]) (idx := i + 2) (by simp; omega)
    (bound_mono φ hφ (by simp)) h4
  have h6 := holds_relabel_1 V E hNE hM P (v := w2) (env := w3 :: env) (ks := kl :: ks) (by omega) (by simp [hw2_not]; omega)
    (fun u hu => by cases hu with | head => omega | tail _ h => exact henv u h) (by simp [hlen]) (idx := j + 1) (Nat.succ_lt_succ hj)
    (bound_rename _ (env.length + 3) (env.length + 2) _ (bound_mono φ hφ (by simp)) (fun t ht => by cases t with | zero => simp; omega | succ m => simp; omega)) h5
  have h7 := holds_relabel_1 V E hNE hM P (v := w3) (env := env) (ks := ks) (by omega) hw3_not henv hlen (idx := l) hl
    (bound_rename _ (env.length + 2) (env.length + 1) _
      (bound_rename _ (env.length + 3) (env.length + 2) _ (bound_mono φ hφ (by simp)) (fun t ht => by cases t with | zero => simp; omega | succ m => simp; omega))
      (fun t ht => by cases t with | zero => exact Nat.succ_lt_succ hj | succ m => simp; omega)) h6
  rw [hcomp, hcomp, rename_congr φ 3 _ (fun t => if t = 0 then i else if t = 1 then j else l) hφ (fun t ht => by
    match t with | 0 => simp | 1 => simp | 2 => simp | _ + 3 => omega)] at h7
  exact h7

/-! #### Lifting the 9 Base Arithmetic Predicates -/

private theorem holds_empty_std (P : IsNumPkg V E hNE hM) (z : NatV V E) (hz : Empty E z.val) :
    HoldsAt V E hNE hM P [14] (fEmpty 0) [z] :=
  P.isNumV_zero 14 (by omega) z hz

private theorem holds_eq_std (P : IsNumPkg V E hNE hM) (a b : NatV V E) (heq : a = b) :
    HoldsAt V E hNE hM P [14, 15] (.eq 0 1) [a, b] := by
  subst heq; exact P.isNumV_uniq 14 15 (by omega) (by omega) (by omega) a

private theorem holds_succ_std (P : IsNumPkg V E hNE hM) (a b : NatV V E) (h : Succ E a.val b.val) :
    HoldsAt V E hNE hM P [14, 15] (fSucc 0 1) [a, b] :=
  P.isNumV_succ 14 15 (by omega) (by omega) (by omega) a b h

private theorem holds_natObject_std (P : IsNumPkg V E hNE hM) (k : NatV V E) :
    HoldsAt V E hNE hM P [14] (fNatObject 0) [k] := by
  let cTarget := numV V E hNE hM (chi [14, 10] (J_trans 1 (fNatObject 0)))
  let params : Nat → V := fun i =>
    if i < 8 then P.ps i
    else if i = 8 then (numV V E hNE hM 11).val
    else if i = 9 then (D_lblV V E hNE hM 11).val
    else if i = 10 then (Eq_lblV V E hNE hM 11 14).val
    else if i = 11 then (D_lblV V E hNE hM 14).val
    else if i = 12 then (C_emptyV V E hNE hM).val
    else cTarget.val
  -- Under pushValue params x: 0=x, 1..8=P.ps, 9=v11, 10=D11, 11=Eq11_14, 12=D14, 13=E0, 14=cTarget
  -- Under ∃ w: 0=w, 1=x, 2..9=P.ps, 10=v11, 11=D11, 12=Eq11_14, 13=D14, 14=E0, 15=cTarget
  let body : Formula := .ex (.and (fIsNumRel P.fP 2 1 10 11 12 0) (fProvCtx [0, 13, 14] 15))
  have hb : Bound body 15 :=
    ⟨bound_fIsNumRel P.fP P.hfPb 2 1 10 11 12 0 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
     bound_fProvCtx [0, 13, 14] 15 16 (by simp) (by omega)⟩
  have hspec : ∀ x : NatV V E, eval E body (pushValue params x.val) ↔ HoldsAt V E hNE hM P [14] (fNatObject 0) [x] := by
    intro x; simp only [body, eval]; rw [holdsAt_1_iff]
    constructor
    · rintro ⟨w, hw, hp⟩
      have hw' := (eval_fIsNumRel V E hNE hM P 14 (by omega) 2 1 10 11 12 0 (pushValue (pushValue params x.val) w) x
        (fun i hi => by rw [pushValue_2]; simp [params, hi]) rfl rfl rfl rfl).mp hw
      simp only [pushValue] at hw'
      exact (eval_fProvCtx V E hNE hM [0, 13, 14] [P.isNumV 14 x, D_lblV V E hNE hM 14, C_emptyV V E hNE hM] 15 _ cTarget
        (by simp [pushValue, params, hw']) rfl).mp hp
    · intro hp
      exact ⟨(P.isNumV 14 x).val,
        (eval_fIsNumRel V E hNE hM P 14 (by omega) 2 1 10 11 12 0 _ x (fun i hi => by rw [pushValue_2]; simp [params, hi]) rfl rfl rfl rfl).mpr rfl,
        (eval_fProvCtx V E hNE hM [0, 13, 14] [P.isNumV 14 x, D_lblV V E hNE hM 14, C_emptyV V E hNE hM] 15 _ cTarget (by simp [pushValue, params]) rfl).mpr hp⟩
  refine (hspec k).mp (omega_ind V E hNE hM 14 body hb params ?_ ?_ k.val k.2)
  · intro z hz
    have hzn : NatObject E z := (empty_uniq V E hNE hM hz (numV_spec V E hNE hM 0)).symm ▸ (numV V E hNE hM 0).2
    rw [hspec ⟨z, hzn⟩]
    exact holds_zf1 V E hNE hM P (by simp) (bound_fEmpty 0 1 (by omega)) (bound_fNatObject 0 1 (by omega))
      (fun V' E' hNE' hM' s h0 => by
        rw [eval_fEmpty] at h0; rw [eval_fNatObject]
        obtain ⟨z', hz', hzn'⟩ := (internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.1
        have heq := (internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.2.1 (s 0) z' h0 hz'
        exact heq ▸ hzn')
      (holds_empty_std V E hNE hM P ⟨z, hzn⟩ hz)
  · intro x x' hx hsx hih
    have hx' : NatObject E x' := succ_nat V E hNE hM hx hsx
    have hih' := (hspec ⟨x, hx⟩).mp hih
    rw [hspec ⟨x', hx'⟩]
    have h1 : HoldsAt V E hNE hM P [15, 14] (fNatObject 0) [⟨x, hx⟩, ⟨x', hx'⟩] := by
      have hren : rename (fun _ => 0) (fNatObject 0) = fNatObject 0 := by
        simp [fNatObject, fOmega, fInductive, fEmpty, fSucc, fIff, fNot, rename, lift]
      rw [← hren]
      exact holds_transfer_1 V E hNE hM P (bound_fNatObject 0 1 (by omega)) (by simp) rfl 0 (by simp) hih'
    have h2 : HoldsAt V E hNE hM P [15, 14] (fSucc 0 1) [⟨x, hx⟩, ⟨x', hx'⟩] :=
      P.isNumV_succ 15 14 (by omega) (by omega) (by omega) ⟨x, hx⟩ ⟨x', hx'⟩ hsx
    have hsh : shift (fNatObject 0) = fNatObject 1 := by
      simp [shift, fNatObject, fOmega, fInductive, fEmpty, fSucc, fIff, fNot, rename, lift]
    have h3 : HoldsAt V E hNE hM P [15, 14] (shift (fNatObject 0)) [⟨x, hx⟩, ⟨x', hx'⟩] := by
      rw [hsh]
      exact holds_zf2 V E hNE hM P (by simp) (bound_fNatObject 0 2 (by omega)) (bound_fSucc 0 1 2 (by omega) (by omega))
        (bound_fNatObject 1 2 (by omega))
        (fun V' E' hNE' hM' s hnx hs => by
          rw [eval_fNatObject] at hnx ⊢; rw [eval_fSucc] at hs
          obtain ⟨b, hb, hbn⟩ := (internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.2.2.1 (s 0) hnx
          exact ((internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.2.2.2.1 (s 0) (s 1) b hs hb).symm ▸ hbn) h1 h2
    exact holds_elim_head V E hNE hM P (by omega) (by simp) (by simp) (bound_fNatObject 0 1 (by omega)) h3

private theorem holds_mem_std (P : IsNumPkg V E hNE hM) (a b : NatV V E) (hab : E a.val b.val) :
    HoldsAt V E hNE hM P [14, 15] (.mem 0 1) [a, b] := by
  let cTarget := numV V E hNE hM (chi [14, 15, 10] (J_trans 2 (.mem 0 1)))
  let params : Nat → V := fun i =>
    if i < 8 then P.ps i
    else if i = 8 then (numV V E hNE hM 11).val
    else if i = 9 then (D_lblV V E hNE hM 11).val
    else if i = 10 then (Eq_lblV V E hNE hM 11 15).val
    else if i = 11 then (P.isNumV 14 a).val
    else if i = 12 then (D_lblV V E hNE hM 14).val
    else if i = 13 then (D_lblV V E hNE hM 15).val
    else if i = 14 then (C_emptyV V E hNE hM).val
    else if i = 15 then cTarget.val
    else a.val
  -- Under pushValue params x: 0=x, 1..8=P.ps, 9=v11, 10=D11, 11=Eq11_15, 12=isNum14 a, 13=D14, 14=D15, 15=E0, 16=cTarget, 17=a
  let body : Formula := .imp (.mem 17 0) (.ex (.and (fIsNumRel P.fP 2 1 10 11 12 0) (fProvCtx [13, 0, 14, 15, 16] 17)))
  have hb : Bound body 18 :=
    ⟨⟨by omega, by omega⟩,
     bound_fIsNumRel P.fP P.hfPb 2 1 10 11 12 0 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
     bound_fProvCtx [13, 0, 14, 15, 16] 17 19 (by simp) (by omega)⟩
  have hspec : ∀ x : NatV V E, eval E body (pushValue params x.val) ↔ (E a.val x.val → HoldsAt V E hNE hM P [14, 15] (.mem 0 1) [a, x]) := by
    intro x; simp only [body, eval, pushValue, params]; rw [holdsAt_2_iff]
    refine imp_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨w, hw, hp⟩
      have hw' := (eval_fIsNumRel V E hNE hM P 15 (by omega) 2 1 10 11 12 0 (pushValue (pushValue params x.val) w) x
        (fun i hi => by rw [pushValue_2]; simp [params, hi]) rfl rfl rfl rfl).mp hw
      simp only [pushValue] at hw'
      exact (eval_fProvCtx V E hNE hM [13, 0, 14, 15, 16]
        [P.isNumV 14 a, P.isNumV 15 x, D_lblV V E hNE hM 14, D_lblV V E hNE hM 15, C_emptyV V E hNE hM] 17 _ cTarget
        (by simp [pushValue, hw']) rfl).mp hp
    · intro hp
      exact ⟨(P.isNumV 15 x).val,
        (eval_fIsNumRel V E hNE hM P 15 (by omega) 2 1 10 11 12 0 _ x (fun i hi => by rw [pushValue_2]; simp [hi]) rfl rfl rfl rfl).mpr rfl,
        (eval_fProvCtx V E hNE hM [13, 0, 14, 15, 16]
          [P.isNumV 14 a, P.isNumV 15 x, D_lblV V E hNE hM 14, D_lblV V E hNE hM 15, C_emptyV V E hNE hM] 17 _ cTarget
          (by simp [pushValue]) rfl).mpr hp⟩
  refine ((hspec b).mp (omega_ind V E hNE hM 17 body hb params ?_ ?_ b.val b.2)) hab
  · intro z hz
    have hzn : NatObject E z := (empty_uniq V E hNE hM hz (numV_spec V E hNE hM 0)).symm ▸ (numV V E hNE hM 0).2
    rw [hspec ⟨z, hzn⟩]; intro hmem; exact False.elim (hz a.val hmem)
  · intro x x' hx hsx hih
    have hx' : NatObject E x' := succ_nat V E hNE hM hx hsx
    have hih' := (hspec ⟨x, hx⟩).mp hih
    rw [hspec ⟨x', hx'⟩]; intro hmem'
    have hsucc_v : HoldsAt V E hNE hM P [16, 14, 15] (fSucc 0 2) [⟨x, hx⟩, a, ⟨x', hx'⟩] := by
      have hren : rename (fun t => if t = 0 then 0 else 2) (fSucc 0 1) = fSucc 0 2 := by simp [fSucc, fIff, rename, lift]
      rw [← hren]
      exact holds_transfer_2 V E hNE hM P (bound_fSucc 0 1 2 (by omega) (by omega)) (by simp) rfl 0 2 (by simp) (by simp)
        (holds_succ_std V E hNE hM P ⟨x, hx⟩ ⟨x', hx'⟩ hsx)
    rcases (hsx a.val).1 hmem' with hmem | heq
    · have h1 : HoldsAt V E hNE hM P [16, 14, 15] (.mem 1 0) [⟨x, hx⟩, a, ⟨x', hx'⟩] :=
        holds_transfer_2 V E hNE hM P (φ := .mem 0 1) ⟨by omega, by omega⟩ (by simp) rfl 1 0 (by simp) (by simp) (hih' hmem)
      have h2 : HoldsAt V E hNE hM P [16, 14, 15] (shift (.mem 0 1)) [⟨x, hx⟩, a, ⟨x', hx'⟩] :=
        holds_zf2 V E hNE hM P (by simp) (φ1 := .mem 1 0) (ψ := shift (.mem 0 1)) ⟨by simp, by simp⟩ (bound_fSucc 0 2 3 (by omega) (by omega)) ⟨by simp, by simp⟩
          (fun _ _ _ _ s hm hs => by rw [eval_fSucc] at hs; exact (hs (s 1)).2 (Or.inl hm)) h1 hsucc_v
      exact holds_elim_head V E hNE hM P (by omega) (by simp) (by simp) ⟨by simp, by simp⟩ h2
    · have h1 : HoldsAt V E hNE hM P [16, 14, 15] (.eq 1 0) [⟨x, hx⟩, a, ⟨x', hx'⟩] :=
        holds_transfer_2 V E hNE hM P (φ := .eq 0 1) ⟨by omega, by omega⟩ (by simp) rfl 1 0 (by simp) (by simp)
          (holds_eq_std V E hNE hM P a ⟨x, hx⟩ (Subtype.ext heq))
      have h2 : HoldsAt V E hNE hM P [16, 14, 15] (shift (.mem 0 1)) [⟨x, hx⟩, a, ⟨x', hx'⟩] :=
        holds_zf2 V E hNE hM P (by simp) (φ1 := .eq 1 0) (ψ := shift (.mem 0 1)) ⟨by simp, by simp⟩ (bound_fSucc 0 2 3 (by omega) (by omega)) ⟨by simp, by simp⟩
          (fun _ _ _ _ s he hs => by rw [eval_fSucc] at hs; exact (hs (s 1)).2 (Or.inr he)) h1 hsucc_v
      exact holds_elim_head V E hNE hM P (by omega) (by simp) (by simp) ⟨by simp, by simp⟩ h2

private theorem holds_ne_std (P : IsNumPkg V E hNE hM) (a b : NatV V E) (hne : a.val ≠ b.val) :
    HoldsAt V E hNE hM P [14, 15] (fNot (.eq 0 1)) [a, b] := by
  rcases nat_trich V E hNE hM a.2 b.2 with h1 | h2 | h3
  · exact holds_zf1 V E hNE hM P (by simp) (φ := .mem 0 1) (ψ := fNot (.eq 0 1)) ⟨by simp, by simp⟩ ⟨⟨by simp, by simp⟩, trivial⟩
      (fun _ E' _ hM' s hm heq => by have h01 : s 0 = s 1 := heq; have hm' : E' (s 0) (s 1) := hm; rw [h01] at hm'; exact zf_irrefl E' hM' (s 1) hm')
      (holds_mem_std V E hNE hM P a b h1)
  · exact False.elim (hne h2)
  · have hmem : HoldsAt V E hNE hM P [14, 15] (.mem 1 0) [a, b] :=
      holds_transfer_2 V E hNE hM P (φ := .mem 0 1) ⟨by omega, by omega⟩ (by simp) rfl 1 0 (by simp) (by simp)
        (holds_mem_std V E hNE hM P b a h3)
    exact holds_zf1 V E hNE hM P (by simp) (φ := .mem 1 0) (ψ := fNot (.eq 0 1)) ⟨by simp, by simp⟩ ⟨⟨by simp, by simp⟩, trivial⟩
      (fun _ E' _ hM' s hm heq => by have h01 : s 0 = s 1 := heq; have hm' : E' (s 1) (s 0) := hm; rw [h01] at hm'; exact zf_irrefl E' hM' (s 1) hm') hmem

private theorem holds_num_std (P : IsNumPkg V E hNE hM) : ∀ (m : Nat) (k : NatV V E),
    Numeral E m k.val → HoldsAt V E hNE hM P [14] (fNum m 0) [k]
  | 0, k, hk => holds_empty_std V E hNE hM P k hk
  | m + 1, k, ⟨k0, hm0, hsk⟩ => by
    have hk0n : NatObject E k0 := (numeral_eq_numV V E hNE hM hm0).symm ▸ (numV V E hNE hM m).2
    have h1 : HoldsAt V E hNE hM P [15, 14] (fNum m 0) [⟨k0, hk0n⟩, k] := by
      have hren : rename (fun _ => 0) (fNum m 0) = fNum m 0 := by
        have aux : ∀ r a, rename (fun _ => 0) (fNum r a) = fNum r 0 := by
          intro r; induction r with
          | zero => intro a; simp [fNum, fEmpty, fNot, rename, lift]
          | succ r' ih =>
            intro a; simp only [fNum, rename]
            congr 1; congr 1
            rw [rename_congr (fNum r' 0) 1 _ id (bound_fNum_local r' 0 1 (by omega)) (fun i hi => by have hi0 : i = 0 := (by omega); subst hi0; rfl), rename_id]
        exact aux m 0
      rw [← hren]
      exact holds_transfer_1 V E hNE hM P (bound_fNum_local m 0 1 (by omega)) (by simp) rfl 0 (by simp)
        (holds_num_std P m ⟨k0, hk0n⟩ hm0)
    have h2 : HoldsAt V E hNE hM P [15, 14] (fSucc 0 1) [⟨k0, hk0n⟩, k] :=
      P.isNumV_succ 15 14 (by omega) (by omega) (by omega) ⟨k0, hk0n⟩ k hsk
    exact holds_exI V E hNE hM P (by omega) (by simp) (by simp)
      ⟨bound_fNum_local m 0 2 (by omega), bound_fSucc 0 1 2 (by omega) (by omega)⟩
      (holds_and V E hNE hM P h1 h2)

private theorem holds_add_std (P : IsNumPkg V E hNE hM) (a b c : NatV V E) (hadd : PalomarZF207History.Add E a.val b.val c.val) :
    HoldsAt V E hNE hM P [14, 15, 16] (fAdd 0 1 2) [a, b, c] := by
  let cTarget := numV V E hNE hM (chi [14, 15, 16, 10] (J_trans 3 (fAdd 0 1 2)))
  let params : Nat → V := fun i =>
    if i < 8 then P.ps i
    else if i = 8 then (numV V E hNE hM 11).val
    else if i = 9 then (D_lblV V E hNE hM 11).val
    else if i = 10 then (Eq_lblV V E hNE hM 11 15).val
    else if i = 11 then (Eq_lblV V E hNE hM 11 16).val
    else if i = 12 then (P.isNumV 14 a).val
    else if i = 13 then (D_lblV V E hNE hM 14).val
    else if i = 14 then (D_lblV V E hNE hM 15).val
    else if i = 15 then (D_lblV V E hNE hM 16).val
    else if i = 16 then (C_emptyV V E hNE hM).val
    else if i = 17 then cTarget.val
    else a.val
  -- Under pushValue params x: 0=x, 1..8=P.ps, 9=v11, 10=D11, 11=Eq11_15, 12=Eq11_16, 13=isNum14 a, 14=D14, 15=D15, 16=D16, 17=E0, 18=cTarget, 19=a
  -- Under ∃ c w1 w2 (c=2, w1=1, w2=0): x=3, P.ps=4..11, v11=12, D11=13, Eq11_15=14, Eq11_16=15, isNum14 a=16, D14=17, D15=18, D16=19, E0=20, cTarget=21, a=22
  let body : Formula := .ex (.ex (.ex
    (.and (fAdd 22 3 2)
    (.and (fIsNumRel P.fP 4 3 12 13 14 1)
    (.and (fIsNumRel P.fP 4 2 12 13 15 0)
          (fProvCtx [16, 1, 0, 17, 18, 19, 20] 21))))))
  have hb : Bound body 20 :=
    ⟨bound_fAdd 22 3 2 23 (by omega) (by omega) (by omega),
     bound_fIsNumRel P.fP P.hfPb 4 3 12 13 14 1 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
     bound_fIsNumRel P.fP P.hfPb 4 2 12 13 15 0 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
     bound_fProvCtx [16, 1, 0, 17, 18, 19, 20] 21 23 (by simp) (by omega)⟩
  have hspec : ∀ x : NatV V E, eval E body (pushValue params x.val) ↔
      ∃ y : NatV V E, PalomarZF207History.Add E a.val x.val y.val ∧ HoldsAt V E hNE hM P [14, 15, 16] (fAdd 0 1 2) [a, x, y] := by
    intro x; simp only [body, eval, holdsAt_3_iff]
    constructor
    · rintro ⟨y, w1, w2, ha, hw1, hw2, hp⟩
      rw [eval_fAdd] at ha; simp only [pushValue, params] at ha
      have hyn : NatObject E y := ha.2.2.1
      let yV : NatV V E := ⟨y, hyn⟩
      have hw1' := (eval_fIsNumRel V E hNE hM P 15 (by omega) 4 3 12 13 14 1 _ x (fun i hi => by rw [pushValue_4]; simp [params, hi]) rfl rfl rfl rfl).mp hw1
      have hw2' := (eval_fIsNumRel V E hNE hM P 16 (by omega) 4 2 12 13 15 0 _ yV (fun i hi => by rw [pushValue_4]; simp [params, hi]) rfl rfl rfl rfl).mp hw2
      simp only [pushValue] at hw1' hw2'
      have hp' := (eval_fProvCtx V E hNE hM [16, 1, 0, 17, 18, 19, 20]
        [P.isNumV 14 a, P.isNumV 15 x, P.isNumV 16 yV, D_lblV V E hNE hM 14, D_lblV V E hNE hM 15, D_lblV V E hNE hM 16, C_emptyV V E hNE hM] 21 _ cTarget
        (by simp [pushValue, params, hw1', hw2']) rfl).mp hp
      exact ⟨yV, ha, hp'⟩
    · rintro ⟨yV, ha, hp⟩
      refine ⟨yV.val, (P.isNumV 15 x).val, (P.isNumV 16 yV).val, ?_, ?_, ?_, ?_⟩
      · rw [eval_fAdd]; simpa [pushValue, params] using ha
      · exact (eval_fIsNumRel V E hNE hM P 15 (by omega) 4 3 12 13 14 1 _ x (fun i hi => by rw [pushValue_4]; simp [params, hi]) rfl rfl rfl rfl).mpr rfl
      · exact (eval_fIsNumRel V E hNE hM P 16 (by omega) 4 2 12 13 15 0 _ yV (fun i hi => by rw [pushValue_4]; simp [params, hi]) rfl rfl rfl rfl).mpr rfl
      · exact (eval_fProvCtx V E hNE hM [16, 1, 0, 17, 18, 19, 20]
          [P.isNumV 14 a, P.isNumV 15 x, P.isNumV 16 yV, D_lblV V E hNE hM 14, D_lblV V E hNE hM 15, D_lblV V E hNE hM 16, C_emptyV V E hNE hM] 21 _ cTarget
          (by simp [pushValue, params]) rfl).mpr hp
  have hind : eval E body (pushValue params b.val) := by
    refine omega_ind V E hNE hM 19 body hb params ?_ ?_ b.val b.2
    · intro z hz
      have hzn : NatObject E z := (empty_uniq V E hNE hM hz (numV_spec V E hNE hM 0)).symm ▸ (numV V E hNE hM 0).2
      rw [hspec ⟨z, hzn⟩]
      refine ⟨a, add_zero V E hNE hM a.2 hz, ?_⟩
      have h1 : HoldsAt V E hNE hM P [14, 15, 16] (fNatObject 0) [a, ⟨z, hzn⟩, a] := by
        have hren : rename (fun _ => 0) (fNatObject 0) = fNatObject 0 := by simp [fNatObject, fOmega, fInductive, fEmpty, fSucc, fIff, fNot, rename, lift]
        rw [← hren]; exact holds_transfer_1 V E hNE hM P (bound_fNatObject 0 1 (by omega)) (by simp) rfl 0 (by simp) (holds_natObject_std V E hNE hM P a)
      have h2 : HoldsAt V E hNE hM P [14, 15, 16] (fEmpty 1) [a, ⟨z, hzn⟩, a] := by
        have hren : rename (fun _ => 1) (fEmpty 0) = fEmpty 1 := by simp [fEmpty, fNot, rename, lift]
        rw [← hren]; exact holds_transfer_1 V E hNE hM P (bound_fEmpty 0 1 (by omega)) (by simp) rfl 1 (by simp) (holds_empty_std V E hNE hM P ⟨z, hzn⟩ hz)
      have h3 : HoldsAt V E hNE hM P [14, 15, 16] (.eq 0 2) [a, ⟨z, hzn⟩, a] :=
        holds_transfer_2 V E hNE hM P (φ := .eq 0 1) ⟨by omega, by omega⟩ (by simp) rfl 0 2 (by simp) (by simp) (holds_eq_std V E hNE hM P a a rfl)
      exact holds_zf3 V E hNE hM P (by simp) (φ3 := .eq 0 2) (bound_fNatObject 0 3 (by omega)) (bound_fEmpty 1 3 (by omega)) ⟨by simp, by simp⟩ (bound_fAdd 0 1 2 3 (by omega) (by omega) (by omega))
        (fun V' E' hNE' hM' s hn0 he1 heq => by
          rw [eval_fNatObject] at hn0; rw [eval_fEmpty] at he1; rw [eval_fAdd]
          have h02 : s 0 = s 2 := heq; rw [← h02]
          exact (internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.2.2.2.2.2.2.1 (s 0) (s 1) hn0 he1) h1 h2 h3
    · intro x x' hx hsx hih
      have hx' : NatObject E x' := succ_nat V E hNE hM hx hsx
      obtain ⟨c0, hc0_add, hc0_holds⟩ := (hspec ⟨x, hx⟩).mp hih
      obtain ⟨c', hc's, hc'n⟩ := succ_exists V E hNE hM c0.2
      rw [hspec ⟨x', hx'⟩]
      refine ⟨⟨c', hc'n⟩, add_succ V E hNE hM hc0_add hsx hc's, ?_⟩
      -- Context [17, 18, 14, 15, 16] with [x, c0, a, x', c']
      have h1 : HoldsAt V E hNE hM P [17, 18, 14, 15, 16] (rename (fun t => if t = 0 then 2 else if t = 1 then 0 else 1) (fAdd 0 1 2)) [⟨x, hx⟩, c0, a, ⟨x', hx'⟩, ⟨c', hc'n⟩] :=
        holds_transfer_3 V E hNE hM P (bound_fAdd 0 1 2 3 (by omega) (by omega) (by omega)) (by simp) rfl 2 0 1 (by simp) (by simp) (by simp) hc0_holds
      have h2 : HoldsAt V E hNE hM P [17, 18, 14, 15, 16] (fSucc 0 3) [⟨x, hx⟩, c0, a, ⟨x', hx'⟩, ⟨c', hc'n⟩] := by
        have hren : rename (fun t => if t = 0 then 0 else 3) (fSucc 0 1) = fSucc 0 3 := by simp [fSucc, fIff, rename, lift]
        rw [← hren]; exact holds_transfer_2 V E hNE hM P (bound_fSucc 0 1 2 (by omega) (by omega)) (by simp) rfl 0 3 (by simp) (by simp) (holds_succ_std V E hNE hM P ⟨x, hx⟩ ⟨x', hx'⟩ hsx)
      have h3 : HoldsAt V E hNE hM P [17, 18, 14, 15, 16] (fSucc 1 4) [⟨x, hx⟩, c0, a, ⟨x', hx'⟩, ⟨c', hc'n⟩] := by
        have hren : rename (fun t => if t = 0 then 1 else 4) (fSucc 0 1) = fSucc 1 4 := by simp [fSucc, fIff, rename, lift]
        rw [← hren]; exact holds_transfer_2 V E hNE hM P (bound_fSucc 0 1 2 (by omega) (by omega)) (by simp) rfl 1 4 (by simp) (by simp) (holds_succ_std V E hNE hM P c0 ⟨c', hc'n⟩ hc's)
      have h4 : HoldsAt V E hNE hM P [17, 18, 14, 15, 16] (shift (shift (fAdd 0 1 2))) [⟨x, hx⟩, c0, a, ⟨x', hx'⟩, ⟨c', hc'n⟩] :=
        holds_zf3 V E hNE hM P (by simp)
          (bound_rename _ 3 5 _ (bound_fAdd 0 1 2 3 (by omega) (by omega) (by omega)) (fun t ht => by match t with | 0 => simp | 1 => simp | 2 => simp | _ + 3 => omega))
          (bound_fSucc 0 3 5 (by omega) (by omega))
          (bound_fSucc 1 4 5 (by omega) (by omega))
          (bound_rename _ 4 5 Nat.succ (bound_rename _ 3 4 Nat.succ (bound_fAdd 0 1 2 3 (by omega) (by omega) (by omega)) (fun _ ht => Nat.succ_lt_succ ht)) (fun _ ht => Nat.succ_lt_succ ht))
          (fun V' E' hNE' hM' s ha hs1 hs2 => by
            rw [eval_rename, eval_fAdd] at ha; rw [eval_fSucc] at hs1 hs2
            dsimp only [shift]; rw [eval_rename, eval_rename, eval_fAdd]
            exact (internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.2.2.2.2.2.2.2.1 (s 2) (s 0) (s 1) (s 3) (s 4) ha hs1 hs2)
          h1 h2 h3
      have h5 := holds_elim_head V E hNE hM P (by omega) (by simp) (by simp)
        (bound_rename _ 3 4 Nat.succ (bound_fAdd 0 1 2 3 (by omega) (by omega) (by omega)) (fun _ ht => Nat.succ_lt_succ ht)) h4
      exact holds_elim_head V E hNE hM P (by omega) (by simp) (by simp) (bound_fAdd 0 1 2 3 (by omega) (by omega) (by omega)) h5
  obtain ⟨yV, hy_add, hy_holds⟩ := (hspec b).mp hind
  have heq : yV = c := Subtype.ext (add_uniq V E hNE hM hy_add hadd)
  exact heq ▸ hy_holds

private theorem holds_mul_std (P : IsNumPkg V E hNE hM) (a b c : NatV V E) (hmul : PalomarZF207History.Mul E a.val b.val c.val) :
    HoldsAt V E hNE hM P [14, 15, 16] (fMul 0 1 2) [a, b, c] := by
  let cTarget := numV V E hNE hM (chi [14, 15, 16, 10] (J_trans 3 (fMul 0 1 2)))
  let params : Nat → V := fun i =>
    if i < 8 then P.ps i
    else if i = 8 then (numV V E hNE hM 11).val
    else if i = 9 then (D_lblV V E hNE hM 11).val
    else if i = 10 then (Eq_lblV V E hNE hM 11 15).val
    else if i = 11 then (Eq_lblV V E hNE hM 11 16).val
    else if i = 12 then (P.isNumV 14 a).val
    else if i = 13 then (D_lblV V E hNE hM 14).val
    else if i = 14 then (D_lblV V E hNE hM 15).val
    else if i = 15 then (D_lblV V E hNE hM 16).val
    else if i = 16 then (C_emptyV V E hNE hM).val
    else if i = 17 then cTarget.val
    else a.val
  let body : Formula := .ex (.ex (.ex
    (.and (fMul 22 3 2)
    (.and (fIsNumRel P.fP 4 3 12 13 14 1)
    (.and (fIsNumRel P.fP 4 2 12 13 15 0)
          (fProvCtx [16, 1, 0, 17, 18, 19, 20] 21))))))
  have hb : Bound body 20 :=
    ⟨bound_fMul 22 3 2 23 (by omega) (by omega) (by omega),
     bound_fIsNumRel P.fP P.hfPb 4 3 12 13 14 1 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
     bound_fIsNumRel P.fP P.hfPb 4 2 12 13 15 0 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
     bound_fProvCtx [16, 1, 0, 17, 18, 19, 20] 21 23 (by simp) (by omega)⟩
  have hspec : ∀ x : NatV V E, eval E body (pushValue params x.val) ↔
      ∃ y : NatV V E, PalomarZF207History.Mul E a.val x.val y.val ∧ HoldsAt V E hNE hM P [14, 15, 16] (fMul 0 1 2) [a, x, y] := by
    intro x; simp only [body, eval, holdsAt_3_iff]
    constructor
    · rintro ⟨y, w1, w2, hm, hw1, hw2, hp⟩
      rw [eval_fMul] at hm; simp only [pushValue, params] at hm
      have hyn : NatObject E y := hm.2.2.1
      let yV : NatV V E := ⟨y, hyn⟩
      have hw1' := (eval_fIsNumRel V E hNE hM P 15 (by omega) 4 3 12 13 14 1 _ x (fun i hi => by rw [pushValue_4]; simp [params, hi]) rfl rfl rfl rfl).mp hw1
      have hw2' := (eval_fIsNumRel V E hNE hM P 16 (by omega) 4 2 12 13 15 0 _ yV (fun i hi => by rw [pushValue_4]; simp [params, hi]) rfl rfl rfl rfl).mp hw2
      simp only [pushValue] at hw1' hw2'
      have hp' := (eval_fProvCtx V E hNE hM [16, 1, 0, 17, 18, 19, 20]
        [P.isNumV 14 a, P.isNumV 15 x, P.isNumV 16 yV, D_lblV V E hNE hM 14, D_lblV V E hNE hM 15, D_lblV V E hNE hM 16, C_emptyV V E hNE hM] 21 _ cTarget
        (by simp [pushValue, params, hw1', hw2']) rfl).mp hp
      exact ⟨yV, hm, hp'⟩
    · rintro ⟨yV, hm, hp⟩
      refine ⟨yV.val, (P.isNumV 15 x).val, (P.isNumV 16 yV).val, ?_, ?_, ?_, ?_⟩
      · rw [eval_fMul]; simpa [pushValue, params] using hm
      · exact (eval_fIsNumRel V E hNE hM P 15 (by omega) 4 3 12 13 14 1 _ x (fun i hi => by rw [pushValue_4]; simp [params, hi]) rfl rfl rfl rfl).mpr rfl
      · exact (eval_fIsNumRel V E hNE hM P 16 (by omega) 4 2 12 13 15 0 _ yV (fun i hi => by rw [pushValue_4]; simp [params, hi]) rfl rfl rfl rfl).mpr rfl
      · exact (eval_fProvCtx V E hNE hM [16, 1, 0, 17, 18, 19, 20]
          [P.isNumV 14 a, P.isNumV 15 x, P.isNumV 16 yV, D_lblV V E hNE hM 14, D_lblV V E hNE hM 15, D_lblV V E hNE hM 16, C_emptyV V E hNE hM] 21 _ cTarget
          (by simp [pushValue, params]) rfl).mpr hp
  have hind : eval E body (pushValue params b.val) := by
    refine omega_ind V E hNE hM 19 body hb params ?_ ?_ b.val b.2
    · intro z hz
      have hzn : NatObject E z := (empty_uniq V E hNE hM hz (numV_spec V E hNE hM 0)).symm ▸ (numV V E hNE hM 0).2
      rw [hspec ⟨z, hzn⟩]
      refine ⟨⟨z, hzn⟩, mul_zero V E hNE hM a.2 hz, ?_⟩
      have h1 : HoldsAt V E hNE hM P [14, 15, 16] (fNatObject 0) [a, ⟨z, hzn⟩, ⟨z, hzn⟩] := by
        have hren : rename (fun _ => 0) (fNatObject 0) = fNatObject 0 := by simp [fNatObject, fOmega, fInductive, fEmpty, fSucc, fIff, fNot, rename, lift]
        rw [← hren]; exact holds_transfer_1 V E hNE hM P (bound_fNatObject 0 1 (by omega)) (by simp) rfl 0 (by simp) (holds_natObject_std V E hNE hM P a)
      have h2 : HoldsAt V E hNE hM P [14, 15, 16] (fEmpty 1) [a, ⟨z, hzn⟩, ⟨z, hzn⟩] := by
        have hren : rename (fun _ => 1) (fEmpty 0) = fEmpty 1 := by simp [fEmpty, fNot, rename, lift]
        rw [← hren]; exact holds_transfer_1 V E hNE hM P (bound_fEmpty 0 1 (by omega)) (by simp) rfl 1 (by simp) (holds_empty_std V E hNE hM P ⟨z, hzn⟩ hz)
      have h3 : HoldsAt V E hNE hM P [14, 15, 16] (fEmpty 2) [a, ⟨z, hzn⟩, ⟨z, hzn⟩] := by
        have hren : rename (fun _ => 2) (fEmpty 0) = fEmpty 2 := by simp [fEmpty, fNot, rename, lift]
        rw [← hren]; exact holds_transfer_1 V E hNE hM P (bound_fEmpty 0 1 (by omega)) (by simp) rfl 2 (by simp) (holds_empty_std V E hNE hM P ⟨z, hzn⟩ hz)
      exact holds_zf3 V E hNE hM P (by simp) (bound_fNatObject 0 3 (by omega)) (bound_fEmpty 1 3 (by omega)) (bound_fEmpty 2 3 (by omega)) (bound_fMul 0 1 2 3 (by omega) (by omega) (by omega))
        (fun V' E' hNE' hM' s hn0 he1 he2 => by
          rw [eval_fNatObject] at hn0; rw [eval_fEmpty] at he1 he2; rw [eval_fMul]
          have h12 := (internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.2.1 (s 1) (s 2) he1 he2
          rw [← h12]; exact (internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 (s 0) (s 1) hn0 he1) h1 h2 h3
    · intro x x' hx hsx hih
      have hx' : NatObject E x' := succ_nat V E hNE hM hx hsx
      obtain ⟨p, hp_mul, hp_holds⟩ := (hspec ⟨x, hx⟩).mp hih
      obtain ⟨c', hc'_add⟩ := add_exists V E hNE hM p.2 a.2
      have hc'n : NatObject E c' := hc'_add.2.2.1
      rw [hspec ⟨x', hx'⟩]
      refine ⟨⟨c', hc'n⟩, mul_succ V E hNE hM hp_mul hsx hc'_add, ?_⟩
      have h1 : HoldsAt V E hNE hM P [17, 18, 14, 15, 16] (rename (fun t => if t = 0 then 2 else if t = 1 then 0 else 1) (fMul 0 1 2)) [⟨x, hx⟩, p, a, ⟨x', hx'⟩, ⟨c', hc'n⟩] :=
        holds_transfer_3 V E hNE hM P (bound_fMul 0 1 2 3 (by omega) (by omega) (by omega)) (by simp) rfl 2 0 1 (by simp) (by simp) (by simp) hp_holds
      have h2 : HoldsAt V E hNE hM P [17, 18, 14, 15, 16] (fSucc 0 3) [⟨x, hx⟩, p, a, ⟨x', hx'⟩, ⟨c', hc'n⟩] := by
        have hren : rename (fun t => if t = 0 then 0 else 3) (fSucc 0 1) = fSucc 0 3 := by simp [fSucc, fIff, rename, lift]
        rw [← hren]; exact holds_transfer_2 V E hNE hM P (bound_fSucc 0 1 2 (by omega) (by omega)) (by simp) rfl 0 3 (by simp) (by simp) (holds_succ_std V E hNE hM P ⟨x, hx⟩ ⟨x', hx'⟩ hsx)
      have h3 : HoldsAt V E hNE hM P [17, 18, 14, 15, 16] (rename (fun t => if t = 0 then 1 else if t = 1 then 2 else 4) (fAdd 0 1 2)) [⟨x, hx⟩, p, a, ⟨x', hx'⟩, ⟨c', hc'n⟩] :=
        holds_transfer_3 V E hNE hM P (bound_fAdd 0 1 2 3 (by omega) (by omega) (by omega)) (by simp) rfl 1 2 4 (by simp) (by simp) (by simp) (holds_add_std V E hNE hM P p a ⟨c', hc'n⟩ hc'_add)
      have h4 : HoldsAt V E hNE hM P [17, 18, 14, 15, 16] (shift (shift (fMul 0 1 2))) [⟨x, hx⟩, p, a, ⟨x', hx'⟩, ⟨c', hc'n⟩] :=
        holds_zf3 V E hNE hM P (by simp)
          (bound_rename _ 3 5 _ (bound_fMul 0 1 2 3 (by omega) (by omega) (by omega)) (fun t ht => by match t with | 0 => simp | 1 => simp | 2 => simp | _ + 3 => omega))
          (bound_fSucc 0 3 5 (by omega) (by omega))
          (bound_rename _ 3 5 _ (bound_fAdd 0 1 2 3 (by omega) (by omega) (by omega)) (fun t ht => by match t with | 0 => simp | 1 => simp | 2 => simp | _ + 3 => omega))
          (bound_rename _ 4 5 Nat.succ (bound_rename _ 3 4 Nat.succ (bound_fMul 0 1 2 3 (by omega) (by omega) (by omega)) (fun _ ht => Nat.succ_lt_succ ht)) (fun _ ht => Nat.succ_lt_succ ht))
          (fun V' E' hNE' hM' s hm hs ha => by
            rw [eval_rename, eval_fMul] at hm; rw [eval_fSucc] at hs; rw [eval_rename, eval_fAdd] at ha
            dsimp only [shift]; rw [eval_rename, eval_rename, eval_fMul]
            exact (internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1 (s 2) (s 0) (s 1) (s 3) (s 4) hm hs ha)
          h1 h2 h3
      have h5 := holds_elim_head V E hNE hM P (by omega) (by simp) (by simp)
        (bound_rename _ 3 4 Nat.succ (bound_fMul 0 1 2 3 (by omega) (by omega) (by omega)) (fun _ ht => Nat.succ_lt_succ ht)) h4
      exact holds_elim_head V E hNE hM P (by omega) (by simp) (by simp) (bound_fMul 0 1 2 3 (by omega) (by omega) (by omega)) h5
  obtain ⟨yV, hy_mul, hy_holds⟩ := (hspec b).mp hind
  have heq : yV = c := Subtype.ext (mul_uniq V E hNE hM hy_mul hmul)
  exact heq ▸ hy_holds

end LiftCtx

/-! ### Part 2: `SigmaLift`, Derivation Lifting, and `holds_fArithProvC1Var` -/

private theorem rename_fEmpty (r : Nat → Nat) (a : Nat) : rename r (fEmpty a) = fEmpty (r a) := by
  simp [fEmpty, fNot, rename, lift]
private theorem rename_fSucc (r : Nat → Nat) (a b : Nat) : rename r (fSucc a b) = fSucc (r a) (r b) := by
  simp [fSucc, fIff, rename, lift]
private theorem rename_fPair (r : Nat → Nat) (a b p : Nat) : rename r (fPair a b p) = fPair (r a) (r b) (r p) := by
  simp [fPair, fIff, rename, lift]
private theorem rename_fOrderedPair (r : Nat → Nat) (a b p : Nat) : rename r (fOrderedPair a b p) = fOrderedPair (r a) (r b) (r p) := by
  simp [fOrderedPair, rename, rename_fPair, lift]
private theorem rename_fAt (r : Nat → Nat) (f x y : Nat) : rename r (fAt f x y) = fAt (r f) (r x) (r y) := by
  simp [fAt, rename, rename_fOrderedPair, lift]
private theorem rename_fFunctionOn (r : Nat → Nat) (f d : Nat) : rename r (fFunctionOn f d) = fFunctionOn (r f) (r d) := by
  simp [fFunctionOn, rename, rename_fAt, rename_fOrderedPair, lift]
private theorem rename_fInductive (r : Nat → Nat) (a : Nat) : rename r (fInductive a) = fInductive (r a) := by
  simp [fInductive, rename, rename_fEmpty, rename_fSucc, lift]
private theorem rename_fOmega (r : Nat → Nat) (w : Nat) : rename r (fOmega w) = fOmega (r w) := by
  simp [fOmega, rename, rename_fInductive, lift]
private theorem rename_fNatObject (r : Nat → Nat) (x : Nat) : rename r (fNatObject x) = fNatObject (r x) := by
  simp [fNatObject, rename, rename_fOmega, lift]
private theorem rename_fNum : ∀ (k : Nat) (r : Nat → Nat) (a : Nat), rename r (fNum k a) = fNum k (r a)
  | 0, r, a => rename_fEmpty r a
  | k + 1, r, a => by simp [fNum, rename, rename_fNum k, rename_fSucc, lift]
private theorem rename_fAdd (r : Nat → Nat) (a b c : Nat) : rename r (fAdd a b c) = fAdd (r a) (r b) (r c) := by
  simp [fAdd, rename, rename_fNatObject, rename_fEmpty, rename_fSucc, rename_fFunctionOn, rename_fAt, lift]
private theorem rename_fMul (r : Nat → Nat) (a b c : Nat) : rename r (fMul a b c) = fMul (r a) (r b) (r c) := by
  simp [fMul, rename, rename_fNatObject, rename_fEmpty, rename_fSucc, rename_fFunctionOn, rename_fAt, rename_fAdd, lift]

private theorem bound_fNum_inv : ∀ (k a n : Nat), Bound (fNum k a) n → a < n
  | 0, a, n, h => by simp [fNum, fEmpty, fNot, Bound] at h; omega
  | _ + 1, a, n, h => by simp [fNum, fSucc, fIff, Bound] at h; omega

private theorem bound_fCalcMc (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcMc a b r) n :=
  ⟨bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fSucc _ _ _ (by omega) (by omega)⟩
private theorem bound_fCalcEc (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcEc a b r) n :=
  ⟨bound_fCantor _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 4 2 _ (by omega),
   bound_fMul _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 3 0 _ (by omega),
   bound_fAdd _ _ _ _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcRho8 (r n : Nat) (hr : r < n) : Bound (fCalcRho8 r) n :=
  ⟨bound_fNatObject 3 _ (by omega), bound_fNatObject 2 _ (by omega), bound_fNatObject 1 _ (by omega), bound_fNatObject 0 _ (by omega),
   ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
   bound_fCalcIc 6 5 4 _ (by omega) (by omega) (by omega), bound_fCalcIc 4 8 3 _ (by omega) (by omega) (by omega),
   bound_fCalcIc 8 6 2 _ (by omega) (by omega) (by omega), bound_fCalcIc 7 6 1 _ (by omega) (by omega) (by omega),
   bound_fCalcIc 2 1 0 _ (by omega) (by omega) (by omega), bound_fCalcIc 3 0 (r + 9) _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcHead1 (r n : Nat) (hr : r < n) : Bound (fCalcHead1 r) n :=
  ⟨bound_fNatObject 1 _ (by omega), bound_fNatObject 0 _ (by omega),
   bound_fCalcUc 4 5 3 _ (by omega) (by omega) (by omega), bound_fCalcNc 3 2 _ (by omega) (by omega),
   bound_fCalcUc 4 2 1 _ (by omega) (by omega) (by omega), bound_fCalcNc 1 0 _ (by omega) (by omega),
   bound_fCalcIc 0 5 (r + 6) _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcHead2 (r n : Nat) (hr : r < n) : Bound (fCalcHead2 r) n :=
  ⟨bound_fNatObject 2 _ (by omega), bound_fNatObject 1 _ (by omega), bound_fNatObject 0 _ (by omega),
   bound_fCalcUc 4 6 3 _ (by omega) (by omega) (by omega), bound_fCalcUc 5 3 2 _ (by omega) (by omega) (by omega),
   bound_fCalcUc 5 6 1 _ (by omega) (by omega) (by omega), bound_fCalcUc 4 1 0 _ (by omega) (by omega) (by omega),
   bound_fCalcIc 2 0 (r + 7) _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcHead3 (r n : Nat) (hr : r < n) : Bound (fCalcHead3 r) n :=
  ⟨bound_fNatObject 2 _ (by omega), bound_fNatObject 1 _ (by omega), bound_fNatObject 0 _ (by omega),
   bound_fCalcMc 6 5 3 _ (by omega) (by omega) (by omega), bound_fCalcEc 6 4 2 _ (by omega) (by omega) (by omega),
   bound_fCalcMc 4 5 1 _ (by omega) (by omega) (by omega), bound_fCalcIc 2 1 0 _ (by omega) (by omega) (by omega),
   bound_fCalcIc 3 0 (r + 7) _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcHead4 (r n : Nat) (hr : r < n) : Bound (fCalcHead4 r) n :=
  ⟨bound_fNatObject 2 _ (by omega), bound_fNatObject 1 _ (by omega), bound_fNatObject 0 _ (by omega),
   bound_fCalcEc 6 5 3 _ (by omega) (by omega) (by omega), bound_fCalcMc 4 6 2 _ (by omega) (by omega) (by omega),
   bound_fCalcMc 4 5 1 _ (by omega) (by omega) (by omega), bound_fCalcIc 2 1 0 _ (by omega) (by omega) (by omega),
   bound_fCalcIc 3 0 (r + 7) _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcHead5 (r n : Nat) (hr : r < n) : Bound (fCalcHead5 r) n :=
  ⟨bound_fNatObject 1 _ (by omega), bound_fNatObject 0 _ (by omega),
   bound_fCalcEc 4 3 2 _ (by omega) (by omega) (by omega), bound_fCalcNc 2 1 _ (by omega) (by omega),
   bound_fCalcUc 3 1 0 _ (by omega) (by omega) (by omega), bound_fCalcNc 0 (r + 5) _ (by omega) (by omega)⟩
private theorem bound_fCalcHead6 (r n : Nat) (hr : r < n) : Bound (fCalcHead6 r) n :=
  ⟨bound_fNatObject 2 _ (by omega), bound_fNatObject 1 _ (by omega), bound_fNatObject 0 _ (by omega),
   bound_fCalcUc 6 5 4 _ (by omega) (by omega) (by omega), bound_fCalcIc 5 7 3 _ (by omega) (by omega) (by omega),
   bound_fCalcUc 6 3 2 _ (by omega) (by omega) (by omega), bound_fCalcUc 6 7 1 _ (by omega) (by omega) (by omega),
   bound_fCalcIc 2 1 0 _ (by omega) (by omega) (by omega), bound_fCalcIc 4 0 (r + 8) _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcGateG (a b c r n : Nat) (ha : a < n) (hb : b < n) (hc : c < n) (hr : r < n) : Bound (fCalcGateG a b c r) n :=
  ⟨bound_fCalcMc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcMc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcMc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcNc _ _ _ (by omega) (by omega),
   bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcNc _ _ _ (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcNc _ _ _ (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcNc _ _ _ (by omega) (by omega),
   bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcNc _ _ _ (by omega) (by omega),
   bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcGateF (r n : Nat) (hr : r < n) : Bound (fCalcGateF r) n :=
  ⟨bound_fNatObject 2 _ (by omega), bound_fNatObject 1 _ (by omega), bound_fNatObject 0 _ (by omega),
   ⟨⟨by omega, by omega⟩, trivial⟩, ⟨⟨by omega, by omega⟩, trivial⟩,
   bound_fCalcEc 12 11 9 _ (by omega) (by omega) (by omega), bound_fCalcUc 10 9 8 _ (by omega) (by omega) (by omega),
   bound_fCalcIc 9 8 7 _ (by omega) (by omega) (by omega), bound_fCalcMc 12 11 6 _ (by omega) (by omega) (by omega),
   bound_fCalcUc 10 6 5 _ (by omega) (by omega) (by omega), bound_fCalcIc 6 5 4 _ (by omega) (by omega) (by omega),
   bound_fCalcGateG 12 11 10 3 _ (by omega) (by omega) (by omega) (by omega), bound_fCalcUc 10 3 2 _ (by omega) (by omega) (by omega),
   bound_fCalcIc 4 2 1 _ (by omega) (by omega) (by omega), bound_fCalcIc 7 1 0 _ (by omega) (by omega) (by omega),
   bound_fCalcNc 0 (r + 13) _ (by omega) (by omega)⟩
private theorem bound_fCalcAxiom (x n : Nat) (hx : x < n) : Bound (fCalcAxiom x) n :=
  ⟨bound_fEmpty x n hx, bound_fCalcRho8 x n hx, bound_fCalcHead1 x n hx, bound_fCalcHead2 x n hx,
   bound_fCalcHead3 x n hx, bound_fCalcHead4 x n hx, bound_fCalcHead5 x n hx, bound_fCalcHead6 x n hx, bound_fCalcGateF x n hx⟩

/-! #### `SigmaLift` Inductive and Core Lifting Theorem -/

private inductive SigmaLift (V : Type) (E : V → V → Prop) : Formula → Prop
  | natObj (a : Nat) : SigmaLift V E (fNatObject a)
  | empty (a : Nat) : SigmaLift V E (fEmpty a)
  | eq (a b : Nat) : SigmaLift V E (.eq a b)
  | mem (a b : Nat) : SigmaLift V E (.mem a b)
  | ne (a b : Nat) : SigmaLift V E (fNot (.eq a b))
  | succ (a b : Nat) : SigmaLift V E (fSucc a b)
  | num (k a : Nat) : SigmaLift V E (fNum k a)
  | add (a b c : Nat) : SigmaLift V E (fAdd a b c)
  | mul (a b c : Nat) : SigmaLift V E (fMul a b c)
  | and {φ ψ : Formula} : SigmaLift V E φ → SigmaLift V E ψ → SigmaLift V E (.and φ ψ)
  | or {φ ψ : Formula} : SigmaLift V E φ → SigmaLift V E ψ → SigmaLift V E (.or φ ψ)
  | exNat {α : Formula} : (∀ s w, eval E α (pushValue s w) → NatObject E w) → SigmaLift V E α → SigmaLift V E (.ex α)

private theorem eval_fAdd_nat3 (V : Type) (E : V → V → Prop) (a b c : Nat) (s : Nat → V) (h : eval E (fAdd a b c) s) : NatObject E (s c) :=
  ((eval_fAdd E a b c s).mp h).2.2.1
private theorem eval_fMul_nat1 (V : Type) (E : V → V → Prop) (a b c : Nat) (s : Nat → V) (h : eval E (fMul a b c) s) : NatObject E (s a) :=
  ((eval_fMul E a b c s).mp h).1
private theorem eval_fMul_nat2 (V : Type) (E : V → V → Prop) (a b c : Nat) (s : Nat → V) (h : eval E (fMul a b c) s) : NatObject E (s b) :=
  ((eval_fMul E a b c s).mp h).2.1
private theorem eval_fMul_nat3 (V : Type) (E : V → V → Prop) (a b c : Nat) (s : Nat → V) (h : eval E (fMul a b c) s) : NatObject E (s c) :=
  ((eval_fMul E a b c s).mp h).2.2.1
private theorem eval_fCantor_nat3 (V : Type) (E : V → V → Prop) (a b z : Nat) (s : Nat → V) (h : eval E (fCantor a b z) s) : NatObject E (s z) :=
  ((eval_fCantor E a b z s).mp h).2.2.1
private theorem eval_fBeta_nat3 (V : Type) (E : V → V → Prop) (c d i x : Nat) (s : Nat → V) (h : eval E (fBeta c d i x) s) : NatObject E (s i) :=
  (eval_fNatObject E i s).mp h.2.2.1
private theorem eval_fBeta_nat4 (V : Type) (E : V → V → Prop) (c d i x : Nat) (s : Nat → V) (h : eval E (fBeta c d i x) s) : NatObject E (s x) :=
  (eval_fNatObject E x s).mp h.2.2.2.1
private theorem eval_fCalcIc_nat3 (V : Type) (E : V → V → Prop) (a b r : Nat) (s : Nat → V) (h : eval E (fCalcIc a b r) s) : NatObject E (s r) := by
  rcases h with ⟨_, _, _, _, hm⟩; exact eval_fMul_nat3 V E 0 1 (r + 2) _ hm
private theorem eval_fCalcUc_nat3 (V : Type) (E : V → V → Prop) (a b r : Nat) (s : Nat → V) (h : eval E (fCalcUc a b r) s) : NatObject E (s r) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, ha⟩; exact eval_fAdd_nat3 V E 1 0 (r + 4) _ ha
private theorem eval_fCalcEc_nat3 (V : Type) (E : V → V → Prop) (a b r : Nat) (s : Nat → V) (h : eval E (fCalcEc a b r) s) : NatObject E (s r) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, ha⟩; exact eval_fAdd_nat3 V E 1 0 (r + 4) _ ha
private theorem eval_fCalcNc_nat2 (V : Type) (E : V → V → Prop) (b r : Nat) (s : Nat → V) (h : eval E (fCalcNc b r) s) : NatObject E (s r) := by
  rcases h with ⟨_, _, hic⟩; exact eval_fCalcIc_nat3 V E (b + 1) 0 (r + 1) _ hic
private def exN : Nat → Formula → Formula
  | 0, φ => φ
  | n + 1, φ => .ex (exN n φ)

private theorem eval_exN_nat {V : Type} {E : V → V → Prop} :
    ∀ (m : Nat) (ψ : Formula) (k : Nat),
      (∀ s, eval E ψ s → NatObject E (s (k + m))) →
      ∀ s, eval E (exN m ψ) s → NatObject E (s k)
  | 0, _, _, h, s, hs => h s hs
  | m + 1, ψ, k, h, s, ⟨w, hw⟩ =>
      eval_exN_nat m ψ (k + 1) (fun t ht => by
        have h' : k + 1 + m = k + (m + 1) := by omega
        rw [h']; exact h t ht) (pushValue s w) hw

private theorem sigmaLift_exN {V : Type} {E : V → V → Prop} :
    ∀ (n : Nat) (φ : Formula),
      (∀ i, i < n → ∀ s, eval E φ s → NatObject E (s i)) →
      SigmaLift V E φ →
      SigmaLift V E (exN n φ)
  | 0, _, _, h => h
  | n + 1, φ, hnat, h =>
      .exNat (fun s w hw =>
        eval_exN_nat n φ 0 (fun t ht => by simpa using hnat n (Nat.lt_succ_self n) t ht) (pushValue s w) hw)
        (sigmaLift_exN n φ (fun i hi => hnat i (Nat.lt_succ_of_lt hi)) h)

private theorem eval_fCalcGateG_nat4 (V : Type) (E : V → V → Prop) (a b c r : Nat) (s : Nat → V) (h : eval E (fCalcGateG a b c r) s) : NatObject E (s r) := by
  have h1 : ∀ t, eval E (exN 11
      (.and (fCalcMc (c + 11) (b + 11) 10)
      (.and (fCalcMc (c + 11) (a + 11) 9)
      (.and (fCalcIc 10 9 8)
      (.and (fCalcUc (c + 11) 8 7)
      (.and (fCalcMc (a + 11) (c + 11) 6)
      (.and (fCalcNc 6 5)
      (.and (fCalcIc (c + 11) 5 4)
      (.and (fCalcUc (a + 11) 4 3)
      (.and (fCalcNc 3 2)
      (.and (fCalcIc (c + 11) 2 1)
      (.and (fCalcUc (a + 11) 1 0)
        (exN 10
          (.and (fCalcIc 17 10 9)
          (.and (fCalcUc (b + 21) 9 8)
          (.and (fCalcNc 8 7)
          (.and (fCalcIc (c + 21) 7 6)
          (.and (fCalcUc (b + 21) 6 5)
          (.and (fCalcNc 5 4)
          (.and (fCalcIc 16 4 3)
          (.and (fCalcUc (a + 21) 3 2)
          (.and (fCalcIc (c + 21) 16 1)
          (.and (fCalcNc 1 0) (fCalcIc 2 0 (r + 21))))))))))))))))))))))))) t → NatObject E (t r) := by
    refine eval_exN_nat 11 _ r ?_
    rintro t ⟨_, _, _, _, _, _, _, _, _, _, _, hinner⟩
    refine eval_exN_nat 10 _ (r + 11) ?_ t hinner
    rintro u ⟨_, _, _, _, _, _, _, _, _, _, hlast⟩
    have hidx : r + 11 + 10 = r + 21 := by omega
    rw [hidx]; exact eval_fCalcIc_nat3 V E 2 0 (r + 21) u hlast
  exact h1 s h

private def fArithStepBody : Formula :=
  .ex (.and (fNatObject 0) (.and (fBeta 4 3 1 0)
    (.or (fCalcAxiom 0)
    (.or
      (.ex (.ex (.ex (.ex
        (.and (.mem 3 5) (.and (.mem 2 5)
        (.and (fBeta 8 7 3 1) (.and (fBeta 8 7 2 0) (fCalcIc 1 4 0)))))))))
      (.ex (.ex (.ex
        (.and (.mem 2 4) (.and (fNatObject 1)
        (.and (fBeta 7 6 2 0) (fCalcUc 1 0 3)))))))))))

private def fArithInnerAll : Formula :=
  .all (.imp (.mem 0 4) fArithStepBody)

private theorem bound_fArithInnerAll : Bound fArithInnerAll 5 :=
  provC_num_code_bridge.2.2.2.2.1.2.2.2.2.2.2.2

private theorem bound_fArithStepBody : Bound fArithStepBody 6 :=
  bound_fArithInnerAll.2

private theorem eval_fBeta_congr {V' : Type} (E' : V' → V' → Prop) (c d i x : Nat) (s1 s2 : Nat → V')
    (hc : s1 c = s2 c) (hd : s1 d = s2 d) (hi : s1 i = s2 i) (hx : s1 x = s2 x) :
    eval E' (fBeta c d i x) s1 ↔ eval E' (fBeta c d i x) s2 := by
  simp only [fBeta, eval, eval_fNatObject, eval_fSucc, eval_fMul, eval_fAdd, pushValue, hc, hd, hi, hx]

private theorem eval_fArithStepBody_indep {V' : Type} (E' : V' → V' → Prop) (s1 s2 : Nat → V')
    (h0 : s1 0 = s2 0) (h2 : s1 2 = s2 2) (h3 : s1 3 = s2 3) :
    eval E' fArithStepBody s1 ↔ eval E' fArithStepBody s2 := by
  simp only [fArithStepBody, eval, eval_fNatObject, eval_fCalcIc, eval_fCalcUc, pushValue]
  refine exists_congr fun x => and_congr Iff.rfl (and_congr
    (eval_fBeta_congr E' 4 3 1 0 _ _ h3 h2 h0 rfl)
    (or_congr (eval_congr_bound E' (fCalcAxiom 0) 1 _ _ (bound_fCalcAxiom 0 1 (by omega))
      (fun t ht => by have ht0 : t = 0 := (by omega); subst ht0; rfl))
      (or_congr
        (exists_congr fun j => exists_congr fun k => exists_congr fun a => exists_congr fun imp =>
          by simp only [h0]; exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr
            (eval_fBeta_congr E' 8 7 3 1 _ _ h3 h2 rfl rfl)
            (and_congr (eval_fBeta_congr E' 8 7 2 0 _ _ h3 h2 rfl rfl) Iff.rfl))))
        (exists_congr fun j => exists_congr fun a => exists_congr fun b =>
          by simp only [h0]; exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr
            (eval_fBeta_congr E' 7 6 2 0 _ _ h3 h2 rfl rfl) Iff.rfl))))))

section LiftCtx2
variable (V : Type) (E : V → V → Prop) (hNE : Nonempty V) (hM : Model E)
include hNE hM

private theorem getD_eq_getElem {ks : List (NatV V E)} {i : Nat} (hi : i < ks.length) :
    ks.getD i (numV V E hNE hM 0) = ks[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem pushValue_getD (ks : List (NatV V E)) (w : NatV V E) :
    pushValue (fun i => (ks.getD i (numV V E hNE hM 0)).val) w.val =
    fun i => ((w :: ks).getD i (numV V E hNE hM 0)).val := by
  funext i; cases i <;> rfl

private theorem holds_sigmaLift (P : IsNumPkg V E hNE hM) {φ : Formula} (hSL : SigmaLift V E φ) :
    ∀ {env : List Nat} (_henv : ∀ u, u ∈ env → 14 ≤ u) {ks : List (NatV V E)} (_hlen : env.length = ks.length),
      Bound φ env.length →
      eval E φ (fun i => (ks.getD i (numV V E hNE hM 0)).val) →
      HoldsAt V E hNE hM P env φ ks := by
  induction hSL with
  | natObj a =>
    intro env henv ks hlen hφ _
    have ha : a < env.length := by have h := hφ.2.1; omega
    have hren : rename (fun _ => a) (fNatObject 0) = fNatObject a := rename_fNatObject _ 0
    rw [← hren]
    exact holds_transfer_1 V E hNE hM P (bound_fNatObject 0 1 (by omega)) henv hlen a ha
      (holds_natObject_std V E hNE hM P _)
  | empty a =>
    intro env henv ks hlen hφ hev
    have ha : a < env.length := by have h := hφ.1.2; omega
    rw [eval_fEmpty, getD_eq_getElem V E hNE hM (hlen ▸ ha)] at hev
    have hren : rename (fun _ => a) (fEmpty 0) = fEmpty a := rename_fEmpty _ 0
    rw [← hren]
    exact holds_transfer_1 V E hNE hM P (bound_fEmpty 0 1 (by omega)) henv hlen a ha
      (holds_empty_std V E hNE hM P _ hev)
  | eq a b =>
    intro env henv ks hlen hφ hev
    have ha : a < env.length := hφ.1; have hb : b < env.length := hφ.2
    have heq : (ks[a]'(hlen ▸ ha)).val = (ks[b]'(hlen ▸ hb)).val := by
      change (ks.getD a (numV V E hNE hM 0)).val = (ks.getD b (numV V E hNE hM 0)).val at hev
      rw [getD_eq_getElem V E hNE hM (hlen ▸ ha), getD_eq_getElem V E hNE hM (hlen ▸ hb)] at hev
      exact hev
    exact holds_transfer_2 V E hNE hM P (φ := .eq 0 1) ⟨by omega, by omega⟩ henv hlen a b ha hb
      (holds_eq_std V E hNE hM P _ _ (Subtype.ext heq))
  | mem a b =>
    intro env henv ks hlen hφ hev
    have ha : a < env.length := hφ.1; have hb : b < env.length := hφ.2
    have hmem : E (ks[a]'(hlen ▸ ha)).val (ks[b]'(hlen ▸ hb)).val := by
      change E (ks.getD a (numV V E hNE hM 0)).val (ks.getD b (numV V E hNE hM 0)).val at hev
      rw [getD_eq_getElem V E hNE hM (hlen ▸ ha), getD_eq_getElem V E hNE hM (hlen ▸ hb)] at hev
      exact hev
    exact holds_transfer_2 V E hNE hM P (φ := .mem 0 1) ⟨by omega, by omega⟩ henv hlen a b ha hb
      (holds_mem_std V E hNE hM P _ _ hmem)
  | ne a b =>
    intro env henv ks hlen hφ hev
    have ha : a < env.length := hφ.1.1; have hb : b < env.length := hφ.1.2
    have hne : (ks[a]'(hlen ▸ ha)).val ≠ (ks[b]'(hlen ▸ hb)).val := by
      change (ks.getD a (numV V E hNE hM 0)).val ≠ (ks.getD b (numV V E hNE hM 0)).val at hev
      rw [getD_eq_getElem V E hNE hM (hlen ▸ ha), getD_eq_getElem V E hNE hM (hlen ▸ hb)] at hev
      exact hev
    exact holds_transfer_2 V E hNE hM P (φ := fNot (.eq 0 1)) ⟨⟨by omega, by omega⟩, trivial⟩ henv hlen a b ha hb
      (holds_ne_std V E hNE hM P _ _ hne)
  | succ a b =>
    intro env henv ks hlen hφ hev
    have ha : a < env.length := by have h := hφ.1.2.1.2; omega
    have hb : b < env.length := by have h := hφ.1.1.2; omega
    rw [eval_fSucc, getD_eq_getElem V E hNE hM (hlen ▸ ha), getD_eq_getElem V E hNE hM (hlen ▸ hb)] at hev
    have hren : rename (fun t => if t = 0 then a else b) (fSucc 0 1) = fSucc a b := rename_fSucc _ 0 1
    rw [← hren]
    exact holds_transfer_2 V E hNE hM P (bound_fSucc 0 1 2 (by omega) (by omega)) henv hlen a b ha hb
      (holds_succ_std V E hNE hM P _ _ hev)
  | num k a =>
    intro env henv ks hlen hφ hev
    have ha : a < env.length := bound_fNum_inv k a env.length hφ
    rw [eval_fNum, getD_eq_getElem V E hNE hM (hlen ▸ ha)] at hev
    have hren : rename (fun _ => a) (fNum k 0) = fNum k a := rename_fNum k _ 0
    rw [← hren]
    exact holds_transfer_1 V E hNE hM P (bound_fNum_local k 0 1 (by omega)) henv hlen a ha
      (holds_num_std V E hNE hM P k _ hev)
  | add a b c =>
    intro env henv ks hlen hφ hev
    have ha : a < env.length := by have h := hφ.1.2.1; omega
    have hb : b < env.length := by have h := hφ.2.1.2.1; omega
    have hc : c < env.length := by have h := hφ.2.2.1.2.1; omega
    rw [eval_fAdd, getD_eq_getElem V E hNE hM (hlen ▸ ha), getD_eq_getElem V E hNE hM (hlen ▸ hb), getD_eq_getElem V E hNE hM (hlen ▸ hc)] at hev
    have hren : rename (fun t => if t = 0 then a else if t = 1 then b else c) (fAdd 0 1 2) = fAdd a b c := rename_fAdd _ 0 1 2
    rw [← hren]
    exact holds_transfer_3 V E hNE hM P (bound_fAdd 0 1 2 3 (by omega) (by omega) (by omega)) henv hlen a b c ha hb hc
      (holds_add_std V E hNE hM P _ _ _ hev)
  | mul a b c =>
    intro env henv ks hlen hφ hev
    have ha : a < env.length := by have h := hφ.1.2.1; omega
    have hb : b < env.length := by have h := hφ.2.1.2.1; omega
    have hc : c < env.length := by have h := hφ.2.2.1.2.1; omega
    rw [eval_fMul, getD_eq_getElem V E hNE hM (hlen ▸ ha), getD_eq_getElem V E hNE hM (hlen ▸ hb), getD_eq_getElem V E hNE hM (hlen ▸ hc)] at hev
    have hren : rename (fun t => if t = 0 then a else if t = 1 then b else c) (fMul 0 1 2) = fMul a b c := rename_fMul _ 0 1 2
    rw [← hren]
    exact holds_transfer_3 V E hNE hM P (bound_fMul 0 1 2 3 (by omega) (by omega) (by omega)) henv hlen a b c ha hb hc
      (holds_mul_std V E hNE hM P _ _ _ hev)
  | and _ _ ih1 ih2 =>
    intro env henv ks hlen hφ hev
    exact holds_and V E hNE hM P (ih1 henv hlen hφ.1 hev.1) (ih2 henv hlen hφ.2 hev.2)
  | or _ _ ih1 ih2 =>
    intro env henv ks hlen hφ hev
    rcases hev with h1 | h2
    · exact holds_or1 V E hNE hM P henv hφ.1 hφ.2 (ih1 henv hlen hφ.1 h1)
    · exact holds_or2 V E hNE hM P henv hφ.1 hφ.2 (ih2 henv hlen hφ.2 h2)
  | @exNat α hnat _ ih =>
    intro env henv ks hlen hφ hev
    rcases hev with ⟨w, hw⟩
    have hwn : NatObject E w := hnat _ w hw
    let wV : NatV V E := ⟨w, hwn⟩
    let v := freshLabel env
    have hv : 14 ≤ v := freshLabel_ge14 env
    have hvnot : v ∉ env := freshLabel_not_mem env
    have henv' : ∀ u, u ∈ v :: env → 14 ≤ u := fun u hu => by cases hu with | head => exact hv | tail _ h => exact henv u h
    have hw' : eval E α (fun i => ((wV :: ks).getD i (numV V E hNE hM 0)).val) := by
      rw [← pushValue_getD V E hNE hM ks wV]; exact hw
    exact holds_exI V E hNE hM P hv hvnot henv hφ (ih henv' (by simp [hlen]) hφ hw')

private theorem eval_fNum_nat (k a : Nat) (s : Nat → V) (h : eval E (fNum k a) s) : NatObject E (s a) :=
  (numeral_eq_numV V E hNE hM ((eval_fNum E k a s).mp h)).symm ▸ (numV V E hNE hM k).2
private theorem eval_fCalcMc_nat3 (a b r : Nat) (s : Nat → V) (h : eval E (fCalcMc a b r) s) : NatObject E (s r) := by
  rcases h with ⟨_, hic, hs⟩
  exact succ_nat V E hNE hM (eval_fCalcIc_nat3 V E (a + 1) (b + 1) 0 _ hic) ((eval_fSucc E 0 (r + 1) _).mp hs)

omit hNE hM in
private theorem sigmaLift_fBeta (c d i x : Nat) : SigmaLift V E (fBeta c d i x) :=
  .and (.natObj c) (.and (.natObj d) (.and (.natObj i) (.and (.natObj x)
    (sigmaLift_exN 5 _ (fun j hj s ⟨_, hm1, _, hm2, _⟩ => by
      match j with
      | 0 => exact eval_fMul_nat3 V E 1 2 0 s hm2
      | 1 => exact eval_fMul_nat1 V E 1 2 0 s hm2
      | 2 => exact eval_fMul_nat2 V E 1 2 0 s hm2
      | 3 => exact eval_fMul_nat3 V E 4 (d + 5) 3 s hm1
      | 4 => exact eval_fMul_nat1 V E 4 (d + 5) 3 s hm1
      | _ + 5 => omega)
      (.and (.succ (i + 5) 4) (.and (.mul 4 (d + 5) 3) (.and (.succ 3 2)
      (.and (.mul 1 2 0) (.and (.add 0 (x + 5) (c + 5)) (.mem (x + 5) 2))))))))))

private theorem sigmaLift_fCantor (a b z : Nat) : SigmaLift V E (fCantor a b z) :=
  .and (.natObj a) (.and (.natObj b) (.and (.natObj z)
    (sigmaLift_exN 6 _ (fun j hj s ⟨h5, h4, _, h32, h1, h0, _⟩ => by
      match j with
      | 0 => exact eval_fMul_nat3 V E 5 (z + 6) 0 s h0
      | 1 => exact eval_fMul_nat3 V E 5 (b + 6) 1 s h1
      | 2 => exact eval_fMul_nat3 V E 4 3 2 s h32
      | 3 => exact eval_fMul_nat2 V E 4 3 2 s h32
      | 4 => exact eval_fAdd_nat3 V E (a + 6) (b + 6) 4 s h4
      | 5 => exact eval_fNum_nat V E hNE hM 2 5 s h5
      | _ + 6 => omega)
      (.and (.num 2 5) (.and (.add (a + 6) (b + 6) 4) (.and (.succ 4 3)
      (.and (.mul 4 3 2) (.and (.mul 5 (b + 6) 1) (.and (.mul 5 (z + 6) 0) (.add 2 1 0))))))))))

private theorem sigmaLift_fCalcIc (a b res : Nat) : SigmaLift V E (fCalcIc a b res) :=
  sigmaLift_exN 2 _ (fun j hj s ⟨hc, hn, _⟩ => by
    match j with
    | 0 => exact eval_fNum_nat V E hNE hM 4 0 s hn
    | 1 => exact eval_fCantor_nat3 V E (a + 2) (b + 2) 1 s hc
    | _ + 2 => omega)
    (.and (sigmaLift_fCantor V E hNE hM (a + 2) (b + 2) 1) (.and (.num 4 0) (.mul 0 1 (res + 2))))

private theorem sigmaLift_fCalcMc (a b res : Nat) : SigmaLift V E (fCalcMc a b res) :=
  .exNat (fun _ _ ⟨hic, _⟩ => eval_fCalcIc_nat3 V E (a + 1) (b + 1) 0 _ hic)
    (.and (sigmaLift_fCalcIc V E hNE hM (a + 1) (b + 1) 0) (.succ 0 (res + 1)))

private theorem sigmaLift_fCalcUc (a B res : Nat) : SigmaLift V E (fCalcUc a B res) :=
  sigmaLift_exN 4 _ (fun j hj s ⟨hc, h4, hm, h2, _⟩ => by
    match j with
    | 0 => exact eval_fNum_nat V E hNE hM 2 0 s h2
    | 1 => exact eval_fMul_nat3 V E 2 3 1 s hm
    | 2 => exact eval_fNum_nat V E hNE hM 4 2 s h4
    | 3 => exact eval_fCantor_nat3 V E (B + 4) (a + 4) 3 s hc
    | _ + 4 => omega)
    (.and (sigmaLift_fCantor V E hNE hM (B + 4) (a + 4) 3)
    (.and (.num 4 2) (.and (.mul 2 3 1) (.and (.num 2 0) (.add 1 0 (res + 4))))))

private theorem sigmaLift_fCalcEc (a b res : Nat) : SigmaLift V E (fCalcEc a b res) :=
  sigmaLift_exN 4 _ (fun j hj s ⟨hc, h4, hm, h3, _⟩ => by
    match j with
    | 0 => exact eval_fNum_nat V E hNE hM 3 0 s h3
    | 1 => exact eval_fMul_nat3 V E 2 3 1 s hm
    | 2 => exact eval_fNum_nat V E hNE hM 4 2 s h4
    | 3 => exact eval_fCantor_nat3 V E (a + 4) (b + 4) 3 s hc
    | _ + 4 => omega)
    (.and (sigmaLift_fCantor V E hNE hM (a + 4) (b + 4) 3)
    (.and (.num 4 2) (.and (.mul 2 3 1) (.and (.num 3 0) (.add 1 0 (res + 4))))))

private theorem sigmaLift_fCalcNc (B res : Nat) : SigmaLift V E (fCalcNc B res) :=
  .exNat (fun _ _ ⟨hn, _⟩ => eval_fNum_nat V E hNE hM 1 0 _ hn)
    (.and (.num 1 0) (sigmaLift_fCalcIc V E hNE hM (B + 1) 0 (res + 1)))

private theorem sigmaLift_fCalcRho8 (res : Nat) : SigmaLift V E (fCalcRho8 res) :=
  sigmaLift_exN 4 _ (fun j hj s ⟨h3, h2, h1, h0, _⟩ => by
    match j with
    | 0 => exact (eval_fNatObject E 0 s).mp h0
    | 1 => exact (eval_fNatObject E 1 s).mp h1
    | 2 => exact (eval_fNatObject E 2 s).mp h2
    | 3 => exact (eval_fNatObject E 3 s).mp h3
    | _ + 4 => omega)
    (.and (.natObj 3) (.and (.natObj 2) (.and (.natObj 1) (.and (.natObj 0)
    (.and (.or (.mem 0 3) (.eq 0 3))
      (sigmaLift_exN 5 _ (fun j hj s ⟨h4, h3, h2, h1, h0, _⟩ => by
        match j with
        | 0 => exact eval_fCalcIc_nat3 V E 2 1 0 s h0
        | 1 => exact eval_fCalcIc_nat3 V E 7 6 1 s h1
        | 2 => exact eval_fCalcIc_nat3 V E 8 6 2 s h2
        | 3 => exact eval_fCalcIc_nat3 V E 4 8 3 s h3
        | 4 => exact eval_fCalcIc_nat3 V E 6 5 4 s h4
        | _ + 5 => omega)
        (.and (sigmaLift_fCalcIc V E hNE hM 6 5 4) (.and (sigmaLift_fCalcIc V E hNE hM 4 8 3)
        (.and (sigmaLift_fCalcIc V E hNE hM 8 6 2) (.and (sigmaLift_fCalcIc V E hNE hM 7 6 1)
        (.and (sigmaLift_fCalcIc V E hNE hM 2 1 0) (sigmaLift_fCalcIc V E hNE hM 3 0 (res + 9)))))))))))))

private theorem sigmaLift_fCalcHead1 (res : Nat) : SigmaLift V E (fCalcHead1 res) :=
  sigmaLift_exN 2 _ (fun j hj s ⟨h1, h0, _⟩ => by
    match j with
    | 0 => exact (eval_fNatObject E 0 s).mp h0
    | 1 => exact (eval_fNatObject E 1 s).mp h1
    | _ + 2 => omega)
    (.and (.natObj 1) (.and (.natObj 0)
      (sigmaLift_exN 4 _ (fun j hj s ⟨h3, h2, h1, h0, _⟩ => by
        match j with
        | 0 => exact eval_fCalcNc_nat2 V E 1 0 s h0
        | 1 => exact eval_fCalcUc_nat3 V E 4 2 1 s h1
        | 2 => exact eval_fCalcNc_nat2 V E 3 2 s h2
        | 3 => exact eval_fCalcUc_nat3 V E 4 5 3 s h3
        | _ + 4 => omega)
        (.and (sigmaLift_fCalcUc V E hNE hM 4 5 3) (.and (sigmaLift_fCalcNc V E hNE hM 3 2)
        (.and (sigmaLift_fCalcUc V E hNE hM 4 2 1) (.and (sigmaLift_fCalcNc V E hNE hM 1 0)
          (sigmaLift_fCalcIc V E hNE hM 0 5 (res + 6)))))))))

private theorem sigmaLift_fCalcHead2 (res : Nat) : SigmaLift V E (fCalcHead2 res) :=
  sigmaLift_exN 3 _ (fun j hj s ⟨h2, h1, h0, _⟩ => by
    match j with
    | 0 => exact (eval_fNatObject E 0 s).mp h0
    | 1 => exact (eval_fNatObject E 1 s).mp h1
    | 2 => exact (eval_fNatObject E 2 s).mp h2
    | _ + 3 => omega)
    (.and (.natObj 2) (.and (.natObj 1) (.and (.natObj 0)
      (sigmaLift_exN 4 _ (fun j hj s ⟨h3, h2, h1, h0, _⟩ => by
        match j with
        | 0 => exact eval_fCalcUc_nat3 V E 4 1 0 s h0
        | 1 => exact eval_fCalcUc_nat3 V E 5 6 1 s h1
        | 2 => exact eval_fCalcUc_nat3 V E 5 3 2 s h2
        | 3 => exact eval_fCalcUc_nat3 V E 4 6 3 s h3
        | _ + 4 => omega)
        (.and (sigmaLift_fCalcUc V E hNE hM 4 6 3) (.and (sigmaLift_fCalcUc V E hNE hM 5 3 2)
        (.and (sigmaLift_fCalcUc V E hNE hM 5 6 1) (.and (sigmaLift_fCalcUc V E hNE hM 4 1 0)
          (sigmaLift_fCalcIc V E hNE hM 2 0 (res + 7))))))))))

private theorem sigmaLift_fCalcHead3 (res : Nat) : SigmaLift V E (fCalcHead3 res) :=
  sigmaLift_exN 3 _ (fun j hj s ⟨h2, h1, h0, _⟩ => by
    match j with
    | 0 => exact (eval_fNatObject E 0 s).mp h0
    | 1 => exact (eval_fNatObject E 1 s).mp h1
    | 2 => exact (eval_fNatObject E 2 s).mp h2
    | _ + 3 => omega)
    (.and (.natObj 2) (.and (.natObj 1) (.and (.natObj 0)
      (sigmaLift_exN 4 _ (fun j hj s ⟨h3, h2, h1, h0, _⟩ => by
        match j with
        | 0 => exact eval_fCalcIc_nat3 V E 2 1 0 s h0
        | 1 => exact eval_fCalcMc_nat3 V E hNE hM 4 5 1 s h1
        | 2 => exact eval_fCalcEc_nat3 V E 6 4 2 s h2
        | 3 => exact eval_fCalcMc_nat3 V E hNE hM 6 5 3 s h3
        | _ + 4 => omega)
        (.and (sigmaLift_fCalcMc V E hNE hM 6 5 3) (.and (sigmaLift_fCalcEc V E hNE hM 6 4 2)
        (.and (sigmaLift_fCalcMc V E hNE hM 4 5 1) (.and (sigmaLift_fCalcIc V E hNE hM 2 1 0)
          (sigmaLift_fCalcIc V E hNE hM 3 0 (res + 7))))))))))

private theorem sigmaLift_fCalcHead4 (res : Nat) : SigmaLift V E (fCalcHead4 res) :=
  sigmaLift_exN 3 _ (fun j hj s ⟨h2, h1, h0, _⟩ => by
    match j with
    | 0 => exact (eval_fNatObject E 0 s).mp h0
    | 1 => exact (eval_fNatObject E 1 s).mp h1
    | 2 => exact (eval_fNatObject E 2 s).mp h2
    | _ + 3 => omega)
    (.and (.natObj 2) (.and (.natObj 1) (.and (.natObj 0)
      (sigmaLift_exN 4 _ (fun j hj s ⟨h3, h2, h1, h0, _⟩ => by
        match j with
        | 0 => exact eval_fCalcIc_nat3 V E 2 1 0 s h0
        | 1 => exact eval_fCalcMc_nat3 V E hNE hM 4 5 1 s h1
        | 2 => exact eval_fCalcMc_nat3 V E hNE hM 4 6 2 s h2
        | 3 => exact eval_fCalcEc_nat3 V E 6 5 3 s h3
        | _ + 4 => omega)
        (.and (sigmaLift_fCalcEc V E hNE hM 6 5 3) (.and (sigmaLift_fCalcMc V E hNE hM 4 6 2)
        (.and (sigmaLift_fCalcMc V E hNE hM 4 5 1) (.and (sigmaLift_fCalcIc V E hNE hM 2 1 0)
          (sigmaLift_fCalcIc V E hNE hM 3 0 (res + 7))))))))))

private theorem sigmaLift_fCalcHead5 (res : Nat) : SigmaLift V E (fCalcHead5 res) :=
  sigmaLift_exN 2 _ (fun j hj s ⟨h1, h0, _⟩ => by
    match j with
    | 0 => exact (eval_fNatObject E 0 s).mp h0
    | 1 => exact (eval_fNatObject E 1 s).mp h1
    | _ + 2 => omega)
    (.and (.natObj 1) (.and (.natObj 0)
      (sigmaLift_exN 3 _ (fun j hj s ⟨h2, h1, h0, _⟩ => by
        match j with
        | 0 => exact eval_fCalcUc_nat3 V E 3 1 0 s h0
        | 1 => exact eval_fCalcNc_nat2 V E 2 1 s h1
        | 2 => exact eval_fCalcEc_nat3 V E 4 3 2 s h2
        | _ + 3 => omega)
        (.and (sigmaLift_fCalcEc V E hNE hM 4 3 2) (.and (sigmaLift_fCalcNc V E hNE hM 2 1)
        (.and (sigmaLift_fCalcUc V E hNE hM 3 1 0) (sigmaLift_fCalcNc V E hNE hM 0 (res + 5))))))))

private theorem sigmaLift_fCalcHead6 (res : Nat) : SigmaLift V E (fCalcHead6 res) :=
  sigmaLift_exN 3 _ (fun j hj s ⟨h2, h1, h0, _⟩ => by
    match j with
    | 0 => exact (eval_fNatObject E 0 s).mp h0
    | 1 => exact (eval_fNatObject E 1 s).mp h1
    | 2 => exact (eval_fNatObject E 2 s).mp h2
    | _ + 3 => omega)
    (.and (.natObj 2) (.and (.natObj 1) (.and (.natObj 0)
      (sigmaLift_exN 5 _ (fun j hj s ⟨h4, h3, h2, h1, h0, _⟩ => by
        match j with
        | 0 => exact eval_fCalcIc_nat3 V E 2 1 0 s h0
        | 1 => exact eval_fCalcUc_nat3 V E 6 7 1 s h1
        | 2 => exact eval_fCalcUc_nat3 V E 6 3 2 s h2
        | 3 => exact eval_fCalcIc_nat3 V E 5 7 3 s h3
        | 4 => exact eval_fCalcUc_nat3 V E 6 5 4 s h4
        | _ + 5 => omega)
        (.and (sigmaLift_fCalcUc V E hNE hM 6 5 4) (.and (sigmaLift_fCalcIc V E hNE hM 5 7 3)
        (.and (sigmaLift_fCalcUc V E hNE hM 6 3 2) (.and (sigmaLift_fCalcUc V E hNE hM 6 7 1)
        (.and (sigmaLift_fCalcIc V E hNE hM 2 1 0) (sigmaLift_fCalcIc V E hNE hM 4 0 (res + 8)))))))))))

private theorem sigmaLift_fCalcGateG (a b c res : Nat) : SigmaLift V E (fCalcGateG a b c res) :=
  sigmaLift_exN 11 _ (fun j hj s ⟨h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, _⟩ => by
    match j with
    | 0 => exact eval_fCalcUc_nat3 V E (a + 11) 1 0 s h0
    | 1 => exact eval_fCalcIc_nat3 V E (c + 11) 2 1 s h1
    | 2 => exact eval_fCalcNc_nat2 V E 3 2 s h2
    | 3 => exact eval_fCalcUc_nat3 V E (a + 11) 4 3 s h3
    | 4 => exact eval_fCalcIc_nat3 V E (c + 11) 5 4 s h4
    | 5 => exact eval_fCalcNc_nat2 V E 6 5 s h5
    | 6 => exact eval_fCalcMc_nat3 V E hNE hM (a + 11) (c + 11) 6 s h6
    | 7 => exact eval_fCalcUc_nat3 V E (c + 11) 8 7 s h7
    | 8 => exact eval_fCalcIc_nat3 V E 10 9 8 s h8
    | 9 => exact eval_fCalcMc_nat3 V E hNE hM (c + 11) (a + 11) 9 s h9
    | 10 => exact eval_fCalcMc_nat3 V E hNE hM (c + 11) (b + 11) 10 s h10
    | _ + 11 => omega)
    (.and (sigmaLift_fCalcMc V E hNE hM (c + 11) (b + 11) 10)
    (.and (sigmaLift_fCalcMc V E hNE hM (c + 11) (a + 11) 9)
    (.and (sigmaLift_fCalcIc V E hNE hM 10 9 8)
    (.and (sigmaLift_fCalcUc V E hNE hM (c + 11) 8 7)
    (.and (sigmaLift_fCalcMc V E hNE hM (a + 11) (c + 11) 6)
    (.and (sigmaLift_fCalcNc V E hNE hM 6 5)
    (.and (sigmaLift_fCalcIc V E hNE hM (c + 11) 5 4)
    (.and (sigmaLift_fCalcUc V E hNE hM (a + 11) 4 3)
    (.and (sigmaLift_fCalcNc V E hNE hM 3 2)
    (.and (sigmaLift_fCalcIc V E hNE hM (c + 11) 2 1)
    (.and (sigmaLift_fCalcUc V E hNE hM (a + 11) 1 0)
      (sigmaLift_exN 10 _ (fun j hj s ⟨h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, _⟩ => by
        match j with
        | 0 => exact eval_fCalcNc_nat2 V E 1 0 s h0
        | 1 => exact eval_fCalcIc_nat3 V E (c + 21) 16 1 s h1
        | 2 => exact eval_fCalcUc_nat3 V E (a + 21) 3 2 s h2
        | 3 => exact eval_fCalcIc_nat3 V E 16 4 3 s h3
        | 4 => exact eval_fCalcNc_nat2 V E 5 4 s h4
        | 5 => exact eval_fCalcUc_nat3 V E (b + 21) 6 5 s h5
        | 6 => exact eval_fCalcIc_nat3 V E (c + 21) 7 6 s h6
        | 7 => exact eval_fCalcNc_nat2 V E 8 7 s h7
        | 8 => exact eval_fCalcUc_nat3 V E (b + 21) 9 8 s h8
        | 9 => exact eval_fCalcIc_nat3 V E 17 10 9 s h9
        | _ + 10 => omega)
        (.and (sigmaLift_fCalcIc V E hNE hM 17 10 9)
        (.and (sigmaLift_fCalcUc V E hNE hM (b + 21) 9 8)
        (.and (sigmaLift_fCalcNc V E hNE hM 8 7)
        (.and (sigmaLift_fCalcIc V E hNE hM (c + 21) 7 6)
        (.and (sigmaLift_fCalcUc V E hNE hM (b + 21) 6 5)
        (.and (sigmaLift_fCalcNc V E hNE hM 5 4)
        (.and (sigmaLift_fCalcIc V E hNE hM 16 4 3)
        (.and (sigmaLift_fCalcUc V E hNE hM (a + 21) 3 2)
        (.and (sigmaLift_fCalcIc V E hNE hM (c + 21) 16 1)
        (.and (sigmaLift_fCalcNc V E hNE hM 1 0)
          (sigmaLift_fCalcIc V E hNE hM 2 0 (res + 21))))))))))))))))))))))))

private theorem sigmaLift_fCalcGateF (res : Nat) : SigmaLift V E (fCalcGateF res) :=
  sigmaLift_exN 3 _ (fun j hj s ⟨h2, h1, h0, _⟩ => by
    match j with
    | 0 => exact (eval_fNatObject E 0 s).mp h0
    | 1 => exact (eval_fNatObject E 1 s).mp h1
    | 2 => exact (eval_fNatObject E 2 s).mp h2
    | _ + 3 => omega)
    (.and (.natObj 2) (.and (.natObj 1) (.and (.natObj 0)
    (.and (.ne 0 2) (.and (.ne 0 1)
      (sigmaLift_exN 10 _ (fun j hj s ⟨h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, _⟩ => by
        match j with
        | 0 => exact eval_fCalcIc_nat3 V E 7 1 0 s h0
        | 1 => exact eval_fCalcIc_nat3 V E 4 2 1 s h1
        | 2 => exact eval_fCalcUc_nat3 V E 10 3 2 s h2
        | 3 => exact eval_fCalcGateG_nat4 V E 12 11 10 3 s h3
        | 4 => exact eval_fCalcIc_nat3 V E 6 5 4 s h4
        | 5 => exact eval_fCalcUc_nat3 V E 10 6 5 s h5
        | 6 => exact eval_fCalcMc_nat3 V E hNE hM 12 11 6 s h6
        | 7 => exact eval_fCalcIc_nat3 V E 9 8 7 s h7
        | 8 => exact eval_fCalcUc_nat3 V E 10 9 8 s h8
        | 9 => exact eval_fCalcEc_nat3 V E 12 11 9 s h9
        | _ + 10 => omega)
        (.and (sigmaLift_fCalcEc V E hNE hM 12 11 9)
        (.and (sigmaLift_fCalcUc V E hNE hM 10 9 8)
        (.and (sigmaLift_fCalcIc V E hNE hM 9 8 7)
        (.and (sigmaLift_fCalcMc V E hNE hM 12 11 6)
        (.and (sigmaLift_fCalcUc V E hNE hM 10 6 5)
        (.and (sigmaLift_fCalcIc V E hNE hM 6 5 4)
        (.and (sigmaLift_fCalcGateG V E hNE hM 12 11 10 3)
        (.and (sigmaLift_fCalcUc V E hNE hM 10 3 2)
        (.and (sigmaLift_fCalcIc V E hNE hM 4 2 1)
        (.and (sigmaLift_fCalcIc V E hNE hM 7 1 0)
          (sigmaLift_fCalcNc V E hNE hM 0 (res + 13))))))))))))))))))

private theorem sigmaLift_fCalcAxiom (x : Nat) : SigmaLift V E (fCalcAxiom x) :=
  .or (.empty x) (.or (sigmaLift_fCalcRho8 V E hNE hM x) (.or (sigmaLift_fCalcHead1 V E hNE hM x)
  (.or (sigmaLift_fCalcHead2 V E hNE hM x) (.or (sigmaLift_fCalcHead3 V E hNE hM x)
  (.or (sigmaLift_fCalcHead4 V E hNE hM x) (.or (sigmaLift_fCalcHead5 V E hNE hM x)
  (.or (sigmaLift_fCalcHead6 V E hNE hM x) (sigmaLift_fCalcGateF V E hNE hM x))))))))

private theorem sigmaLift_fArithStepBody : SigmaLift V E fArithStepBody :=
  .exNat (fun _ _ ⟨h0, _⟩ => (eval_fNatObject E 0 _).mp h0)
    (.and (.natObj 0) (.and (sigmaLift_fBeta V E 4 3 1 0)
      (.or (sigmaLift_fCalcAxiom V E hNE hM 0)
      (.or
        (sigmaLift_exN 4 _ (fun j hj s ⟨_, _, hb1, hb2, _⟩ => by
          match j with
          | 0 => exact eval_fBeta_nat4 V E 8 7 2 0 s hb2
          | 1 => exact eval_fBeta_nat4 V E 8 7 3 1 s hb1
          | 2 => exact eval_fBeta_nat3 V E 8 7 2 0 s hb2
          | 3 => exact eval_fBeta_nat3 V E 8 7 3 1 s hb1
          | _ + 4 => omega)
          (.and (.mem 3 5) (.and (.mem 2 5)
          (.and (sigmaLift_fBeta V E 8 7 3 1)
          (.and (sigmaLift_fBeta V E 8 7 2 0) (sigmaLift_fCalcIc V E hNE hM 1 4 0))))))
        (sigmaLift_exN 3 _ (fun j hj s ⟨_, h1, hb, _⟩ => by
          match j with
          | 0 => exact eval_fBeta_nat4 V E 7 6 2 0 s hb
          | 1 => exact (eval_fNatObject E 1 s).mp h1
          | 2 => exact eval_fBeta_nat3 V E 7 6 2 0 s hb
          | _ + 3 => omega)
          (.and (.mem 2 4) (.and (.natObj 1)
          (.and (sigmaLift_fBeta V E 7 6 2 0) (sigmaLift_fCalcUc V E hNE hM 1 0 3)))))))))

private theorem holdsAt_5_iff (P : IsNumPkg V E hNE hM) (v0 v1 v2 v3 v4 : Nat) (φ : Formula) (k0 k1 k2 k3 k4 : NatV V E) :
    HoldsAt V E hNE hM P [v0, v1, v2, v3, v4] φ [k0, k1, k2, k3, k4] ↔
    (hilbSysV V E hNE hM).ProvCtx
      [P.isNumV v0 k0, P.isNumV v1 k1, P.isNumV v2 k2, P.isNumV v3 k3, P.isNumV v4 k4,
       D_lblV V E hNE hM v0, D_lblV V E hNE hM v1, D_lblV V E hNE hM v2, D_lblV V E hNE hM v3, D_lblV V E hNE hM v4,
       C_emptyV V E hNE hM]
      (numV V E hNE hM (chi [v0, v1, v2, v3, v4, 10] (J_trans 5 φ))) := Iff.rfl

private theorem holdsAt_singleton (P : IsNumPkg V E hNE hM) (v : Nat) (φ : Formula) (x : NatV V E)
    (h : HoldsAt V E hNE hM P [v] φ [x]) :
    InternalProvC E (icV V E hNE hM (P.isNumV v x)
      (icV V E hNE hM (D_lblV V E hNE hM v)
        (icV V E hNE hM (C_emptyV V E hNE hM)
          (numV V E hNE hM (chi [v, 10] (J_trans 1 φ)))))).val := h

private theorem holds_deriv_step (P : IsNumPkg V E hNE hM)
    (fStep : Formula) (hfStep : Bound fStep 6)
    (hindep : ∀ {V' : Type} (E' : V' → V' → Prop) (s1 s2 : Nat → V'),
      s1 0 = s2 0 → s1 2 = s2 2 → s1 3 = s2 3 → (eval E' fStep s1 ↔ eval E' fStep s2))
    (last d c xV x'V target : NatV V E) (hsx : Succ E xV.val x'V.val)
    (hih_h : HoldsAt V E hNE hM P [18, 17, 16, 15, 14] (.all (.imp (.mem 0 4) fStep)) [last, d, c, xV, target])
    (hstep : HoldsAt V E hNE hM P [19, 18, 17, 16, 15, 14] fStep [xV, last, d, c, x'V, target]) :
    HoldsAt V E hNE hM P [18, 17, 16, 15, 14] (.all (.imp (.mem 0 4) fStep)) [last, d, c, x'V, target] := by
  let fAll : Formula := .all (.imp (.mem 0 4) fStep)
  have hfAll : Bound fAll 5 := ⟨⟨by omega, by omega⟩, hfStep⟩
  let r1 : Nat → Nat := fun t => if t = 0 then 2 else if t = 1 then 3 else if t = 2 then 4 else if t = 3 then 0 else 5
  let r2 : Nat → Nat := fun i => if i = 0 then 0 else i - 1
  let r3 : Nat → Nat := fun t => if t = 0 then 0 else if t = 1 then 1 else if t = 2 then 2 else if t = 3 then 3 else 5
  have hr0 : HoldsAt V E hNE hM P [15, 19, 18, 17, 16, 14] (rename r1 fAll) [xV, xV, last, d, c, target] :=
    holds_rename V E hNE hM P (env1 := [18, 17, 16, 15, 14]) r1 hfAll
      (fun t ht => by match t with | 0 => simp [r1] | 1 => simp [r1] | 2 => simp [r1] | 3 => simp [r1] | 4 => simp [r1] | _ + 5 => simp at ht; omega)
      (fun t ht => by match t with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => simp at ht; omega)
      (fun _ hg => by
        simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (fun _ hu => by simp at hu ⊢; rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp) hih_h
  have hb1 : Bound (rename r1 fAll) 6 :=
    bound_rename fAll 5 6 r1 hfAll (fun t ht => by match t with | 0 => simp [r1] | 1 => simp [r1] | 2 => simp [r1] | 3 => simp [r1] | 4 => simp [r1] | _ + 5 => omega)
  have hr1 : HoldsAt V E hNE hM P [19, 18, 17, 16, 14] (rename r2 (rename r1 fAll)) [xV, last, d, c, target] :=
    holds_relabel_1 V E hNE hM P (v := 15) (env := [19, 18, 17, 16, 14]) (ks := [xV, last, d, c, target]) (by omega) (by simp)
      (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega) rfl (idx := 0) (by simp) hb1 hr0
  have hb2 : Bound (rename r2 (rename r1 fAll)) 5 :=
    bound_rename (rename r1 fAll) 6 5 r2 hb1 (fun t ht => by cases t <;> simp [r2] <;> omega)
  have hprev : HoldsAt V E hNE hM P [19, 18, 17, 16, 15, 14] (rename r3 (rename r2 (rename r1 fAll))) [xV, last, d, c, x'V, target] :=
    holds_rename V E hNE hM P (env1 := [19, 18, 17, 16, 14]) r3 hb2
      (fun t ht => by match t with | 0 => simp [r3] | 1 => simp [r3] | 2 => simp [r3] | 3 => simp [r3] | 4 => simp [r3] | _ + 5 => simp at ht; omega)
      (fun t ht => by match t with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => simp at ht; omega)
      (fun _ hg => by
        simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (fun _ hu => by simp at hu ⊢; rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp) hr1
  have hb3 : Bound (rename r3 (rename r2 (rename r1 fAll))) 6 :=
    bound_rename _ 5 6 r3 hb2 (fun t ht => by match t with | 0 => simp [r3] | 1 => simp [r3] | 2 => simp [r3] | 3 => simp [r3] | 4 => simp [r3] | _ + 5 => omega)
  have hsucc : HoldsAt V E hNE hM P [19, 18, 17, 16, 15, 14] (fSucc 0 4) [xV, last, d, c, x'V, target] := by
    have hren : rename (fun t => if t = 0 then 0 else 4) (fSucc 0 1) = fSucc 0 4 := rename_fSucc _ 0 1
    rw [← hren]
    exact holds_transfer_2 V E hNE hM P (bound_fSucc 0 1 2 (by omega) (by omega)) (by simp) rfl 0 4 (by simp) (by simp)
      (holds_succ_std V E hNE hM P xV x'V hsx)
  have hsh_b : Bound (shift fAll) 6 := bound_rename fAll 5 6 Nat.succ hfAll (fun _ ht => Nat.succ_lt_succ ht)
  have hsh : HoldsAt V E hNE hM P [19, 18, 17, 16, 15, 14] (shift fAll) [xV, last, d, c, x'V, target] :=
    holds_zf3 V E hNE hM P (env := [19, 18, 17, 16, 15, 14]) (by simp) hb3 hfStep (bound_fSucc 0 4 6 (by omega) (by omega)) (ψ := shift fAll) hsh_b
      (fun _ E' _ _ s hp hst hs => by
        rw [eval_rename, eval_rename, eval_rename] at hp
        rw [eval_fSucc] at hs
        dsimp only [shift]; rw [eval_rename]
        intro i hi
        rcases (hs i).1 hi with hlt | heq
        · refine (hindep E' _ _ ?_ ?_ ?_).mp (hp i hlt) <;> rfl
        · refine (hindep E' _ _ ?_ ?_ ?_).mp hst
          · exact heq.symm
          · rfl
          · rfl)
      hprev hstep hsucc
  exact holds_elim_head V E hNE hM P (by omega) (by simp) (by simp) hfAll hsh

private theorem holds_derivAll (P : IsNumPkg V E hNE hM)
    (last d c len target : NatV V E)
    (hall : ∀ i : NatV V E, E i.val len.val →
      eval E fArithStepBody (fun t => (([i, last, d, c, len, target] : List (NatV V E)).getD t (numV V E hNE hM 0)).val)) :
    HoldsAt V E hNE hM P [18, 17, 16, 15, 14] fArithInnerAll [last, d, c, len, target] := by
  let cTarget := numV V E hNE hM (chi [18, 17, 16, 15, 14, 10] (J_trans 5 fArithInnerAll))
  let params : Nat → V := fun i =>
    if i < 8 then P.ps i
    else if i = 8 then (numV V E hNE hM 11).val
    else if i = 9 then (D_lblV V E hNE hM 11).val
    else if i = 10 then (Eq_lblV V E hNE hM 11 15).val
    else if i = 11 then (P.isNumV 18 last).val
    else if i = 12 then (P.isNumV 17 d).val
    else if i = 13 then (P.isNumV 16 c).val
    else if i = 14 then (P.isNumV 14 target).val
    else if i = 15 then (D_lblV V E hNE hM 18).val
    else if i = 16 then (D_lblV V E hNE hM 17).val
    else if i = 17 then (D_lblV V E hNE hM 16).val
    else if i = 18 then (D_lblV V E hNE hM 15).val
    else if i = 19 then (D_lblV V E hNE hM 14).val
    else if i = 20 then (C_emptyV V E hNE hM).val
    else if i = 21 then cTarget.val
    else len.val
  let body : Formula := .imp (.or (.mem 0 23) (.eq 0 23))
    (.ex (.and (fIsNumRel P.fP 2 1 10 11 12 0)
      (fProvCtx [13, 14, 15, 0, 16, 17, 18, 19, 20, 21, 22] 23)))
  have hb : Bound body 24 :=
    ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
     bound_fIsNumRel P.fP P.hfPb 2 1 10 11 12 0 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
     bound_fProvCtx [13, 14, 15, 0, 16, 17, 18, 19, 20, 21, 22] 23 25 (by simp) (by omega)⟩
  have hspec : ∀ m : NatV V E, eval E body (pushValue params m.val) ↔
      ((E m.val len.val ∨ m.val = len.val) →
        HoldsAt V E hNE hM P [18, 17, 16, 15, 14] fArithInnerAll [last, d, c, m, target]) := by
    intro m; simp only [body, eval, pushValue, params]
    rw [holdsAt_5_iff]
    refine imp_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨w, hw, hp⟩
      have hw' := (eval_fIsNumRel V E hNE hM P 15 (by omega) 2 1 10 11 12 0 (pushValue (pushValue params m.val) w) m
        (fun i hi => by rw [pushValue_2]; simp [params, hi]) rfl rfl rfl rfl).mp hw
      simp only [pushValue] at hw'
      exact (eval_fProvCtx V E hNE hM [13, 14, 15, 0, 16, 17, 18, 19, 20, 21, 22]
        [P.isNumV 18 last, P.isNumV 17 d, P.isNumV 16 c, P.isNumV 15 m, P.isNumV 14 target,
         D_lblV V E hNE hM 18, D_lblV V E hNE hM 17, D_lblV V E hNE hM 16, D_lblV V E hNE hM 15, D_lblV V E hNE hM 14,
         C_emptyV V E hNE hM] 23 _ cTarget (by simp [pushValue, hw']) rfl).mp hp
    · intro hp
      exact ⟨(P.isNumV 15 m).val,
        (eval_fIsNumRel V E hNE hM P 15 (by omega) 2 1 10 11 12 0 _ m
          (fun i hi => by rw [pushValue_2]; simp [hi]) rfl rfl rfl rfl).mpr rfl,
        (eval_fProvCtx V E hNE hM [13, 14, 15, 0, 16, 17, 18, 19, 20, 21, 22]
          [P.isNumV 18 last, P.isNumV 17 d, P.isNumV 16 c, P.isNumV 15 m, P.isNumV 14 target,
           D_lblV V E hNE hM 18, D_lblV V E hNE hM 17, D_lblV V E hNE hM 16, D_lblV V E hNE hM 15, D_lblV V E hNE hM 14,
           C_emptyV V E hNE hM] 23 _ cTarget (by simp [pushValue]) rfl).mpr hp⟩
  have hind : eval E body (pushValue params len.val) := by
    refine omega_ind V E hNE hM 23 body hb params ?_ ?_ len.val len.2
    · intro z hz
      have hzn : NatObject E z := (empty_uniq V E hNE hM hz (numV_spec V E hNE hM 0)).symm ▸ (numV V E hNE hM 0).2
      rw [hspec ⟨z, hzn⟩]; intro _
      have he3 : HoldsAt V E hNE hM P [18, 17, 16, 15, 14] (fEmpty 3) [last, d, c, ⟨z, hzn⟩, target] := by
        rw [← rename_fEmpty (fun _ => 3) 0]
        exact holds_transfer_1 V E hNE hM P (bound_fEmpty 0 1 (by omega)) (by simp) rfl 3 (by simp)
          (holds_empty_std V E hNE hM P ⟨z, hzn⟩ hz)
      exact holds_zf1 V E hNE hM P (by simp) (bound_fEmpty 3 5 (by omega)) bound_fArithInnerAll
        (fun _ E' _ _ s he i hi => False.elim ((eval_fEmpty E' 3 s).mp he i hi)) he3
    · intro x x' hx hsx hih
      have hx' : NatObject E x' := succ_nat V E hNE hM hx hsx
      let xV : NatV V E := ⟨x, hx⟩; let x'V : NatV V E := ⟨x', hx'⟩
      have hih' := (hspec xV).mp hih
      rw [hspec x'V]; intro hx'le
      have hxx' : E x x' := (hsx x).2 (Or.inr rfl)
      have hxlen : E x len.val := by
        rcases hx'le with hmem | heq
        · exact nat_mem_trans V E hNE hM len.2 hxx' hmem
        · exact heq ▸ hxx'
      have hih_h : HoldsAt V E hNE hM P [18, 17, 16, 15, 14] fArithInnerAll [last, d, c, xV, target] := hih' (Or.inl hxlen)
      have hstep : HoldsAt V E hNE hM P [19, 18, 17, 16, 15, 14] fArithStepBody [xV, last, d, c, x'V, target] := by
        refine holds_sigmaLift V E hNE hM P (sigmaLift_fArithStepBody V E hNE hM) (by simp) rfl bound_fArithStepBody ?_
        refine (eval_fArithStepBody_indep E _ _ ?_ ?_ ?_).mp (hall xV hxlen) <;> rfl
      exact holds_deriv_step V E hNE hM P fArithStepBody bound_fArithStepBody
        (fun E' => eval_fArithStepBody_indep E') last d c xV x'V target hsx hih_h hstep
  exact (hspec len).mp hind (Or.inr rfl)

omit hNE hM in
private theorem fArithProvC1Var_eq :
    fArithProvC1Var =
    .and (fNatObject 0)
      (.ex (.ex (.ex (.ex
        (.and (fNatObject 3) (.and (fNatObject 2) (.and (fNatObject 1) (.and (fNatObject 0)
        (.and (fSucc 0 3) (.and (fBeta 2 1 0 4) fArithInnerAll)))))))))) := rfl

private theorem holds_fArithProvC1Var (P : IsNumPkg V E hNE hM) (x : NatV V E) (hx : InternalProvC E x.val) :
    HoldsAt V E hNE hM P [14] fArithProvC1Var [x] := by
  have hev : eval E fArithProvC1Var (fun _ => x.val) :=
    ((internal_calc_arith_sys V E hNE hM).1 (fun _ => x.val)).mpr hx
  rw [fArithProvC1Var_eq]
  rcases hev with ⟨_, len, c, d, last, hlen_n, hc_n, hd_n, hlast_n, hsucc, hbeta, hall⟩
  let lenV : NatV V E := ⟨len, (eval_fNatObject E 3 _).mp hlen_n⟩
  let cV : NatV V E := ⟨c, (eval_fNatObject E 2 _).mp hc_n⟩
  let dV : NatV V E := ⟨d, (eval_fNatObject E 1 _).mp hd_n⟩
  let lastV : NatV V E := ⟨last, (eval_fNatObject E 0 _).mp hlast_n⟩
  let env5 : List Nat := [18, 17, 16, 15, 14]
  let ks5 : List (NatV V E) := [lastV, dV, cV, lenV, x]
  have henv5 : ∀ u, u ∈ env5 → 14 ≤ u := by simp [env5]
  have hB : Bound fArithProvC1Var 1 := provC_num_code_bridge.2.2.2.2.1
  have hBbody : Bound (.and (fNatObject 3) (.and (fNatObject 2) (.and (fNatObject 1) (.and (fNatObject 0)
      (.and (fSucc 0 3) (.and (fBeta 2 1 0 4) fArithInnerAll)))))) 5 := hB.2
  have hs5 : ∀ t, t < 5 → (ks5.getD t (numV V E hNE hM 0)).val =
      pushValue (pushValue (pushValue (pushValue (fun _ => x.val) len) c) d) last t := by
    intro t ht; match t with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  have hn3 : HoldsAt V E hNE hM P env5 (fNatObject 3) ks5 :=
    holds_sigmaLift V E hNE hM P (.natObj 3) henv5 rfl hBbody.1 ((eval_congr_bound E _ 5 _ _ hBbody.1 hs5).mpr hlen_n)
  have hn2 : HoldsAt V E hNE hM P env5 (fNatObject 2) ks5 :=
    holds_sigmaLift V E hNE hM P (.natObj 2) henv5 rfl hBbody.2.1 ((eval_congr_bound E _ 5 _ _ hBbody.2.1 hs5).mpr hc_n)
  have hn1 : HoldsAt V E hNE hM P env5 (fNatObject 1) ks5 :=
    holds_sigmaLift V E hNE hM P (.natObj 1) henv5 rfl hBbody.2.2.1 ((eval_congr_bound E _ 5 _ _ hBbody.2.2.1 hs5).mpr hd_n)
  have hn0 : HoldsAt V E hNE hM P env5 (fNatObject 0) ks5 :=
    holds_sigmaLift V E hNE hM P (.natObj 0) henv5 rfl hBbody.2.2.2.1 ((eval_congr_bound E _ 5 _ _ hBbody.2.2.2.1 hs5).mpr hlast_n)
  have hsuc : HoldsAt V E hNE hM P env5 (fSucc 0 3) ks5 :=
    holds_sigmaLift V E hNE hM P (.succ 0 3) henv5 rfl hBbody.2.2.2.2.1 ((eval_congr_bound E _ 5 _ _ hBbody.2.2.2.2.1 hs5).mpr hsucc)
  have hbet : HoldsAt V E hNE hM P env5 (fBeta 2 1 0 4) ks5 :=
    holds_sigmaLift V E hNE hM P (sigmaLift_fBeta V E 2 1 0 4) henv5 rfl hBbody.2.2.2.2.2.1 ((eval_congr_bound E _ 5 _ _ hBbody.2.2.2.2.2.1 hs5).mpr hbeta)
  have hdall : HoldsAt V E hNE hM P env5 fArithInnerAll ks5 :=
    holds_derivAll V E hNE hM P lastV dV cV lenV x (fun i hi => by
      refine (eval_fArithStepBody_indep E _ _ ?_ ?_ ?_).mpr (hall i.val hi) <;> rfl)
  have hconj := holds_and V E hNE hM P hn3 (holds_and V E hNE hM P hn2 (holds_and V E hNE hM P hn1
    (holds_and V E hNE hM P hn0 (holds_and V E hNE hM P hsuc (holds_and V E hNE hM P hbet hdall)))))
  have hex1 := holds_exI V E hNE hM P (by omega) (by simp) (by simp) hBbody hconj
  have hex2 := holds_exI V E hNE hM P (by omega) (by simp) (by simp) hBbody hex1
  have hex3 := holds_exI V E hNE hM P (by omega) (by simp) (by simp) hBbody hex2
  have hex4 := holds_exI V E hNE hM P (by omega) (by simp) (by simp) hBbody hex3
  exact holds_and V E hNE hM P (holds_natObject_std V E hNE hM P x) hex4

/-! #### Unpacking `provC_sigma1_deriv_lift` Hypotheses into `IsNumPkg` -/

private theorem D_lblV_eq (v : Nat) : D_lblV V E hNE hM v = numV V E hNE hM (chi [v, 10] (fDomE 1 0)) := rfl

private theorem numV_spec_C : Numeral E (chi [10] (fEmpty 0)) (C_emptyV V E hNE hM).val :=
  numV_spec V E hNE hM C_empty
private theorem numV_spec_D (v : Nat) : Numeral E (chi [v, 10] (fDomE 1 0)) (D_lblV V E hNE hM v).val :=
  numV_spec V E hNE hM (D_lbl v)
private theorem numV_spec_Eq (v w : Nat) : Numeral E (chi [v, w, 10] (fEqE 2 0 1)) (Eq_lblV V E hNE hM v w).val :=
  numV_spec V E hNE hM (Eq_lbl v w)
private theorem numV_spec_S (v w : Nat) : Numeral E (chi [v, w, 10] (J_trans 2 (fSucc 0 1))) (S_lblV V E hNE hM v w).val :=
  numV_spec V E hNE hM (S_lbl v w)

set_option linter.constructorNameAsVariable false in
private theorem isNumV_def_aux (n11 : V → V) (isNum : Nat → V → V)
    (hn_nat : ∀ k, NatObject E k → NatObject E (n11 k))
    (his_def : ∀ v : Nat, 14 ≤ v → ∀ k, NatObject E k →
      NatObject E (isNum v k) ∧
      ∃ v11 d11 eq11v a1 a2 n2 u2,
        Numeral E 11 v11 ∧
        Numeral E (chi [11, 10] (fDomE 1 0)) d11 ∧
        Numeral E (chi [11, v, 10] (fEqE 2 0 1)) eq11v ∧
        (∃ ne i1, CalcNc E eq11v ne ∧ CalcIc E (n11 k) ne i1 ∧ CalcNc E i1 a1) ∧
        (∃ na1 i2, CalcNc E a1 na1 ∧ CalcIc E d11 na1 i2 ∧ CalcNc E i2 a2) ∧
        CalcNc E a2 n2 ∧ CalcUc E v11 n2 u2 ∧ CalcNc E u2 (isNum v k))
    (v : Nat) (hv : 14 ≤ v) (k : NatV V E) :
    (⟨isNum v k.val, (his_def v hv k.val k.2).1⟩ : NatV V E) =
    (hilbSysV V E hNE hM).exC (numV V E hNE hM 11)
      ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM 11)
        ((hilbSysV V E hNE hM).andC ⟨n11 k.val, hn_nat k.val k.2⟩ (Eq_lblV V E hNE hM 11 v))) := by
  obtain ⟨_, v11, d11, eq11v, a1, a2, n2, u2, hv11, hd11, heq11v, ⟨ne, i1', hne, hi1', ha1⟩, ⟨na1, i2', hna1, hi2', ha2⟩, hn2, hu2, hfin⟩ :=
    his_def v hv k.val k.2
  have hv11_eq := numeral_uniq V E hNE hM 11 hv11 (numV_spec V E hNE hM 11)
  have hd11_eq : d11 = (D_lblV V E hNE hM 11).val := by
    rw [D_lblV_eq]; generalize fDomE 1 0 = φ at hd11 ⊢
    exact numeral_uniq V E hNE hM _ hd11 (numV_spec V E hNE hM _)
  have heq11v_eq := numeral_uniq V E hNE hM _ heq11v (numV_spec_Eq V E hNE hM 11 v)
  subst hv11_eq; subst hd11_eq; subst heq11v_eq
  apply Subtype.ext
  dsimp only [HilbSys.exC, HilbSys.andC, HilbSys.nc, hilbSysV]
  have hne_eq := calcNc_uniq V E hNE hM hne (ncV_spec V E hNE hM _)
  have hi1_eq := calcIc_uniq V E hNE hM (hne_eq ▸ hi1') (icV_spec V E hNE hM ⟨n11 k.val, hn_nat k.val k.2⟩ _)
  have ha1_eq := calcNc_uniq V E hNE hM (hi1_eq ▸ ha1) (ncV_spec V E hNE hM _)
  have hna1_eq := calcNc_uniq V E hNE hM (ha1_eq ▸ hna1) (ncV_spec V E hNE hM _)
  have hi2_eq := calcIc_uniq V E hNE hM (hna1_eq ▸ hi2') (icV_spec V E hNE hM (D_lblV V E hNE hM 11) _)
  have ha2_eq := calcNc_uniq V E hNE hM (hi2_eq ▸ ha2) (ncV_spec V E hNE hM _)
  have hn2_eq := calcNc_uniq V E hNE hM (ha2_eq ▸ hn2) (ncV_spec V E hNE hM _)
  have hu2_eq := calcUc_uniq V E hNE hM (hn2_eq ▸ hu2) (ucV_spec V E hNE hM (numV V E hNE hM 11) _)
  exact calcNc_uniq V E hNE hM (hu2_eq ▸ hfin) (ncV_spec V E hNE hM _)

end LiftCtx2

end SolSigma1Lift

set_option linter.constructorNameAsVariable false in
theorem solution :
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ (n11 n12 : V → V) (isNum : Nat → V → V) (fP : Formula) (ps : Nat → V),
        Bound fP 11 →
        (∀ k, PalomarZF207History.NatObject E k →
          PalomarZF207History.NatObject E (n11 k) ∧ PalomarZF207History.NatObject E (n12 k)) →
        (∀ k r11 r12, PalomarZF207History.NatObject E k →
          (eval E fP (pushValue (pushValue (pushValue ps k) r11) r12) ↔
            PalomarZF207History.NatObject E r11 ∧ PalomarZF207History.NatObject E r12 ∧
            r11 = n11 k ∧ r12 = n12 k)) →
        (∀ v : Nat, 14 ≤ v → ∀ k, PalomarZF207History.NatObject E k →
          PalomarZF207History.NatObject E (isNum v k) ∧
          ∃ v11 d11 eq11v a1 a2 n2 u2,
            PalomarZF207History.Numeral E 11 v11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.fDomE 1 0)) d11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, v, 10] (PalomarZF207ChiGate.fEqE 2 0 1)) eq11v ∧
            (∃ ne i1, PalomarZF207Internal.CalcNc E eq11v ne ∧ PalomarZF207Internal.CalcIc E (n11 k) ne i1 ∧ PalomarZF207Internal.CalcNc E i1 a1) ∧
            (∃ na1 i2, PalomarZF207Internal.CalcNc E a1 na1 ∧ PalomarZF207Internal.CalcIc E d11 na1 i2 ∧ PalomarZF207Internal.CalcNc E i2 a2) ∧
            PalomarZF207Internal.CalcNc E a2 n2 ∧ PalomarZF207Internal.CalcUc E v11 n2 u2 ∧
            PalomarZF207Internal.CalcNc E u2 (isNum v k)) →
        (∀ w v : Nat, 12 ≤ w → 14 ≤ v → w ≠ v → ∀ k, PalomarZF207History.NatObject E k →
          ∀ vw e0 u i r,
            PalomarZF207History.Numeral E w vw →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207Internal.CalcUc E vw (isNum v k) u →
            PalomarZF207Internal.CalcIc E (isNum v k) u i →
            PalomarZF207Internal.CalcIc E e0 i r →
            PalomarZF207ChiGate.InternalProvC E r) →
        (∀ v : Nat, 14 ≤ v → ∀ k, PalomarZF207History.NatObject E k →
          ∀ vv dv e0 na i1 a n2 u2 ex r,
            PalomarZF207History.Numeral E v vv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.fDomE 1 0)) dv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207Internal.CalcNc E (isNum v k) na →
            PalomarZF207Internal.CalcIc E dv na i1 →
            PalomarZF207Internal.CalcNc E i1 a →
            PalomarZF207Internal.CalcNc E a n2 →
            PalomarZF207Internal.CalcUc E vv n2 u2 →
            PalomarZF207Internal.CalcNc E u2 ex →
            PalomarZF207Internal.CalcIc E e0 ex r →
            PalomarZF207ChiGate.InternalProvC E r) →
        (∀ v w : Nat, 14 ≤ v → 14 ≤ w → v ≠ w → ∀ k, PalomarZF207History.NatObject E k →
          ∀ dv dw e0 eqvw i1 i2 i3 i4 r,
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.fDomE 1 0)) dv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [w, 10] (PalomarZF207ChiGate.fDomE 1 0)) dw →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, w, 10] (PalomarZF207ChiGate.fEqE 2 0 1)) eqvw →
            PalomarZF207Internal.CalcIc E e0 eqvw i1 →
            PalomarZF207Internal.CalcIc E dw i1 i2 →
            PalomarZF207Internal.CalcIc E dv i2 i3 →
            PalomarZF207Internal.CalcIc E (isNum w k) i3 i4 →
            PalomarZF207Internal.CalcIc E (isNum v k) i4 r →
            PalomarZF207ChiGate.InternalProvC E r) →
        (∀ v : Nat, 14 ≤ v → ∀ z, PalomarZF207History.Empty E z →
          ∀ dv e0 fz i1 i2 r,
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.fDomE 1 0)) dv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fEmpty 0))) fz →
            PalomarZF207Internal.CalcIc E e0 fz i1 →
            PalomarZF207Internal.CalcIc E dv i1 i2 →
            PalomarZF207Internal.CalcIc E (isNum v z) i2 r →
            PalomarZF207ChiGate.InternalProvC E r) →
        (∀ u v : Nat, 14 ≤ u → 14 ≤ v → u ≠ v → ∀ k k',
          PalomarZF207History.NatObject E k → PalomarZF207History.Succ E k k' →
          ∀ du dv e0 suv i1 i2 i3 i4 r,
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [u, 10] (PalomarZF207ChiGate.fDomE 1 0)) du →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.fDomE 1 0)) dv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [u, v, 10] (PalomarZF207ChiGate.J_trans 2 (PalomarZF207ChiGate.fSucc 0 1))) suv →
            PalomarZF207Internal.CalcIc E e0 suv i1 →
            PalomarZF207Internal.CalcIc E dv i1 i2 →
            PalomarZF207Internal.CalcIc E du i2 i3 →
            PalomarZF207Internal.CalcIc E (isNum v k') i3 i4 →
            PalomarZF207Internal.CalcIc E (isNum u k) i4 r →
            PalomarZF207ChiGate.InternalProvC E r) →
        ∀ x : V, PalomarZF207History.NatObject E x → PalomarZF207ChiGate.InternalProvC E x →
          ∀ d14 e0 cprov14 i1 i2 r,
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [14, 10] (PalomarZF207ChiGate.fDomE 1 0)) d14 →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [14, 10] (PalomarZF207ChiGate.J_trans 1 PalomarZF207ChiGate.fArithProvC1Var)) cprov14 →
            PalomarZF207Internal.CalcIc E e0 cprov14 i1 →
            PalomarZF207Internal.CalcIc E d14 i1 i2 →
            PalomarZF207Internal.CalcIc E (isNum 14 x) i2 r →
            PalomarZF207ChiGate.InternalProvC E r := by
  intro V E hNE hM n11 n12 isNum fP ps hfPb hn_nat hfP_iff his_def his_vac his_ex his_uniq his_zero his_succ
    x hxn hx d14 e0 cprov14 i1 i2 r hd14 he0 hcp hi1 hi2 hr
  open SolSigma1Lift in
  let isNumV : Nat → NatV V E → NatV V E := fun v k =>
    if hv : 14 ≤ v then ⟨isNum v k.val, (his_def v hv k.val k.2).1⟩ else numV V E hNE hM 0
  let P : IsNumPkg V E hNE hM := {
    n11 := n11
    n12 := n12
    fP := fP
    ps := ps
    hfPb := hfPb
    hn_nat := hn_nat
    hfP_iff := hfP_iff
    isNumV := isNumV
    isNumV_def := fun v hv k => by
      dsimp only [isNumV]; rw [dif_pos hv]
      exact isNumV_def_aux V E hNE hM n11 isNum (fun k hk => (hn_nat k hk).1) his_def v hv k
    isNumV_vac := fun w v hw hv hne k => by
      dsimp only [isNumV, HilbSys.VacUnder, HilbSys.ProvCtx, List.foldr, hilbSysV]
      rw [dif_pos hv]
      let isK : NatV V E := ⟨isNum v k.val, (his_def v hv k.val k.2).1⟩
      exact his_vac w v hw hv hne k.val k.2 _ _ _ _ _
        (numV_spec V E hNE hM w) (numV_spec_C V E hNE hM)
        (ucV_spec V E hNE hM (numV V E hNE hM w) isK)
        (icV_spec V E hNE hM isK _) (icV_spec V E hNE hM (C_emptyV V E hNE hM) _)
    isNumV_exists := fun v hv k => by
      dsimp only [isNumV, HilbSys.ProvCtx, HilbSys.exC, HilbSys.andC, HilbSys.nc, List.foldr, hilbSysV]
      rw [dif_pos hv]
      let isK : NatV V E := ⟨isNum v k.val, (his_def v hv k.val k.2).1⟩
      exact his_ex v hv k.val k.2 _ _ _ _ _ _ _ _ _ _
        (numV_spec V E hNE hM v) (numV_spec_D V E hNE hM v) (numV_spec_C V E hNE hM)
        (ncV_spec V E hNE hM isK) (icV_spec V E hNE hM (D_lblV V E hNE hM v) _) (ncV_spec V E hNE hM _)
        (ncV_spec V E hNE hM _) (ucV_spec V E hNE hM (numV V E hNE hM v) _) (ncV_spec V E hNE hM _)
        (icV_spec V E hNE hM (C_emptyV V E hNE hM) _)
    isNumV_uniq := fun v w hv hw hne k => by
      dsimp only [isNumV, HilbSys.ProvCtx, List.foldr, hilbSysV]
      rw [dif_pos hv, dif_pos hw]
      let isV : NatV V E := ⟨isNum v k.val, (his_def v hv k.val k.2).1⟩
      let isW : NatV V E := ⟨isNum w k.val, (his_def w hw k.val k.2).1⟩
      exact his_uniq v w hv hw hne k.val k.2 _ _ _ _ _ _ _ _ _
        (numV_spec_D V E hNE hM v) (numV_spec_D V E hNE hM w) (numV_spec_C V E hNE hM) (numV_spec_Eq V E hNE hM v w)
        (icV_spec V E hNE hM (C_emptyV V E hNE hM) _) (icV_spec V E hNE hM (D_lblV V E hNE hM w) _)
        (icV_spec V E hNE hM (D_lblV V E hNE hM v) _) (icV_spec V E hNE hM isW _) (icV_spec V E hNE hM isV _)
    isNumV_zero := fun v hv z hz => by
      dsimp only [isNumV, HilbSys.ProvCtx, List.foldr, hilbSysV]
      rw [dif_pos hv]
      let isZ : NatV V E := ⟨isNum v z.val, (his_def v hv z.val z.2).1⟩
      exact his_zero v hv z.val hz _ _ _ _ _ _
        (numV_spec_D V E hNE hM v) (numV_spec_C V E hNE hM) (numV_spec V E hNE hM _)
        (icV_spec V E hNE hM (C_emptyV V E hNE hM) _) (icV_spec V E hNE hM (D_lblV V E hNE hM v) _)
        (icV_spec V E hNE hM isZ _)
    isNumV_succ := fun u v hu hv hne k k' hs => by
      dsimp only [isNumV, HilbSys.ProvCtx, List.foldr, hilbSysV]
      rw [dif_pos hu, dif_pos hv]
      let isU : NatV V E := ⟨isNum u k.val, (his_def u hu k.val k.2).1⟩
      let isV : NatV V E := ⟨isNum v k'.val, (his_def v hv k'.val k'.2).1⟩
      exact his_succ u v hu hv hne k.val k'.val k.2 hs _ _ _ _ _ _ _ _ _
        (numV_spec_D V E hNE hM u) (numV_spec_D V E hNE hM v) (numV_spec_C V E hNE hM) (numV_spec_S V E hNE hM u v)
        (icV_spec V E hNE hM (C_emptyV V E hNE hM) _) (icV_spec V E hNE hM (D_lblV V E hNE hM v) _)
        (icV_spec V E hNE hM (D_lblV V E hNE hM u) _) (icV_spec V E hNE hM isV _) (icV_spec V E hNE hM isU _)
  }
  have hmain := holdsAt_singleton V E hNE hM P 14 fArithProvC1Var ⟨x, hxn⟩ (holds_fArithProvC1Var V E hNE hM P ⟨x, hxn⟩ hx)
  dsimp only [P, isNumV] at hmain
  rw [dif_pos (by omega : 14 ≤ 14)] at hmain
  generalize hc : chi [14, 10] (J_trans 1 fArithProvC1Var) = c at hcp hmain
  have hd14_eq : d14 = (D_lblV V E hNE hM 14).val := by
    rw [D_lblV_eq]
    generalize fDomE 1 0 = φ at hd14 ⊢
    exact numeral_uniq V E hNE hM _ hd14 (numV_spec V E hNE hM _)
  have he0_eq := numeral_uniq V E hNE hM _ he0 (numV_spec_C V E hNE hM)
  have hcp_eq := numeral_uniq V E hNE hM c hcp (numV_spec V E hNE hM c)
  have hi1_eq := calcIc_uniq V E hNE hM (he0_eq ▸ hcp_eq ▸ hi1) (icV_spec V E hNE hM _ _)
  have hi2_eq := calcIc_uniq V E hNE hM (hd14_eq ▸ hi1_eq ▸ hi2) (icV_spec V E hNE hM _ _)
  have hr_eq := calcIc_uniq V E hNE hM (hi2_eq ▸ hr) (icV_spec V E hNE hM ⟨isNum 14 x, (his_def 14 (by omega) x hxn).1⟩ _)
  rw [hr_eq]
  exact hmain
