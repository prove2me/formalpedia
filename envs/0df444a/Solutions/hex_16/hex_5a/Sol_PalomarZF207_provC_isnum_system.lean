-- Prove2me | solution 1 for PalomarZF207.provC_isnum_system
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-30T02:39:08.55657+00:00
-- url     : https://prove2.me/submissions/7bfe5172-c46a-490a-8180-776fd601517b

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

namespace SolSigma1Final

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Compact `HilbSys`, Formula Builders, and Wrappers over `provC_num_code_bridge` -/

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
  uc_elim_prov : ∀ v {a}, prov (uc v a) → prov a

namespace HilbSys
section Ops
variable {α : Type} (S : HilbSys α)

def nc (b : α) : α := S.ic b S.one
def andC (a b : α) : α := S.nc (S.ic a (S.nc b))
def orC (a b : α) : α := S.ic (S.nc a) b
def iffC (a b : α) : α := S.andC (S.ic a b) (S.ic b a)
def exC (v b : α) : α := S.nc (S.uc v (S.nc b))
def Vac (v a : α) : Prop := S.prov (S.ic a (S.uc v a))
abbrev ProvCtx (Γ : List α) (a : α) : Prop := S.prov (Γ.foldr S.ic a)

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

theorem ctx_with {Γ : List α} {c : α} (f : (∀ {a}, a ∈ Γ → S.ProvCtx Γ a) → S.ProvCtx Γ c) : S.ProvCtx Γ c :=
  f (fun h => S.ctx_mem h)

theorem ctx_cut_list {Δ Γ : List α} {c : α} (h : S.ProvCtx Δ c) (hΔ : ∀ d, d ∈ Δ → S.ProvCtx Γ d) : S.ProvCtx Γ c := by
  induction Δ generalizing c with
  | nil => exact S.ctx_lift h
  | cons d ds ih => exact S.ctx_impE (ih (S.ctx_impI h) (fun x hx => hΔ x (List.mem_cons_of_mem _ hx))) (hΔ d List.mem_cons_self)

theorem ctx_apply2 {Γ : List α} {a1 a2 c : α} (h : S.ProvCtx [a1, a2] c)
    (h1 : S.ProvCtx Γ a1) (h2 : S.ProvCtx Γ a2) : S.ProvCtx Γ c :=
  S.ctx_cut_list h (fun d hd => by
    cases hd with | head => exact h1 | tail _ hd => cases hd with | head => exact h2 | tail _ hd => cases hd)

theorem ctx_apply3 {Γ : List α} {a1 a2 a3 c : α} (h : S.ProvCtx [a1, a2, a3] c)
    (h1 : S.ProvCtx Γ a1) (h2 : S.ProvCtx Γ a2) (h3 : S.ProvCtx Γ a3) : S.ProvCtx Γ c :=
  S.ctx_cut_list h (fun d hd => by
    cases hd with | head => exact h1 | tail _ hd => cases hd with | head => exact h2 | tail _ hd =>
    cases hd with | head => exact h3 | tail _ hd => cases hd)

theorem ctx_apply4 {Γ : List α} {a1 a2 a3 a4 c : α} (h : S.ProvCtx [a1, a2, a3, a4] c)
    (h1 : S.ProvCtx Γ a1) (h2 : S.ProvCtx Γ a2) (h3 : S.ProvCtx Γ a3) (h4 : S.ProvCtx Γ a4) : S.ProvCtx Γ c :=
  S.ctx_cut_list h (fun d hd => by
    cases hd with | head => exact h1 | tail _ hd => cases hd with | head => exact h2 | tail _ hd =>
    cases hd with | head => exact h3 | tail _ hd => cases hd with | head => exact h4 | tail _ hd => cases hd)

theorem ctx_apply5 {Γ : List α} {a1 a2 a3 a4 a5 c : α} (h : S.ProvCtx [a1, a2, a3, a4, a5] c)
    (h1 : S.ProvCtx Γ a1) (h2 : S.ProvCtx Γ a2) (h3 : S.ProvCtx Γ a3) (h4 : S.ProvCtx Γ a4) (h5 : S.ProvCtx Γ a5) : S.ProvCtx Γ c :=
  S.ctx_cut_list h (fun d hd => by
    cases hd with | head => exact h1 | tail _ hd => cases hd with | head => exact h2 | tail _ hd =>
    cases hd with | head => exact h3 | tail _ hd => cases hd with | head => exact h4 | tail _ hd =>
    cases hd with | head => exact h5 | tail _ hd => cases hd)

theorem ctx_apply6 {Γ : List α} {a1 a2 a3 a4 a5 a6 c : α} (h : S.ProvCtx [a1, a2, a3, a4, a5, a6] c)
    (h1 : S.ProvCtx Γ a1) (h2 : S.ProvCtx Γ a2) (h3 : S.ProvCtx Γ a3) (h4 : S.ProvCtx Γ a4) (h5 : S.ProvCtx Γ a5) (h6 : S.ProvCtx Γ a6) : S.ProvCtx Γ c :=
  S.ctx_cut_list h (fun d hd => by
    cases hd with | head => exact h1 | tail _ hd => cases hd with | head => exact h2 | tail _ hd =>
    cases hd with | head => exact h3 | tail _ hd => cases hd with | head => exact h4 | tail _ hd =>
    cases hd with | head => exact h5 | tail _ hd => cases hd with | head => exact h6 | tail _ hd => cases hd)

theorem ctx_apply7 {Γ : List α} {a1 a2 a3 a4 a5 a6 a7 c : α} (h : S.ProvCtx [a1, a2, a3, a4, a5, a6, a7] c)
    (h1 : S.ProvCtx Γ a1) (h2 : S.ProvCtx Γ a2) (h3 : S.ProvCtx Γ a3) (h4 : S.ProvCtx Γ a4) (h5 : S.ProvCtx Γ a5) (h6 : S.ProvCtx Γ a6) (h7 : S.ProvCtx Γ a7) : S.ProvCtx Γ c :=
  S.ctx_cut_list h (fun d hd => by
    cases hd with | head => exact h1 | tail _ hd => cases hd with | head => exact h2 | tail _ hd =>
    cases hd with | head => exact h3 | tail _ hd => cases hd with | head => exact h4 | tail _ hd =>
    cases hd with | head => exact h5 | tail _ hd => cases hd with | head => exact h6 | tail _ hd =>
    cases hd with | head => exact h7 | tail _ hd => cases hd)

theorem ctx_apply8 {Γ : List α} {a1 a2 a3 a4 a5 a6 a7 a8 c : α} (h : S.ProvCtx [a1, a2, a3, a4, a5, a6, a7, a8] c)
    (h1 : S.ProvCtx Γ a1) (h2 : S.ProvCtx Γ a2) (h3 : S.ProvCtx Γ a3) (h4 : S.ProvCtx Γ a4) (h5 : S.ProvCtx Γ a5) (h6 : S.ProvCtx Γ a6) (h7 : S.ProvCtx Γ a7) (h8 : S.ProvCtx Γ a8) : S.ProvCtx Γ c :=
  S.ctx_cut_list h (fun d hd => by
    cases hd with | head => exact h1 | tail _ hd => cases hd with | head => exact h2 | tail _ hd =>
    cases hd with | head => exact h3 | tail _ hd => cases hd with | head => exact h4 | tail _ hd =>
    cases hd with | head => exact h5 | tail _ hd => cases hd with | head => exact h6 | tail _ hd =>
    cases hd with | head => exact h7 | tail _ hd => cases hd with | head => exact h8 | tail _ hd => cases hd)

theorem ctx_impE_head2 {Γ : List α} {a b c : α} (h : S.ProvCtx Γ (S.ic a (S.ic b c))) : S.ProvCtx (a :: b :: Γ) c :=
  S.ctx_wk (fun x hx => by
    cases hx with
    | head => exact List.mem_cons_of_mem _ List.mem_cons_self
    | tail _ h' =>
      cases h' with
      | head => exact List.mem_cons_self
      | tail _ h'' => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''))
    (S.ctx_impE_head (S.ctx_impE_head h))

theorem ctx_impE_head3 {Γ : List α} {a b c d : α} (h : S.ProvCtx Γ (S.ic a (S.ic b (S.ic c d)))) : S.ProvCtx (a :: b :: c :: Γ) d :=
  S.ctx_wk (fun x hx => by
    cases hx with
    | head => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | tail _ h' =>
      cases h' with
      | head => exact List.mem_cons_self
      | tail _ h'' =>
        cases h'' with
        | head => exact List.mem_cons_of_mem _ List.mem_cons_self
        | tail _ h''' => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''')))
    (S.ctx_impE_head (S.ctx_impE_head2 h))

theorem ctx_efq {Γ : List α} {a : α} (h : S.ProvCtx Γ S.one) : S.ProvCtx Γ a := S.ctx_impE (S.ctx_lift (S.pc_efq a)) h
theorem ctx_byContra {Γ : List α} {a : α} (h : S.ProvCtx (S.nc a :: Γ) S.one) : S.ProvCtx Γ a :=
  S.ctx_impE (S.ctx_lift (S.pc_Peirce a S.one)) (S.ctx_impI (S.ctx_efq h))
theorem ctx_notI {Γ : List α} {a : α} (h : S.ProvCtx (a :: Γ) S.one) : S.ProvCtx Γ (S.nc a) := S.ctx_impI h
theorem ctx_notE {Γ : List α} {a : α} (hn : S.ProvCtx Γ (S.nc a)) (ha : S.ProvCtx Γ a) : S.ProvCtx Γ S.one := S.ctx_impE hn ha
theorem ctx_dne {Γ : List α} {a : α} (h : S.ProvCtx Γ (S.nc (S.nc a))) : S.ProvCtx Γ a :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h) (S.ctx_mem List.mem_cons_self))
theorem ctx_andI {Γ : List α} {a b : α} (ha : S.ProvCtx Γ a) (hb : S.ProvCtx Γ b) : S.ProvCtx Γ (S.andC a b) :=
  S.ctx_notI (S.ctx_notE (S.ctx_impE (S.ctx_mem List.mem_cons_self) (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) ha))
    (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hb))
theorem ctx_andE1 {Γ : List α} {a b : α} (h : S.ProvCtx Γ (S.andC a b)) : S.ProvCtx Γ a :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h)
    (S.ctx_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_mem List.mem_cons_self)))))
theorem ctx_andE2 {Γ : List α} {a b : α} (h : S.ProvCtx Γ (S.andC a b)) : S.ProvCtx Γ b :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h)
    (S.ctx_impI (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))))
theorem ctx_orE {Γ : List α} {a b c : α}
    (hor : S.ProvCtx Γ (S.orC a b)) (ha : S.ProvCtx (a :: Γ) c) (hb : S.ProvCtx (b :: Γ) c) : S.ProvCtx Γ c := by
  apply S.ctx_byContra
  have hna : S.ProvCtx (S.nc c :: Γ) (S.nc a) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) ha))
  have hnb : S.ProvCtx (S.nc c :: Γ) (S.nc b) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hb))
  exact S.ctx_notE hnb (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hor) hna)
theorem pc_impI {a b : α} (h : S.ProvCtx [a] b) : S.prov (S.ic a b) := h
theorem uc_imp (v : α) {a b : α} (h : S.prov (S.ic a b)) : S.prov (S.ic (S.uc v a) (S.uc v b)) :=
  S.mp (S.mp (S.pc_Swap _ _ _) (S.ax_h6 b v a)) (S.gen v h)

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

def VacUnder (E0 v a : α) : Prop := S.ProvCtx [E0] (S.ic a (S.uc v a))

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

theorem vacUnder_ic {E0 v a b : α} (hE0 : S.Vac v E0) (ha : S.VacUnder E0 v a) (hb : S.VacUnder E0 v b) :
    S.VacUnder E0 v (S.ic a b) := by
  have hna := S.vacUnder_neg hE0 ha
  apply S.ctx_impI
  have hcase : S.ProvCtx [S.ic a b, E0] (S.orC (S.nc a) b) :=
    S.ctx_impI (S.ctx_impE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_dne (S.ctx_mem List.mem_cons_self)))
  refine S.ctx_orE hcase ?_ ?_
  · have h1 : S.ProvCtx [S.nc a, S.ic a b, E0] (S.uc v (S.nc a)) :=
      S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hna) (S.ctx_mem List.mem_cons_self)
    have h2 : S.prov (S.ic (S.nc a) (S.ic a b)) :=
      S.pc_impI (S.ctx_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_mem List.mem_cons_self))))
    exact S.ctx_impE (S.ctx_lift (S.uc_imp v h2)) h1
  · have h1 : S.ProvCtx [b, S.ic a b, E0] (S.uc v b) :=
      S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hb) (S.ctx_mem List.mem_cons_self)
    exact S.ctx_impE (S.ctx_lift (S.uc_imp v (S.pc_K b a))) h1

theorem vacUnder_and {E0 v a b : α} (hE0 : S.Vac v E0) (ha : S.VacUnder E0 v a) (hb : S.VacUnder E0 v b) :
    S.VacUnder E0 v (S.andC a b) := S.vacUnder_neg hE0 (S.vacUnder_ic hE0 ha (S.vacUnder_neg hE0 hb))

theorem vacUnder_uc {E0 v w a : α} (hE0 : S.Vac w E0) (ha : S.VacUnder E0 v a) : S.VacUnder E0 v (S.uc w a) := by
  have h1 : S.ProvCtx [E0] (S.ic (S.uc w a) (S.uc w (S.uc v a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.uc v a) w a)))
      (S.uc_gen_ctx w (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) ha)
  exact S.ctx_impI (S.ctx_impE (S.ctx_lift (S.ax_h2 a w v))
    (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h1) (S.ctx_mem List.mem_cons_self)))

theorem vacUnder_ex {E0 v w a : α} (hE0v : S.Vac v E0) (hE0w : S.Vac w E0) (ha : S.VacUnder E0 v a) :
    S.VacUnder E0 v (S.exC w a) := S.vacUnder_neg hE0v (S.vacUnder_uc hE0w (S.vacUnder_neg hE0v ha))

theorem vacUnder_of_iff {E0 v a b : α} (hE0 : S.Vac v E0)
    (h1 : S.ProvCtx [E0] (S.ic a b)) (h2 : S.ProvCtx [E0] (S.ic b a)) (ha : S.VacUnder E0 v a) :
    S.VacUnder E0 v b := by
  have huc : S.ProvCtx [E0] (S.ic (S.uc v a) (S.uc v b)) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 b v a)))
      (S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) h1)
  exact S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) huc)
    (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) ha)
      (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2) (S.ctx_mem List.mem_cons_self))))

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

theorem ex_elim_head_under {E0 v : α} (hE0 : S.Vac v E0) {Γ : List α} {a c : α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (hvacC : S.VacUnder E0 v c)
    (hbody : S.ProvCtx (a :: (Γ ++ [E0])) c) :
    S.ProvCtx (S.exC v a :: (Γ ++ [E0])) c := by
  apply S.ctx_byContra
  have hna : S.ProvCtx ((S.nc c :: Γ) ++ [E0]) (S.nc a) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hbody))
  have huc : S.ProvCtx ((S.nc c :: Γ) ++ [E0]) (S.uc v (S.nc a)) :=
    S.uc_gen_under hE0 (fun x hx => by cases hx with | head => exact S.vacUnder_neg hE0 hvacC | tail _ h => exact hvac x h) hna
  exact S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) huc)

theorem ex_imp_under {E0 v : α} (hE0 : S.Vac v E0) {Γ : List α} {a b : α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (h : S.ProvCtx (a :: (Γ ++ [E0])) b) :
    S.ProvCtx (Γ ++ [E0]) (S.ic (S.exC v a) (S.exC v b)) := by
  apply S.ctx_impI; apply S.ctx_notI
  have hnb_imp : S.ProvCtx (Γ ++ [E0]) (S.ic (S.nc b) (S.nc a)) :=
    S.ctx_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h' => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')) h)))
  have huc_imp : S.ProvCtx (Γ ++ [E0]) (S.ic (S.uc v (S.nc b)) (S.uc v (S.nc a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.nc a) v (S.nc b))))
      (S.uc_gen_under hE0 hvac hnb_imp)
  exact S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) huc_imp) (S.ctx_mem List.mem_cons_self))

end Ops
end HilbSys

/-! #### General `Bound` & `eval` Helpers and Formula Builders for `omega_ind` -/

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
private theorem eval_fCalcMc {V : Type} (E : V → V → Prop) (a b r : Nat) (s : Nat → V) : eval E (fCalcMc a b r) s ↔ CalcMc E (s a) (s b) (s r) := by
  simp only [fCalcMc, eval, eval_fCalcIc, eval_fSucc, pushValue, CalcMc]
private theorem eval_fCalcUc {V : Type} (E : V → V → Prop) (a b r : Nat) (s : Nat → V) : eval E (fCalcUc a b r) s ↔ CalcUc E (s a) (s b) (s r) := by
  simp only [fCalcUc, eval, eval_fCantor, eval_fNum, eval_fMul, eval_fAdd, pushValue, CalcUc]
private theorem eval_fCalcEc {V : Type} (E : V → V → Prop) (a b r : Nat) (s : Nat → V) : eval E (fCalcEc a b r) s ↔ CalcEc E (s a) (s b) (s r) := by
  simp only [fCalcEc, eval, eval_fCantor, eval_fNum, eval_fMul, eval_fAdd, pushValue, CalcEc]
private theorem eval_fCalcNc {V : Type} (E : V → V → Prop) (a r : Nat) (s : Nat → V) : eval E (fCalcNc a r) s ↔ CalcNc E (s a) (s r) := by
  simp only [fCalcNc, eval, eval_fNum, eval_fCalcIc, pushValue, CalcNc]

private theorem bound_fEmpty (a n : Nat) (ha : a < n) : Bound (fEmpty a) n := by simp [fEmpty, fNot, Bound]; omega
private theorem bound_fSucc (a b n : Nat) (ha : a < n) (hb : b < n) : Bound (fSucc a b) n := by simp [fSucc, fIff, Bound]; omega
private theorem bound_fAt (f x y n : Nat) (hf : f < n) (hx : x < n) (hy : y < n) : Bound (fAt f x y) n := by simp [fAt, fOrderedPair, fPair, fIff, Bound]; omega
private theorem bound_fFunctionOn (f d n : Nat) (hf : f < n) (hd : d < n) : Bound (fFunctionOn f d) n := by simp [fFunctionOn, fAt, fOrderedPair, fPair, fIff, Bound]; omega
private theorem bound_fNatObject (x n : Nat) (hx : x < n) : Bound (fNatObject x) n := by simp [fNatObject, fOmega, fInductive, fEmpty, fSucc, fIff, fNot, Bound]; omega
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
private theorem bound_fCalcMc (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcMc a b r) n :=
  ⟨bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fSucc _ _ _ (by omega) (by omega)⟩
private theorem bound_fCalcUc (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcUc a b r) n :=
  ⟨bound_fCantor _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 4 2 _ (by omega),
   bound_fMul _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 2 0 _ (by omega),
   bound_fAdd _ _ _ _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcEc (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcEc a b r) n :=
  ⟨bound_fCantor _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 4 2 _ (by omega),
   bound_fMul _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 3 0 _ (by omega),
   bound_fAdd _ _ _ _ (by omega) (by omega) (by omega)⟩
private theorem bound_fCalcNc (a r n : Nat) (ha : a < n) (hr : r < n) : Bound (fCalcNc a r) n :=
  ⟨bound_fNum_local 1 0 _ (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩

private def fProv (a : Nat) : Formula := rename (fun _ => a) fArithProvC1Var
private def fCalcAndC (a b r : Nat) : Formula := .ex (.ex (.and (fCalcNc (b + 2) 1) (.and (fCalcIc (a + 2) 1 0) (fCalcNc 0 (r + 2)))))
private def fCalcIffC (a b r : Nat) : Formula := .ex (.ex (.and (fCalcIc (a + 2) (b + 2) 1) (.and (fCalcIc (b + 2) (a + 2) 0) (fCalcAndC 1 0 (r + 2)))))
private def fCalcExC (v b r : Nat) : Formula := .ex (.ex (.and (fCalcNc (b + 2) 1) (.and (fCalcUc (v + 2) 1 0) (fCalcNc 0 (r + 2)))))
private def fFoldIcAux (d : Nat) : List Nat → Nat → Nat → Formula
  | [], a, r => .eq (a + d) r
  | g :: gs, a, r => .ex (.and (fFoldIcAux (d + 1) gs a 0) (fCalcIc (g + d + 1) 0 (r + 1)))
private def fProvCtx (Γ : List Nat) (a : Nat) : Formula := .ex (.and (fFoldIcAux 1 Γ a 0) (fProv 0))
private def fVacUnder (e0 v a : Nat) : Formula := .ex (.ex (.and (fCalcUc (v + 2) (a + 2) 1) (.and (fCalcIc (a + 2) 1 0) (fProvCtx [e0 + 2] 0))))

private theorem bound_fProv (a n : Nat) (ha : a < n) : Bound (fProv a) n :=
  bound_rename fArithProvC1Var 1 n (fun _ => a) provC_num_code_bridge.2.2.2.2.1 (fun _ _ => ha)
private theorem bound_fCalcAndC (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcAndC a b r) n :=
  ⟨bound_fCalcNc _ _ _ (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcNc _ _ _ (by omega) (by omega)⟩
private theorem bound_fCalcIffC (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcIffC a b r) n :=
  ⟨bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcAndC _ _ _ _ (by omega) (by omega) (by omega)⟩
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
private theorem bound_fVacUnder (e0 v a n : Nat) (he0 : e0 < n) (hv : v < n) (ha : a < n) : Bound (fVacUnder e0 v a) n :=
  ⟨bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fProvCtx [e0 + 2] 0 (n + 2) (fun g hg => by cases hg with | head => omega | tail _ h => cases h) (by omega)⟩

private def C_empty : Nat := chi [10] (fEmpty 0)
private def D_lbl (v : Nat) : Nat := chi [v, 10] (fDomE 1 0)
private def Eq_lbl (v w : Nat) : Nat := chi [v, w, 10] (fEqE 2 0 1)
private def S_lbl (v w : Nat) : Nat := chi [v, w, 10] (J_trans 2 (fSucc 0 1))
private def C_prov : Nat := chi [11, 10] (J_trans 1 fArithProvC1Var)

private theorem D_lbl_def (v : Nat) : D_lbl v = chi [v, 10] (fDomE 1 0) := rfl
private theorem Eq_lbl_def (v w : Nat) : Eq_lbl v w = chi [v, w, 10] (fEqE 2 0 1) := rfl
private theorem S_lbl_def (v w : Nat) : S_lbl v w = chi [v, w, 10] (J_trans 2 (fSucc 0 1)) := rfl
private theorem C_empty_def : C_empty = chi [10] (fEmpty 0) := rfl

private theorem bound_fDomE (e x n : Nat) (he : e < n) (hx : x < n) : Bound (fDomE e x) n := by
  simp [fDomE, fIsTransE, fMemE, fTag, fSing, fIff, fNot, Bound]; omega
private theorem bound_fEqE (e a b n : Nat) (he : e < n) (ha : a < n) (hb : b < n) : Bound (fEqE e a b) n := by
  simp [fEqE, fIsBisim, fInRelE, fOPE, fPairE, fMemE, fTag, fSing, fIff, Bound]; omega

private theorem chi_J_trans_eq (v w : Nat) : chi [v, w, 10] (J_trans 2 (.eq 0 1)) = Eq_lbl v w := rfl
private theorem chi_J_trans_eq_swap (v w : Nat) : chi [v, w, 10] (J_trans 2 (.eq 1 0)) = Eq_lbl w v := by
  let r : Nat → Nat := fun i => if i = 0 then 1 else if i = 1 then 0 else 2
  have hren : rename r (fEqE 2 0 1) = fEqE 2 1 0 := by
    have := provC_num_code_bridge.2.2.1 (.eq 0 1) r 2; simpa [J_trans, rename, r] using this
  change chi [v, w, 10] (fEqE 2 1 0) = chi [w, v, 10] (fEqE 2 0 1)
  rw [← hren]
  exact provC_num_code_bridge.2.1 (fEqE 2 0 1) [w, v, 10] [v, w, 10] r
    (bound_fEqE 2 0 1 3 (by omega) (by omega) (by omega))
    (fun i hi => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => simp at hi; omega)
    (fun i hi => by match i with | 0 => simp [r] | 1 => simp [r] | 2 => simp [r] | _ + 3 => simp at hi; omega)

private theorem chi_J_trans_pair (φ : Formula) (hφ : Bound φ 2) (env : List Nat) (a b : Nat)
    (ha : a < env.length) (hb : b < env.length) :
    chi (env ++ [10]) (J_trans env.length (rename (fun i => if i = 0 then a else b) φ)) =
    chi [env.getD a 0, env.getD b 0, 10] (J_trans 2 φ) := by
  let r : Nat → Nat := fun i => if i = 0 then a else if i = 1 then b else env.length
  have hren : rename r (J_trans 2 φ) = J_trans env.length (rename (fun i => if i = 0 then a else b) φ) := by
    rw [provC_num_code_bridge.2.2.1 φ r 2]
    simp only [r, if_neg (by omega : (2 : Nat) ≠ 0), if_neg (by omega : (2 : Nat) ≠ 1)]
    congr 1
    have hcongr : ∀ (f : Formula) (n : Nat) (σ τ : Nat → Nat), Bound f n → (∀ i, i < n → σ i = τ i) → rename σ f = rename τ f := by
      intro f
      induction f with
      | bot => intro _ _ _ _ _; rfl
      | mem i j => intro n σ τ ⟨hi, hj⟩ h; simp [rename, h i hi, h j hj]
      | eq i j => intro n σ τ ⟨hi, hj⟩ h; simp [rename, h i hi, h j hj]
      | and x y ihx ihy => intro n σ τ ⟨hx, hy⟩ h; simp [rename, ihx n σ τ hx h, ihy n σ τ hy h]
      | or x y ihx ihy => intro n σ τ ⟨hx, hy⟩ h; simp [rename, ihx n σ τ hx h, ihy n σ τ hy h]
      | imp x y ihx ihy => intro n σ τ ⟨hx, hy⟩ h; simp [rename, ihx n σ τ hx h, ihy n σ τ hy h]
      | all x ihx => intro n σ τ hx h; simp only [rename]; congr 1; exact ihx (n + 1) _ _ hx (fun i hi => by cases i with | zero => rfl | succ k => simp [lift, h k (Nat.lt_of_succ_lt_succ hi)])
      | ex x ihx => intro n σ τ hx h; simp only [rename]; congr 1; exact ihx (n + 1) _ _ hx (fun i hi => by cases i with | zero => rfl | succ k => simp [lift, h k (Nat.lt_of_succ_lt_succ hi)])
    exact hcongr φ 2 r _ hφ (fun i hi => by match i with | 0 => rfl | 1 => rfl | _ + 2 => omega)
  rw [← hren]
  exact provC_num_code_bridge.2.1 (J_trans 2 φ) [env.getD a 0, env.getD b 0, 10] (env ++ [10]) r
    (provC_num_code_bridge.2.2.2.1 φ 2 3 (bound_mono φ hφ (by omega)) (by omega))
    (fun i hi => by
      match i with
      | 0 => simp [r, List.getD_eq_getElem?_getD, List.getElem?_append_left ha]
      | 1 => simp [r, List.getD_eq_getElem?_getD, List.getElem?_append_left hb]
      | 2 => simp [r, List.getD_eq_getElem?_getD]
      | _ + 3 => simp at hi; omega)
    (fun i hi => by
      match i with
      | 0 => simp [r]; omega
      | 1 => simp [r]; omega
      | 2 => simp [r]
      | _ + 3 => simp at hi; omega)

private theorem firstFreshAux_exact (fuel cur v : Nat) (used : List Nat)
    (hcur : cur ≤ v) (hfuel : v - cur < fuel)
    (hbelow : ∀ c, cur ≤ c → c < v → c ∈ used) (hnot : v ∉ used) :
    firstFreshAux fuel cur used = v := by
  induction fuel generalizing cur with
  | zero => omega
  | succ k ih =>
    unfold firstFreshAux
    by_cases hlt : cur < v
    · have hmem : used.contains cur = true := List.contains_iff_mem.mpr (hbelow cur (Nat.le_refl _) hlt)
      rw [hmem, if_pos rfl]
      exact ih (cur + 1) (by omega) (by omega) (fun c h1 h2 => hbelow c (by omega) h2)
    · have heq : cur = v := by omega
      subst heq
      have hnotc : used.contains cur = false := by
        cases hc : used.contains cur with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc) hnot
      rw [hnotc]; rfl

private theorem len_ge_of_subset_range (lo n : Nat) (L : List Nat)
    (h : ∀ c, lo ≤ c → c < lo + n → c ∈ L) : n ≤ L.length := by
  induction n generalizing lo L with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hmem : lo ∈ L := h lo (Nat.le_refl _) (by omega)
    let L' := L.filter (· != lo)
    have hlt : L'.length < L.length := by
      have aux : ∀ l : List Nat, lo ∈ l → (l.filter (· != lo)).length < l.length := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons a as iha =>
          by_cases ha : a = lo
          · subst ha; simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            exact Nat.lt_succ_of_le (List.length_filter_le _ _)
          · cases hl with
            | head => exact absurd rfl ha
            | tail _ htl =>
              have hb : (a != lo) = true := bne_iff_ne.mpr ha
              simp only [List.filter_cons, hb, ↓reduceIte, List.length_cons]
              exact Nat.succ_lt_succ (iha htl)
      exact aux L hmem
    have hrec := ih (lo + 1) L' (fun c hc1 hc2 => by
      simp only [L', List.mem_filter, bne_iff_ne]
      exact ⟨h c (by omega) (by omega), by omega⟩)
    omega

private theorem firstFresh_exact (used : List Nat) (v : Nat)
    (hv : 10 ≤ v) (hbelow : ∀ c, 10 ≤ c → c < v → c ∈ used) (hnot : v ∉ used) :
    firstFresh used = v := by
  have hlen : v - 10 ≤ used.length := len_ge_of_subset_range 10 (v - 10) used (fun c h1 h2 => hbelow c h1 (by omega))
  exact firstFreshAux_exact (used.length + 1) 10 v used hv (by omega) hbelow hnot

private def eqOn : List Nat → Formula
  | [] => .imp .bot .bot
  | i :: is => .and (.eq i i) (eqOn is)

private theorem bound_eqOn (L : List Nat) (n : Nat) (h : ∀ i, i ∈ L → i < n) : Bound (eqOn L) n := by
  induction L with
  | nil => exact ⟨trivial, trivial⟩
  | cons a as ih => exact ⟨⟨h a List.mem_cons_self, h a List.mem_cons_self⟩, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))⟩

private theorem eval_eqOn {V' : Type} (E' : V' → V' → Prop) (L : List Nat) (s : Nat → V') : eval E' (eqOn L) s := by
  induction L with | nil => exact id | cons a as ih => exact ⟨rfl, ih⟩

private theorem freeIn_fDomE_e (e x : Nat) : freeIn e (fDomE e x) = true := by
  simp [fDomE, fIsTransE, fMemE, fTag, fSing, fIff, fNot, freeIn]
private theorem freeIn_fEqE_a (e a b : Nat) : freeIn a (fEqE e a b) = true := by
  simp [fEqE, fIsBisim, fInRelE, fOPE, fPairE, fMemE, fTag, fSing, fIff, freeIn]
private theorem freeIn_J_trans_eqOn (e : Nat) (L : List Nat) (i : Nat) (hi : i ∈ L) :
    freeIn i (J_trans e (eqOn L)) = true := by
  induction L with
  | nil => cases hi
  | cons a as ih =>
    cases hi with
    | head => simp only [eqOn, J_trans, freeIn, Bool.or_eq_true]; exact Or.inl (freeIn_fEqE_a e i i)
    | tail _ htl => simp only [eqOn, J_trans, freeIn, Bool.or_eq_true]; exact Or.inr (ih htl)

private theorem freeIn_rename_mono : ∀ (g : Formula) (r : Nat → Nat) (k : Nat),
    freeIn k g = true → freeIn (r k) (rename r g) = true
  | .bot, _, _, h => by simp [freeIn] at h
  | .mem x y, r, k, h => by simp only [rename, freeIn, Bool.or_eq_true, beq_iff_eq] at h ⊢; rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
  | .eq x y, r, k, h => by simp only [rename, freeIn, Bool.or_eq_true, beq_iff_eq] at h ⊢; rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
  | .and x y, r, k, h => by simp only [rename, freeIn, Bool.or_eq_true] at h ⊢; rcases h with h | h; exact Or.inl (freeIn_rename_mono x r k h); exact Or.inr (freeIn_rename_mono y r k h)
  | .or x y, r, k, h => by simp only [rename, freeIn, Bool.or_eq_true] at h ⊢; rcases h with h | h; exact Or.inl (freeIn_rename_mono x r k h); exact Or.inr (freeIn_rename_mono y r k h)
  | .imp x y, r, k, h => by simp only [rename, freeIn, Bool.or_eq_true] at h ⊢; rcases h with h | h; exact Or.inl (freeIn_rename_mono x r k h); exact Or.inr (freeIn_rename_mono y r k h)
  | .all x, r, k, h => freeIn_rename_mono x (lift r) (k + 1) h
  | .ex x, r, k, h => freeIn_rename_mono x (lift r) (k + 1) h

private theorem chi_fDomE_head (v : Nat) (suf : List Nat) :
    chi (v :: suf ++ [10]) (fDomE (suf.length + 1) 0) = D_lbl v := by
  let r : Nat → Nat := fun i => if i = 0 then 0 else suf.length + 1
  have hren : rename r (fDomE 1 0) = fDomE (suf.length + 1) 0 := by
    simp [fDomE, fIsTransE, fMemE, fTag, fSing, fIff, fNot, rename, lift, r]
  rw [← hren]
  exact provC_num_code_bridge.2.1 (fDomE 1 0) [v, 10] (v :: suf ++ [10]) r
    (bound_fDomE 1 0 2 (by omega) (by omega))
    (fun i hi => by
      match i with
      | 0 => rfl
      | 1 => simp [r, List.getD_eq_getElem?_getD]
      | _ + 2 => simp at hi; omega)
    (fun i hi => by
      match i with
      | 0 => simp [r]
      | 1 => simp [r]
      | _ + 2 => simp at hi; omega)

private theorem chi_fEmpty_two (u v : Nat) :
    chi [u, v, 10] (J_trans 2 (fEmpty 0)) = chi [u, 10] (J_trans 1 (fNum 0 0)) ∧
    chi [u, v, 10] (J_trans 2 (fEmpty 1)) = chi [v, 10] (J_trans 1 (fNum 0 0)) := by
  rw [show fNum 0 0 = fEmpty 0 from rfl]
  constructor
  · let r : Nat → Nat := fun i => if i = 0 then 0 else 2
    have hren := provC_num_code_bridge.2.2.1 (fEmpty 0) r 1
    have hreq : rename r (fEmpty 0) = fEmpty 0 := by simp [fEmpty, fNot, rename, lift, r]
    rw [hreq] at hren; change rename r (J_trans 1 (fEmpty 0)) = J_trans 2 (fEmpty 0) at hren
    rw [← hren]
    exact provC_num_code_bridge.2.1 (J_trans 1 (fEmpty 0)) [u, 10] [u, v, 10] r
      (provC_num_code_bridge.2.2.2.1 (fEmpty 0) 1 2 (bound_fEmpty 0 2 (by omega)) (by omega))
      (fun i hi => by match i with | 0 => rfl | 1 => rfl | _ + 2 => simp at hi; omega)
      (fun i hi => by match i with | 0 => simp [r] | 1 => simp [r] | _ + 2 => simp at hi; omega)
  · let r : Nat → Nat := fun i => if i = 0 then 1 else 2
    have hren := provC_num_code_bridge.2.2.1 (fEmpty 0) r 1
    have hreq : rename r (fEmpty 0) = fEmpty 1 := by simp [fEmpty, fNot, rename, lift, r]
    rw [hreq] at hren; change rename r (J_trans 1 (fEmpty 0)) = J_trans 2 (fEmpty 1) at hren
    rw [← hren]
    exact provC_num_code_bridge.2.1 (J_trans 1 (fEmpty 0)) [v, 10] [u, v, 10] r
      (provC_num_code_bridge.2.2.2.1 (fEmpty 0) 1 2 (bound_fEmpty 0 2 (by omega)) (by omega))
      (fun i hi => by match i with | 0 => rfl | 1 => rfl | _ + 2 => simp at hi; omega)
      (fun i hi => by match i with | 0 => simp [r] | 1 => simp [r] | _ + 2 => simp at hi; omega)

/-! ### Part 2: Model Context, `N11_props`, `IsNumV`, and `HoldsAt` -/

section FinalCtx

variable (V : Type) (E : V → V → Prop) (hNE : Nonempty V) (hM : Model E)
include hNE hM

private abbrev NatV := { x : V // NatObject E x }

private theorem omega_ind (n : Nat) (body : Formula) (hb : Bound body (n + 1)) (params : Nat → V)
    (h0 : ∀ z, Empty E z → eval E body (pushValue params z))
    (hs : ∀ k k', NatObject E k → Succ E k k' → eval E body (pushValue params k) → eval E body (pushValue params k'))
    (k : V) (hk : NatObject E k) : eval E body (pushValue params k) :=
  (internal_calc_arith_sys V E hNE hM).2.1 n body hb params h0 hs k hk

private theorem omega_strong_ind (n : Nat) (body : Formula) (hb : Bound body (n + 1)) (params : Nat → V)
    (hstep : ∀ k, NatObject E k → (∀ j, E j k → eval E body (pushValue params j)) → eval E body (pushValue params k))
    (k : V) (hk : NatObject E k) : eval E body (pushValue params k) :=
  (internal_calc_arith_sys V E hNE hM).2.2.1 n body hb params hstep k hk

private theorem nat_mem_nat {k j : V} (hk : NatObject E k) (hj : E j k) : NatObject E j :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.1.1 k j hk hj
private theorem nat_trich {a b : V} (ha : NatObject E a) (hb : NatObject E b) : E a b ∨ a = b ∨ E b a :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.1.2.2.1 a b ha hb
private theorem empty_uniq {z1 z2 : V} (h1 : Empty E z1) (h2 : Empty E z2) : z1 = z2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.1 z1 z2 h1 h2
private theorem succ_exists {a : V} (ha : NatObject E a) : ∃ b, Succ E a b ∧ NatObject E b :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.1 a ha
private theorem succ_uniq {a b1 b2 : V} (h1 : Succ E a b1) (h2 : Succ E a b2) : b1 = b2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.1 a b1 b2 h1 h2
private theorem add_exists {a b : V} (ha : NatObject E a) (hb : NatObject E b) : ∃ c, PalomarZF207History.Add E a b c :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.1 a b ha hb
private theorem add_uniq {a b c1 c2 : V} (h1 : PalomarZF207History.Add E a b c1) (h2 : PalomarZF207History.Add E a b c2) : c1 = c2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.1 a b c1 c2 h1 h2
private theorem add_zero {a z : V} (ha : NatObject E a) (hz : Empty E z) : PalomarZF207History.Add E a z a :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.1 a z ha hz
private theorem add_succ {a b c b' c' : V} (h : PalomarZF207History.Add E a b c) (hb : Succ E b b') (hc : Succ E c c') : PalomarZF207History.Add E a b' c' :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.1 a b c b' c' h hb hc
private theorem mul_exists {a b : V} (ha : NatObject E a) (hb : NatObject E b) : ∃ c, PalomarZF207History.Mul E a b c :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.1 a b ha hb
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
  uc_elim_prov := fun v {a} h => (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.2.2.2.2 v.val a.val _ v.2 a.2 (ucV_spec V E hNE hM v a) h

private theorem andCV_num (a b : Nat) : (hilbSysV V E hNE hM).andC (numV V E hNE hM a) (numV V E hNE hM b) = numV V E hNE hM (AndC a b) := by
  dsimp only [HilbSys.andC, HilbSys.nc, hilbSysV]; rw [icV_num, icV_num, icV_num]; rfl
private theorem exCV_num (v a : Nat) : (hilbSysV V E hNE hM).exC (numV V E hNE hM v) (numV V E hNE hM a) = numV V E hNE hM (ExC v a) := by
  dsimp only [HilbSys.exC, HilbSys.nc, hilbSysV]; rw [icV_num, ucV_num, icV_num]; rfl
private theorem foldr_icV_num : ∀ (L : List Nat) (a : Nat),
    (L.map (numV V E hNE hM)).foldr (hilbSysV V E hNE hM).ic (numV V E hNE hM a) = numV V E hNE hM (L.foldr Ic a)
  | [], _ => rfl
  | g :: gs, a => by simp only [List.map_cons, List.foldr_cons]; rw [foldr_icV_num gs a]; exact icV_num V E hNE hM g _

private noncomputable def C_emptyV : NatV V E := numV V E hNE hM C_empty
private noncomputable def D_lblV (v : Nat) : NatV V E := numV V E hNE hM (D_lbl v)
private noncomputable def Eq_lblV (v w : Nat) : NatV V E := numV V E hNE hM (Eq_lbl v w)
private noncomputable def S_lblV (v w : Nat) : NatV V E := numV V E hNE hM (S_lbl v w)
private noncomputable def C_provV : NatV V E := numV V E hNE hM C_prov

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

private theorem vac_Eq_lbl (v w1 w2 : Nat) (hv : 11 ≤ v) (hw1 : 11 ≤ w1) (hw2 : 11 ≤ w2) (h1 : v ≠ w1) (h2 : v ≠ w2) :
    (hilbSysV V E hNE hM).Vac (numV V E hNE hM v) (Eq_lblV V E hNE hM w1 w2) :=
  vac_chi V E hNE hM [w1, w2, 10] (fun x hx => by simp at hx; omega) (fEqE 2 0 1) (bound_fEqE 2 0 1 3 (by omega) (by omega) (by omega)) v (by omega) (by simp [h1, h2]; omega)

private theorem vac_S_lbl (v w1 w2 : Nat) (hv : 11 ≤ v) (hw1 : 11 ≤ w1) (hw2 : 11 ≤ w2) (h1 : v ≠ w1) (h2 : v ≠ w2) :
    (hilbSysV V E hNE hM).Vac (numV V E hNE hM v) (S_lblV V E hNE hM w1 w2) :=
  vac_chi V E hNE hM [w1, w2, 10] (fun x hx => by simp at hx; omega) (J_trans 2 (fSucc 0 1))
    (provC_num_code_bridge.2.2.2.1 (fSucc 0 1) 2 3 (bound_fSucc 0 1 3 (by omega) (by omega)) (by omega)) v (by omega) (by simp [h1, h2]; omega)

private theorem vac_to_vacUnder {v a : NatV V E} (h : (hilbSysV V E hNE hM).Vac v a) :
    (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) v a :=
  (hilbSysV V E hNE hM).ctx_lift h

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

/-! #### Unpacking `n11, n12, fP, ps` from `provC_num_code_bridge` -/

private abbrev ncPkg := provC_num_code_bridge.2.2.2.2.2.2.2 V E hNE hM
private noncomputable def n11Fun : V → V := Classical.choose (ncPkg V E hNE hM)
private noncomputable def n12Fun : V → V := Classical.choose (Classical.choose_spec (ncPkg V E hNE hM))
private noncomputable def fPairForm : Formula := Classical.choose (Classical.choose_spec (Classical.choose_spec (ncPkg V E hNE hM)))
private noncomputable def psParams : Nat → V := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ncPkg V E hNE hM))))

private theorem ncPkg_bound : Bound (fPairForm V E hNE hM) 11 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ncPkg V E hNE hM))))).1
private theorem ncPkg_nat (k : V) (hk : NatObject E k) :
    NatObject E (n11Fun V E hNE hM k) ∧ NatObject E (n12Fun V E hNE hM k) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ncPkg V E hNE hM))))).2.1 k hk
private theorem ncPkg_iff (k r11 r12 : V) (hk : NatObject E k) :
    eval E (fPairForm V E hNE hM) (pushValue (pushValue (pushValue (psParams V E hNE hM) k) r11) r12) ↔
    NatObject E r11 ∧ NatObject E r12 ∧ r11 = n11Fun V E hNE hM k ∧ r12 = n12Fun V E hNE hM k :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ncPkg V E hNE hM))))).2.2.1 k r11 r12 hk
private theorem ncPkg_std (m : Nat) (km : V) (hkm : Numeral E m km) :
    Numeral E (chi [11, 10] (J_trans 1 (fNum m 0))) (n11Fun V E hNE hM km) ∧
    Numeral E (chi [12, 10] (J_trans 1 (fNum m 0))) (n12Fun V E hNE hM km) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ncPkg V E hNE hM))))).2.2.2.1 m km hkm

private noncomputable def numCode11V (k : NatV V E) : NatV V E :=
  ⟨n11Fun V E hNE hM k.val, (ncPkg_nat V E hNE hM k.val k.2).1⟩
private noncomputable def numCode12V (k : NatV V E) : NatV V E :=
  ⟨n12Fun V E hNE hM k.val, (ncPkg_nat V E hNE hM k.val k.2).2⟩

private theorem fPairForm_bound : Bound (fPairForm V E hNE hM) 11 := ncPkg_bound V E hNE hM

private theorem fPairForm_iff (k : NatV V E) (r11 r12 : V) :
    eval E (fPairForm V E hNE hM) (pushValue (pushValue (pushValue (psParams V E hNE hM) k.val) r11) r12) ↔
    NatObject E r11 ∧ NatObject E r12 ∧ r11 = (numCode11V V E hNE hM k).val ∧ r12 = (numCode12V V E hNE hM k).val :=
  ncPkg_iff V E hNE hM k.val r11 r12 k.2

private theorem numCodeV_std (m : Nat) :
    numCode11V V E hNE hM (numV V E hNE hM m) = numV V E hNE hM (chi [11, 10] (J_trans 1 (fNum m 0))) ∧
    numCode12V V E hNE hM (numV V E hNE hM m) = numV V E hNE hM (chi [12, 10] (J_trans 1 (fNum m 0))) := by
  have ⟨h1, h2⟩ := ncPkg_std V E hNE hM m (numV V E hNE hM m).val (numV_spec V E hNE hM m)
  exact ⟨Subtype.ext (numeral_uniq V E hNE hM _ h1 (numV_spec V E hNE hM _)),
         Subtype.ext (numeral_uniq V E hNE hM _ h2 (numV_spec V E hNE hM _))⟩

private theorem numeral_eq_numV {m : Nat} {x : V} (hx : Numeral E m x) :
    x = (numV V E hNE hM m).val :=
  numeral_uniq V E hNE hM m hx (numV_spec V E hNE hM m)

set_option linter.constructorNameAsVariable false in
private theorem numCodeV_succ (k k' : NatV V E) (hsk : Succ E k.val k'.val) :
    numCode11V V E hNE hM k' = (hilbSysV V E hNE hM).exC (numV V E hNE hM 12)
      ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM 12) ((hilbSysV V E hNE hM).andC (numCode12V V E hNE hM k) (S_lblV V E hNE hM 12 11))) ∧
    numCode12V V E hNE hM k' = (hilbSysV V E hNE hM).exC (numV V E hNE hM 11)
      ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM 11) ((hilbSysV V E hNE hM).andC (numCode11V V E hNE hM k) (S_lblV V E hNE hM 11 12))) := by
  have ⟨h1, h2⟩ := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ncPkg V E hNE hM))))).2.2.2.2.1 k.val k'.val k.2 hsk
  constructor
  · obtain ⟨v12, d12, s1211, a1, a2, n2, u2, hv12, hd12, hs12, ⟨ns, i1, hns, hi1, ha1⟩, ⟨na1, i2, hna1, hi2, ha2⟩, hn2, hu2, hres⟩ := h1
    have ev : v12 = (numV V E hNE hM 12).val := numeral_eq_numV V E hNE hM hv12
    have ed : d12 = (D_lblV V E hNE hM 12).val := by
      generalize hm : chi [12, 10] (fDomE 1 0) = m at hd12
      have h := numeral_eq_numV V E hNE hM hd12
      rw [← hm, ← D_lbl_def 12] at h; exact h
    have es : s1211 = (S_lblV V E hNE hM 12 11).val := by
      generalize hm : chi [12, 11, 10] (J_trans 2 (fSucc 0 1)) = m at hs12
      have h := numeral_eq_numV V E hNE hM hs12
      rw [← hm, ← S_lbl_def 12 11] at h; exact h
    subst ev; subst ed; subst es
    have ens := calcNc_uniq V E hNE hM hns (ncV_spec V E hNE hM _); subst ens
    have ei1 := calcIc_uniq V E hNE hM hi1 (icV_spec V E hNE hM (numCode12V V E hNE hM k) _); subst ei1
    have ea1 := calcNc_uniq V E hNE hM ha1 (ncV_spec V E hNE hM _); subst ea1
    have ena1 := calcNc_uniq V E hNE hM hna1 (ncV_spec V E hNE hM _); subst ena1
    have ei2 := calcIc_uniq V E hNE hM hi2 (icV_spec V E hNE hM (D_lblV V E hNE hM 12) _); subst ei2
    have ea2 := calcNc_uniq V E hNE hM ha2 (ncV_spec V E hNE hM _); subst ea2
    have en2 := calcNc_uniq V E hNE hM hn2 (ncV_spec V E hNE hM _); subst en2
    have eu2 := calcUc_uniq V E hNE hM hu2 (ucV_spec V E hNE hM (numV V E hNE hM 12) _); subst eu2
    exact Subtype.ext (calcNc_uniq V E hNE hM hres (ncV_spec V E hNE hM _))
  · obtain ⟨v11, d11, s1112, a1, a2, n2, u2, hv11, hd11, hs11, ⟨ns, i1, hns, hi1, ha1⟩, ⟨na1, i2, hna1, hi2, ha2⟩, hn2, hu2, hres⟩ := h2
    have ev : v11 = (numV V E hNE hM 11).val := numeral_eq_numV V E hNE hM hv11
    have ed : d11 = (D_lblV V E hNE hM 11).val := by
      generalize hm : chi [11, 10] (fDomE 1 0) = m at hd11
      have h := numeral_eq_numV V E hNE hM hd11
      rw [← hm, ← D_lbl_def 11] at h; exact h
    have es : s1112 = (S_lblV V E hNE hM 11 12).val := by
      generalize hm : chi [11, 12, 10] (J_trans 2 (fSucc 0 1)) = m at hs11
      have h := numeral_eq_numV V E hNE hM hs11
      rw [← hm, ← S_lbl_def 11 12] at h; exact h
    subst ev; subst ed; subst es
    have ens := calcNc_uniq V E hNE hM hns (ncV_spec V E hNE hM _); subst ens
    have ei1 := calcIc_uniq V E hNE hM hi1 (icV_spec V E hNE hM (numCode11V V E hNE hM k) _); subst ei1
    have ea1 := calcNc_uniq V E hNE hM ha1 (ncV_spec V E hNE hM _); subst ea1
    have ena1 := calcNc_uniq V E hNE hM hna1 (ncV_spec V E hNE hM _); subst ena1
    have ei2 := calcIc_uniq V E hNE hM hi2 (icV_spec V E hNE hM (D_lblV V E hNE hM 11) _); subst ei2
    have ea2 := calcNc_uniq V E hNE hM ha2 (ncV_spec V E hNE hM _); subst ea2
    have en2 := calcNc_uniq V E hNE hM hn2 (ncV_spec V E hNE hM _); subst en2
    have eu2 := calcUc_uniq V E hNE hM hu2 (ucV_spec V E hNE hM (numV V E hNE hM 11) _); subst eu2
    exact Subtype.ext (calcNc_uniq V E hNE hM hres (ncV_spec V E hNE hM _))

private theorem N11_vac_ge13 (v : Nat) (hv : 13 ≤ v) (k : NatV V E) :
    (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM v) (numCode11V V E hNE hM k) ∧
    (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM v) (numCode12V V E hNE hM k) := by
  let vv := numV V E hNE hM v
  let e0 := numV V E hNE hM (chi [10] (fEmpty 0))
  let c11 := numCode11V V E hNE hM k
  let c12 := numCode12V V E hNE hM k
  let u1 := ucV V E hNE hM vv c11
  let i1 := icV V E hNE hM c11 u1
  let r1 := icV V E hNE hM e0 i1
  let u2 := ucV V E hNE hM vv c12
  let i2 := icV V E hNE hM c12 u2
  let r2 := icV V E hNE hM e0 i2
  have h := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ncPkg V E hNE hM))))).2.2.2.2.2 v hv k.val k.2
    vv.val e0.val u1.val i1.val r1.val u2.val i2.val r2.val
    (numV_spec V E hNE hM v) (numV_spec V E hNE hM (chi [10] (fEmpty 0)))
    (ucV_spec V E hNE hM vv c11) (icV_spec V E hNE hM c11 u1) (icV_spec V E hNE hM e0 i1)
    (ucV_spec V E hNE hM vv c12) (icV_spec V E hNE hM c12 u2) (icV_spec V E hNE hM e0 i2)
  have he0 : e0 = C_emptyV V E hNE hM := by dsimp only [e0, C_emptyV]; rw [C_empty_def]
  dsimp only [r1, r2, i1, i2, u1, u2, vv, c11, c12] at h
  rw [he0] at h
  exact h

/-! #### `eval` Bridge for `fProv`, `fCalcAndC`, `fCalcIffC`, `fCalcExC`, `fProvCtx`, `fVacUnder` -/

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

private theorem eval_fCalcIffC (a b r : Nat) (s : Nat → V) (aV bV : NatV V E) (ha : s a = aV.val) (hb : s b = bV.val) :
    eval E (fCalcIffC a b r) s ↔ s r = ((hilbSysV V E hNE hM).iffC aV bV).val := by
  simp only [fCalcIffC, eval, eval_fCalcIc, pushValue, ha, hb]
  constructor
  · rintro ⟨w1, w0, hw1, hw0, hand⟩
    have h1 := calcIc_uniq V E hNE hM hw1 (icV_spec V E hNE hM aV bV); subst h1
    have h0 := calcIc_uniq V E hNE hM hw0 (icV_spec V E hNE hM bV aV); subst h0
    exact (eval_fCalcAndC V E hNE hM 1 0 (r + 2) _ _ _ rfl rfl).mp hand
  · intro heq
    exact ⟨_, _, icV_spec V E hNE hM aV bV, icV_spec V E hNE hM bV aV,
      (eval_fCalcAndC V E hNE hM 1 0 (r + 2) _ _ _ rfl rfl).mpr heq⟩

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

private theorem eval_fVacUnder (e0 v a : Nat) (s : Nat → V) (e0V vV aV : NatV V E)
    (he0 : s e0 = e0V.val) (hv : s v = vV.val) (ha : s a = aV.val) :
    eval E (fVacUnder e0 v a) s ↔ (hilbSysV V E hNE hM).VacUnder e0V vV aV := by
  simp only [fVacUnder, eval, eval_fCalcUc, eval_fCalcIc, pushValue, hv, ha]
  constructor
  · rintro ⟨w1, w0, hw1, hw0, hpr⟩
    have h1 := calcUc_uniq V E hNE hM hw1 (ucV_spec V E hNE hM vV aV); subst h1
    have h0 := calcIc_uniq V E hNE hM hw0 (icV_spec V E hNE hM aV _); subst h0
    exact (eval_fProvCtx V E hNE hM [e0 + 2] [e0V] 0 _ _ (by simp [pushValue, he0]) rfl).mp hpr
  · intro hpr
    exact ⟨_, _, ucV_spec V E hNE hM vV aV, icV_spec V E hNE hM aV _,
      (eval_fProvCtx V E hNE hM [e0 + 2] [e0V] 0 _ _ (by simp [pushValue, he0]) rfl).mpr hpr⟩

/-! #### `zf_eq_*`, `ex_D_lbl`, `zf_ex_eq`, `zf_succ_*` -/

private theorem zf_eq_refl (v : Nat) (hv : 11 ≤ v) :
    (hilbSysV V E hNE hM).ProvCtx [D_lblV V E hNE hM v, C_emptyV V E hNE hM] (Eq_lblV V E hNE hM v v) := by
  have h := zf_to_V_ctx V E hNE hM [v] (fun x hx => by simp at hx; omega) (.eq 0 0) (by simp [Bound]) (fun _ _ _ _ _ => rfl)
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil] at h
  have hchi : chi [v, 10] (J_trans 1 (.eq 0 0)) = Eq_lbl v v :=
    chi_J_trans_pair (.eq 0 1) ⟨by omega, by omega⟩ [v] 0 0 (by simp) (by simp)
  simpa [hchi, Eq_lblV] using h

private theorem zf_eq_sym (v w : Nat) (hv : 11 ≤ v) (hw : 11 ≤ w) :
    (hilbSysV V E hNE hM).ProvCtx [Eq_lblV V E hNE hM v w, D_lblV V E hNE hM v, D_lblV V E hNE hM w, C_emptyV V E hNE hM]
      (Eq_lblV V E hNE hM w v) := by
  have h := zf_to_V_ctx V E hNE hM [v, w] (fun x hx => by simp at hx; omega) (.imp (.eq 0 1) (.eq 1 0))
    (by simp [Bound]) (fun _ _ _ _ _ h => h.symm)
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, J_trans, chi] at h
  have h1 : chi [v, w, 10] (fEqE 2 0 1) = Eq_lbl v w := rfl
  have h2 : chi [v, w, 10] (fEqE 2 1 0) = Eq_lbl w v := chi_J_trans_eq_swap v w
  rw [h1, h2, ← icV_num V E hNE hM] at h
  exact (hilbSysV V E hNE hM).ctx_impE_head h

private theorem zf_eq_trans (u v w : Nat) (hu : 11 ≤ u) (hv : 11 ≤ v) (hw : 11 ≤ w) :
    (hilbSysV V E hNE hM).ProvCtx
      [Eq_lblV V E hNE hM u v, Eq_lblV V E hNE hM v w, D_lblV V E hNE hM u, D_lblV V E hNE hM v, D_lblV V E hNE hM w, C_emptyV V E hNE hM]
      (Eq_lblV V E hNE hM u w) := by
  have h := zf_to_V_ctx V E hNE hM [u, v, w] (fun x hx => by simp at hx; omega)
    (.imp (.eq 0 1) (.imp (.eq 1 2) (.eq 0 2)))
    (by simp [Bound]) (fun _ _ _ _ _ h1 h2 => h1.trans h2)
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, J_trans, chi] at h
  have h1 : chi [u, v, w, 10] (fEqE 3 0 1) = Eq_lbl u v :=
    chi_J_trans_pair (.eq 0 1) ⟨by omega, by omega⟩ [u, v, w] 0 1 (by simp) (by simp)
  have h2 : chi [u, v, w, 10] (fEqE 3 1 2) = Eq_lbl v w :=
    chi_J_trans_pair (.eq 0 1) ⟨by omega, by omega⟩ [u, v, w] 1 2 (by simp) (by simp)
  have h3 : chi [u, v, w, 10] (fEqE 3 0 2) = Eq_lbl u w :=
    chi_J_trans_pair (.eq 0 1) ⟨by omega, by omega⟩ [u, v, w] 0 2 (by simp) (by simp)
  rw [h1, h2, h3, ← icV_num V E hNE hM, ← icV_num V E hNE hM] at h
  exact (hilbSysV V E hNE hM).ctx_impE_head2 h

private theorem zf_succ_congr_left (u v w : Nat) (hu : 11 ≤ u) (hv : 11 ≤ v) (hw : 11 ≤ w) :
    (hilbSysV V E hNE hM).ProvCtx
      [Eq_lblV V E hNE hM u v, S_lblV V E hNE hM u w, D_lblV V E hNE hM u, D_lblV V E hNE hM v, D_lblV V E hNE hM w, C_emptyV V E hNE hM]
      (S_lblV V E hNE hM v w) := by
  have h := zf_to_V_ctx V E hNE hM [u, v, w] (fun x hx => by simp at hx; omega)
    (.imp (.eq 0 1) (.imp (fSucc 0 2) (fSucc 1 2)))
    ⟨⟨by simp, by simp⟩, bound_fSucc 0 2 3 (by omega) (by omega), bound_fSucc 1 2 3 (by omega) (by omega)⟩
    (fun _ E' _ _ s h1 h2 => by rw [eval_fSucc] at h2 ⊢; have heq : s 0 = s 1 := h1; exact heq ▸ h2)
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, J_trans, chi] at h
  have h1 : chi [u, v, w, 10] (fEqE 3 0 1) = Eq_lbl u v :=
    chi_J_trans_pair (.eq 0 1) ⟨by omega, by omega⟩ [u, v, w] 0 1 (by simp) (by simp)
  have h2 : chi [u, v, w, 10] (J_trans 3 (fSucc 0 2)) = S_lbl u w := by
    have hr : rename (fun i => if i = 0 then 0 else 2) (fSucc 0 1) = fSucc 0 2 := by simp [fSucc, fIff, rename, lift]
    rw [← hr]; exact chi_J_trans_pair (fSucc 0 1) (bound_fSucc 0 1 2 (by omega) (by omega)) [u, v, w] 0 2 (by simp) (by simp)
  have h3 : chi [u, v, w, 10] (J_trans 3 (fSucc 1 2)) = S_lbl v w := by
    have hr : rename (fun i => if i = 0 then 1 else 2) (fSucc 0 1) = fSucc 1 2 := by simp [fSucc, fIff, rename, lift]
    rw [← hr]; exact chi_J_trans_pair (fSucc 0 1) (bound_fSucc 0 1 2 (by omega) (by omega)) [u, v, w] 1 2 (by simp) (by simp)
  rw [h1, h2, h3, ← icV_num V E hNE hM, ← icV_num V E hNE hM] at h
  exact (hilbSysV V E hNE hM).ctx_impE_head2 h

private theorem zf_succ_congr_right (u v w : Nat) (hu : 11 ≤ u) (hv : 11 ≤ v) (hw : 11 ≤ w) :
    (hilbSysV V E hNE hM).ProvCtx
      [Eq_lblV V E hNE hM u v, S_lblV V E hNE hM w u, D_lblV V E hNE hM u, D_lblV V E hNE hM v, D_lblV V E hNE hM w, C_emptyV V E hNE hM]
      (S_lblV V E hNE hM w v) := by
  have h := zf_to_V_ctx V E hNE hM [u, v, w] (fun x hx => by simp at hx; omega)
    (.imp (.eq 0 1) (.imp (fSucc 2 0) (fSucc 2 1)))
    ⟨⟨by simp, by simp⟩, bound_fSucc 2 0 3 (by omega) (by omega), bound_fSucc 2 1 3 (by omega) (by omega)⟩
    (fun _ E' _ _ s h1 h2 => by rw [eval_fSucc] at h2 ⊢; have heq : s 0 = s 1 := h1; exact heq ▸ h2)
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, J_trans, chi] at h
  have h1 : chi [u, v, w, 10] (fEqE 3 0 1) = Eq_lbl u v :=
    chi_J_trans_pair (.eq 0 1) ⟨by omega, by omega⟩ [u, v, w] 0 1 (by simp) (by simp)
  have h2 : chi [u, v, w, 10] (J_trans 3 (fSucc 2 0)) = S_lbl w u := by
    have hr : rename (fun i => if i = 0 then 2 else 0) (fSucc 0 1) = fSucc 2 0 := by simp [fSucc, fIff, rename, lift]
    rw [← hr]; exact chi_J_trans_pair (fSucc 0 1) (bound_fSucc 0 1 2 (by omega) (by omega)) [u, v, w] 2 0 (by simp) (by simp)
  have h3 : chi [u, v, w, 10] (J_trans 3 (fSucc 2 1)) = S_lbl w v := by
    have hr : rename (fun i => if i = 0 then 2 else 1) (fSucc 0 1) = fSucc 2 1 := by simp [fSucc, fIff, rename, lift]
    rw [← hr]; exact chi_J_trans_pair (fSucc 0 1) (bound_fSucc 0 1 2 (by omega) (by omega)) [u, v, w] 2 1 (by simp) (by simp)
  rw [h1, h2, h3, ← icV_num V E hNE hM, ← icV_num V E hNE hM] at h
  exact (hilbSysV V E hNE hM).ctx_impE_head2 h

private theorem zf_succ_uniq (a b c d : Nat) (ha : 11 ≤ a) (hb : 11 ≤ b) (hc : 11 ≤ c) (hd : 11 ≤ d) :
    (hilbSysV V E hNE hM).ProvCtx
      [Eq_lblV V E hNE hM a b, S_lblV V E hNE hM a c, S_lblV V E hNE hM b d,
       D_lblV V E hNE hM a, D_lblV V E hNE hM b, D_lblV V E hNE hM c, D_lblV V E hNE hM d, C_emptyV V E hNE hM]
      (Eq_lblV V E hNE hM c d) := by
  have h := zf_to_V_ctx V E hNE hM [a, b, c, d] (fun x hx => by simp at hx; omega)
    (.imp (.eq 0 1) (.imp (fSucc 0 2) (.imp (fSucc 1 3) (.eq 2 3))))
    ⟨⟨by simp, by simp⟩, bound_fSucc 0 2 4 (by omega) (by omega), bound_fSucc 1 3 4 (by omega) (by omega), ⟨by simp, by simp⟩⟩
    (fun V' E' hNE' hM' s h1 h2 h3 => by
      rw [eval_fSucc] at h2 h3
      have heq : s 0 = s 1 := h1; rw [heq] at h2
      exact (internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.2.2.2.1 (s 1) (s 2) (s 3) h2 h3)
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, J_trans, chi] at h
  have h1 : chi [a, b, c, d, 10] (fEqE 4 0 1) = Eq_lbl a b :=
    chi_J_trans_pair (.eq 0 1) ⟨by omega, by omega⟩ [a, b, c, d] 0 1 (by simp) (by simp)
  have h2 : chi [a, b, c, d, 10] (J_trans 4 (fSucc 0 2)) = S_lbl a c := by
    have hr : rename (fun i => if i = 0 then 0 else 2) (fSucc 0 1) = fSucc 0 2 := by simp [fSucc, fIff, rename, lift]
    rw [← hr]; exact chi_J_trans_pair (fSucc 0 1) (bound_fSucc 0 1 2 (by omega) (by omega)) [a, b, c, d] 0 2 (by simp) (by simp)
  have h3 : chi [a, b, c, d, 10] (J_trans 4 (fSucc 1 3)) = S_lbl b d := by
    have hr : rename (fun i => if i = 0 then 1 else 3) (fSucc 0 1) = fSucc 1 3 := by simp [fSucc, fIff, rename, lift]
    rw [← hr]; exact chi_J_trans_pair (fSucc 0 1) (bound_fSucc 0 1 2 (by omega) (by omega)) [a, b, c, d] 1 3 (by simp) (by simp)
  have h4 : chi [a, b, c, d, 10] (fEqE 4 2 3) = Eq_lbl c d :=
    chi_J_trans_pair (.eq 0 1) ⟨by omega, by omega⟩ [a, b, c, d] 2 3 (by simp) (by simp)
  rw [h1, h2, h3, h4, ← icV_num V E hNE hM, ← icV_num V E hNE hM, ← icV_num V E hNE hM] at h
  exact (hilbSysV V E hNE hM).ctx_impE_head3 h

private theorem ex_D_lbl_aux : ∀ (k t : Nat), t ≤ k →
    (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).exC (numV V E hNE hM (11 + t)) (D_lblV V E hNE hM (11 + t))) := by
  intro k
  induction k with
  | zero =>
    intro t ht
    have h0 : t = 0 := by omega
    subst h0
    have h := zf_to_V_ctx V E hNE hM [] (fun _ h => by cases h) (.ex (.eq 0 0)) (by simp [Bound])
      (fun _ _ ⟨x⟩ _ _ => ⟨x, rfl⟩)
    have hchi : chi [10] (J_trans 0 (.ex (.eq 0 0))) = ExC 11 (AndC (D_lbl 11) (chi [11, 10] (fEqE 1 0 0))) := by
      change ExC (firstFresh (liveLabels [10] (.ex (.and (fDomE 1 0) (fEqE 1 0 0)))))
        (chi (firstFresh (liveLabels [10] (.ex (.and (fDomE 1 0) (fEqE 1 0 0)))) :: [10]) (.and (fDomE 1 0) (fEqE 1 0 0))) = _
      have hff : firstFresh (liveLabels [10] (.ex (.and (fDomE 1 0) (fEqE 1 0 0)))) = 11 := by
        apply firstFresh_exact _ 11 (by omega)
        · intro c hc1 hc2
          have hc10 : c = 10 := by omega
          subst hc10
          unfold liveLabels; rw [List.mem_filterMap]
          refine ⟨0, List.mem_range.mpr (by simp), ?_⟩
          have hf : freeIn 0 (.ex (.and (fDomE 1 0) (fEqE 1 0 0))) = true := by
            simp only [freeIn, Bool.or_eq_true]; exact Or.inl (freeIn_fDomE_e 1 0)
          rw [if_pos hf]; rfl
        · intro hm; unfold liveLabels at hm; rw [List.mem_filterMap] at hm
          obtain ⟨i, hi, hs⟩ := hm; rw [List.mem_range] at hi; simp only [List.length_cons, List.length_nil] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          split at hs <;> simp_all
      rw [hff]; rfl
    simp only [List.map_nil, List.nil_append, List.length_nil] at h
    rw [hchi, ← exCV_num V E hNE hM, ← andCV_num V E hNE hM] at h
    change (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).exC (numV V E hNE hM 11)
        ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM 11) (numV V E hNE hM (chi [11, 10] (fEqE 1 0 0))))) at h
    rw [show (11 + 0 : Nat) = 11 from rfl]
    refine (hilbSysV V E hNE hM).ctx_impE ?_ h
    exact (hilbSysV V E hNE hM).ex_imp_under (E0 := C_emptyV V E hNE hM) (v := numV V E hNE hM 11)
      (a := (hilbSysV V E hNE hM).andC (D_lblV V E hNE hM 11) (numV V E hNE hM (chi [11, 10] (fEqE 1 0 0))))
      (b := D_lblV V E hNE hM 11)
      (vac_C_empty V E hNE hM 11 (by omega)) (Γ := []) (fun _ h => by cases h)
      ((hilbSysV V E hNE hM).ctx_andE1 ((hilbSysV V E hNE hM).ctx_mem List.mem_cons_self))
  | succ m ih =>
    intro t ht
    by_cases hle : t ≤ m
    · exact ih t hle
    · have hteq : t = m + 1 := by omega
      subst hteq
      let env : List Nat := (List.range (m + 1)).map (· + 11)
      let ψ : Formula := .ex (.and (shift (eqOn (List.range (m + 1)))) (.eq 0 0))
      have hψ_b : Bound ψ (m + 1) :=
        ⟨bound_rename (eqOn (List.range (m + 1))) (m + 1) (m + 2) Nat.succ (bound_eqOn _ _ (fun i hi => List.mem_range.mp hi)) (fun _ hi => Nat.succ_lt_succ hi),
         ⟨by omega, by omega⟩⟩
      have hraw := zf_to_V_ctx V E hNE hM env
        (fun x hx => by rw [List.mem_map] at hx; obtain ⟨u, _, rfl⟩ := hx; omega)
        ψ (by simpa [env] using hψ_b)
        (fun _ E' ⟨x⟩ _ s => ⟨x, by rw [shift, eval_rename]; exact eval_eqOn E' _ _, rfl⟩)
      have hlen : env.length = m + 1 := by simp [env]
      have hff : firstFresh (liveLabels (env ++ [10]) (J_trans env.length ψ)) = 11 + (m + 1) := by
        apply firstFresh_exact _ (11 + (m + 1)) (by omega)
        · intro c hc1 hc2
          unfold liveLabels; rw [List.mem_filterMap]
          by_cases h10 : c = 10
          · subst h10
            refine ⟨env.length, List.mem_range.mpr (by simp), ?_⟩
            have hf : freeIn env.length (J_trans env.length ψ) = true := by
              simp only [ψ, J_trans, freeIn, Bool.or_eq_true]; exact Or.inl (freeIn_fDomE_e (env.length + 1) 0)
            rw [if_pos hf]; simp [List.getD_eq_getElem?_getD]
          · refine ⟨c - 11, List.mem_range.mpr (by simp [hlen]; omega), ?_⟩
            have hf : freeIn (c - 11) (J_trans env.length ψ) = true := by
              simp only [ψ, J_trans, freeIn, Bool.or_eq_true]; apply Or.inr; apply Or.inl
              rw [shift]
              have hsh := (provC_num_code_bridge.2.2.1 (eqOn (List.range (m + 1))) Nat.succ env.length).symm
              rw [hsh]
              exact freeIn_rename_mono _ Nat.succ (c - 11) (freeIn_J_trans_eqOn env.length _ (c - 11) (List.mem_range.mpr (by omega)))
            rw [if_pos hf]
            have hget : (env ++ [10]).getD (c - 11) 0 = c := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; omega)]
              simp only [env, List.getElem?_map, List.getElem?_range (by omega : c - 11 < m + 1)]
              simp; omega
            rw [hget]
        · intro hm; unfold liveLabels at hm; rw [List.mem_filterMap] at hm
          obtain ⟨i, hi, hs⟩ := hm; rw [List.mem_range, List.length_append, List.length_singleton, hlen] at hi
          split at hs
          · injection hs with hget
            by_cases hlt : i < m + 1
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact hlt),
                env, List.getElem?_map, List.getElem?_range hlt] at hget
              simp at hget; omega
            · have hiEq : i = env.length := by omega
              rw [hiEq] at hget; simp [List.getD_eq_getElem?_getD] at hget; omega
          · cases hs
      have hchi : chi (env ++ [10]) (J_trans env.length ψ) =
          ExC (11 + (m + 1)) (AndC (D_lbl (11 + (m + 1)))
            (chi ((11 + (m + 1)) :: env ++ [10]) (J_trans (env.length + 1) (.and (shift (eqOn (List.range (m + 1)))) (.eq 0 0))))) := by
        change ExC (firstFresh (liveLabels (env ++ [10]) (J_trans env.length ψ)))
          (chi (firstFresh (liveLabels (env ++ [10]) (J_trans env.length ψ)) :: (env ++ [10]))
            (.and (fDomE (env.length + 1) 0) (J_trans (env.length + 1) (.and (shift (eqOn (List.range (m + 1)))) (.eq 0 0))))) = _
        rw [hff]; simp only [chi, ← List.cons_append, chi_fDomE_head]
      rw [hchi, ← exCV_num V E hNE hM, ← andCV_num V E hNE hM] at hraw
      let target := (hilbSysV V E hNE hM).exC (numV V E hNE hM (11 + (m + 1))) (D_lblV V E hNE hM (11 + (m + 1)))
      have hEx : (hilbSysV V E hNE hM).ProvCtx (env.map (D_lblV V E hNE hM) ++ [C_emptyV V E hNE hM]) target := by
        refine (hilbSysV V E hNE hM).ctx_impE ?_ hraw
        exact (hilbSysV V E hNE hM).ex_imp_under (E0 := C_emptyV V E hNE hM) (v := numV V E hNE hM (11 + (m + 1)))
          (vac_C_empty V E hNE hM (11 + (m + 1)) (by omega)) (Γ := env.map (D_lblV V E hNE hM))
          (fun g hg => by
            rw [List.mem_map] at hg; obtain ⟨w, hw, rfl⟩ := hg
            rw [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw; rw [List.mem_range] at hu
            exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM (11 + (m + 1)) (u + 11) (by omega) (by omega) (by omega)))
          ((hilbSysV V E hNE hM).ctx_andE1 ((hilbSysV V E hNE hM).ctx_mem List.mem_cons_self))
      have helim : ∀ (L : List Nat), L.Nodup → (∀ u, u ∈ L → u ≤ m) →
          (hilbSysV V E hNE hM).ProvCtx (L.map (fun u => D_lblV V E hNE hM (11 + u)) ++ [C_emptyV V E hNE hM]) target →
          (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM] target := by
        intro L
        induction L with
        | nil => intro _ _ h; exact h
        | cons u us ihL =>
          intro hnd hleL hctx; rw [List.nodup_cons] at hnd
          have hule : u ≤ m := hleL u List.mem_cons_self
          have hvT : (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM (11 + u)) target :=
            (hilbSysV V E hNE hM).vacUnder_ex (vac_C_empty V E hNE hM (11 + u) (by omega))
              (vac_C_empty V E hNE hM (11 + (m + 1)) (by omega))
              (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM (11 + u) (11 + (m + 1)) (by omega) (by omega) (by omega)))
          exact ihL hnd.2 (fun u' hu' => hleL u' (List.mem_cons_of_mem _ hu'))
            ((hilbSysV V E hNE hM).ex_elim_under (vac_C_empty V E hNE hM (11 + u) (by omega))
              (fun g hg => by
                rw [List.mem_map] at hg; obtain ⟨u', hu', rfl⟩ := hg
                have hne : u ≠ u' := fun h => hnd.1 (h ▸ hu')
                exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM (11 + u) (11 + u') (by omega) (by omega) (by omega)))
              hvT
              ((hilbSysV V E hNE hM).ctx_wk (fun x hx => by cases hx with | head => exact List.mem_append_right _ List.mem_cons_self | tail _ h => cases h)
                (ih u hule))
              hctx)
      have hmapEq : env.map (D_lblV V E hNE hM) = (List.range (m + 1)).map (fun u => D_lblV V E hNE hM (11 + u)) := by
        simp only [env, List.map_map]
        apply List.map_congr_left
        intro u _
        dsimp only [Function.comp]
        rw [Nat.add_comm]
      rw [hmapEq] at hEx
      exact helim (List.range (m + 1)) List.nodup_range (fun u hu => by rw [List.mem_range] at hu; omega) hEx

private theorem ex_D_lbl (w : Nat) (hw : 11 ≤ w) :
    (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).exC (numV V E hNE hM w) (D_lblV V E hNE hM w)) := by
  simpa [show 11 + (w - 11) = w by omega] using ex_D_lbl_aux V E hNE hM (w - 11) (w - 11) (Nat.le_refl _)

private theorem zf_ex_eq (v w : Nat) (hv : 11 ≤ v) (hw : 11 ≤ w) (hne : v ≠ w) :
    (hilbSysV V E hNE hM).ProvCtx [D_lblV V E hNE hM w, C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).exC (numV V E hNE hM v) ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM v) (Eq_lblV V E hNE hM v w))) := by
  let base : List Nat := (List.range (v - 11)).map (· + 11)
  let env : List Nat := w :: base
  let ψ : Formula := .ex (.and (shift (eqOn (List.range env.length))) (.eq 0 1))
  have hψ_b : Bound ψ env.length :=
    ⟨bound_rename (eqOn (List.range env.length)) env.length (env.length + 1) Nat.succ
      (bound_eqOn _ _ (fun i hi => List.mem_range.mp hi)) (fun _ hi => Nat.succ_lt_succ hi),
     ⟨by omega, by simp [env]⟩⟩
  have hraw := zf_to_V_ctx V E hNE hM env
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h
      · exact hw
      · rw [List.mem_map] at h; obtain ⟨u, _, rfl⟩ := h; omega)
    ψ hψ_b (fun _ E' _ _ s => ⟨s 0, by rw [shift, eval_rename]; exact eval_eqOn E' _ _, rfl⟩)
  have hff : firstFresh (liveLabels (env ++ [10]) (J_trans env.length ψ)) = v := by
    apply firstFresh_exact _ v (by omega)
    · intro c hc1 hc2
      unfold liveLabels; rw [List.mem_filterMap]
      by_cases h10 : c = 10
      · subst h10
        refine ⟨env.length, List.mem_range.mpr (by simp), ?_⟩
        have hf : freeIn env.length (J_trans env.length ψ) = true := by
          simp only [ψ, J_trans, freeIn, Bool.or_eq_true]; exact Or.inl (freeIn_fDomE_e (env.length + 1) 0)
        rw [if_pos hf]; simp [List.getD_eq_getElem?_getD]
      · refine ⟨c - 11 + 1, List.mem_range.mpr (by simp [env, base]; omega), ?_⟩
        have hf : freeIn (c - 11 + 1) (J_trans env.length ψ) = true := by
          simp only [ψ, J_trans, freeIn, Bool.or_eq_true]; apply Or.inr; apply Or.inl
          rw [shift]
          have hsh := (provC_num_code_bridge.2.2.1 (eqOn (List.range env.length)) Nat.succ env.length).symm
          rw [hsh]
          exact freeIn_rename_mono _ Nat.succ (c - 11 + 1) (freeIn_J_trans_eqOn env.length _ (c - 11 + 1) (List.mem_range.mpr (by simp [env, base]; omega)))
        rw [if_pos hf]
        have hget : (env ++ [10]).getD (c - 11 + 1) 0 = c := by
          simp only [List.getD_eq_getElem?_getD, env, List.cons_append, List.getElem?_cons_succ]
          rw [List.getElem?_append_left (by simp [base]; omega)]
          simp only [base, List.getElem?_map, List.getElem?_range (by omega : c - 11 < v - 11)]
          simp; omega
        rw [hget]
    · intro hm; unfold liveLabels at hm; rw [List.mem_filterMap] at hm
      obtain ⟨i, hi, hs⟩ := hm; rw [List.mem_range, List.length_append, List.length_singleton] at hi
      split at hs
      · injection hs with hget
        by_cases hlt : i < env.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hget
          cases i with
          | zero => simp [env] at hget; exact hne hget.symm
          | succ j =>
            simp only [env, List.length_cons, base, List.length_map, List.length_range] at hlt
            simp only [env, List.getElem?_cons_succ, base, List.getElem?_map,
              List.getElem?_range (by omega : j < v - 11)] at hget
            simp at hget; omega
        · have hiEq : i = env.length := by omega
          rw [hiEq] at hget; simp [List.getD_eq_getElem?_getD] at hget; omega
      · cases hs
  have hchi : chi (env ++ [10]) (J_trans env.length ψ) =
      ExC v (AndC (D_lbl v) (AndC
        (chi (v :: env ++ [10]) (J_trans (env.length + 1) (shift (eqOn (List.range env.length)))))
        (Eq_lbl v w))) := by
    change ExC (firstFresh (liveLabels (env ++ [10]) (J_trans env.length ψ)))
      (chi (firstFresh (liveLabels (env ++ [10]) (J_trans env.length ψ)) :: (env ++ [10]))
        (.and (fDomE (env.length + 1) 0) (.and (J_trans (env.length + 1) (shift (eqOn (List.range env.length)))) (fEqE (env.length + 1) 0 1)))) = _
    rw [hff]; simp only [chi, ← List.cons_append, chi_fDomE_head]
    have hEq : chi (v :: env ++ [10]) (fEqE (env.length + 1) 0 1) = Eq_lbl v w := by
      have := chi_J_trans_pair (.eq 0 1) ⟨by omega, by omega⟩ (v :: env) 0 1 (by simp) (by simp [env])
      exact this
    rw [hEq]
  rw [hchi, ← exCV_num V E hNE hM, ← andCV_num V E hNE hM, ← andCV_num V E hNE hM] at hraw
  let target := (hilbSysV V E hNE hM).exC (numV V E hNE hM v) ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM v) (Eq_lblV V E hNE hM v w))
  have hEx : (hilbSysV V E hNE hM).ProvCtx (env.map (D_lblV V E hNE hM) ++ [C_emptyV V E hNE hM]) target := by
    refine (hilbSysV V E hNE hM).ctx_impE ?_ hraw
    refine (hilbSysV V E hNE hM).ex_imp_under (E0 := C_emptyV V E hNE hM) (v := numV V E hNE hM v)
      (vac_C_empty V E hNE hM v hv) (Γ := env.map (D_lblV V E hNE hM))
      (fun g hg => by
        rw [List.mem_map] at hg; obtain ⟨u, hu, rfl⟩ := hg
        have hne' : v ≠ u := by
          rcases List.mem_cons.mp hu with rfl | h
          · exact hne
          · rw [List.mem_map] at h; obtain ⟨t, ht, rfl⟩ := h; rw [List.mem_range] at ht; omega
        have hu11 : 11 ≤ u := by
          rcases List.mem_cons.mp hu with rfl | h
          · exact hw
          · rw [List.mem_map] at h; obtain ⟨t, _, rfl⟩ := h; omega
        exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM v u hv hu11 hne')) ?_
    exact (hilbSysV V E hNE hM).ctx_andI
      ((hilbSysV V E hNE hM).ctx_andE1 ((hilbSysV V E hNE hM).ctx_mem List.mem_cons_self))
      ((hilbSysV V E hNE hM).ctx_andE2 ((hilbSysV V E hNE hM).ctx_andE2 ((hilbSysV V E hNE hM).ctx_mem List.mem_cons_self)))
  let drop := (List.range (v - 11)).filter (fun t => t + 11 != w)
  have hEx' : (hilbSysV V E hNE hM).ProvCtx ((drop.map (fun t => D_lblV V E hNE hM (t + 11)) ++ [D_lblV V E hNE hM w]) ++ [C_emptyV V E hNE hM]) target := by
    refine (hilbSysV V E hNE hM).ctx_wk (fun x hx => ?_) hEx
    simp only [env, base, List.map_cons, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | ⟨u, ⟨t, ht, rfl⟩, rfl⟩ | rfl
    · exact Or.inl (Or.inr rfl)
    · by_cases heq : t + 11 = w
      · rw [heq]; exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl ⟨t, List.mem_filter.mpr ⟨ht, bne_iff_ne.mpr heq⟩, rfl⟩)
    · exact Or.inr rfl
  have hnd_drop : drop.Nodup := by
    have aux : ∀ (p : Nat → Bool) (l : List Nat), l.Nodup → (l.filter p).Nodup := by
      intro p l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro h; rw [List.nodup_cons] at h; rw [List.filter_cons]; split
        · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
        · exact ih h.2
    exact aux _ _ List.nodup_range
  have helim : ∀ (L : List Nat), L.Nodup → (∀ t, t ∈ L → t < v - 11 ∧ t + 11 ≠ w) →
      (hilbSysV V E hNE hM).ProvCtx ((L.map (fun t => D_lblV V E hNE hM (t + 11)) ++ [D_lblV V E hNE hM w]) ++ [C_emptyV V E hNE hM]) target →
      (hilbSysV V E hNE hM).ProvCtx [D_lblV V E hNE hM w, C_emptyV V E hNE hM] target := by
    intro L
    induction L with
    | nil => intro _ _ h; exact h
    | cons t ts ihL =>
      intro hnd hprop hctx; rw [List.nodup_cons] at hnd
      have ⟨htlt, htne⟩ := hprop t List.mem_cons_self
      have hvT : (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM (t + 11)) target :=
        (hilbSysV V E hNE hM).vacUnder_ex (vac_C_empty V E hNE hM (t + 11) (by omega)) (vac_C_empty V E hNE hM v hv)
          ((hilbSysV V E hNE hM).vacUnder_and (vac_C_empty V E hNE hM (t + 11) (by omega))
            (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM (t + 11) v (by omega) hv (by omega)))
            (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM (t + 11) v w (by omega) hv hw (by omega) htne)))
      exact ihL hnd.2 (fun t' ht' => hprop t' (List.mem_cons_of_mem _ ht'))
        ((hilbSysV V E hNE hM).ex_elim_under (vac_C_empty V E hNE hM (t + 11) (by omega))
          (fun g hg => by
            simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
            rcases hg with ⟨t', ht', rfl⟩ | rfl
            · have hne' : t ≠ t' := fun h => hnd.1 (h ▸ ht')
              exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM (t + 11) (t' + 11) (by omega) (by omega) (by omega))
            · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM (t + 11) w (by omega) hw htne))
          hvT
          ((hilbSysV V E hNE hM).ctx_wk (fun x hx => by cases hx with | head => exact List.mem_append_right _ List.mem_cons_self | tail _ h => cases h)
            (ex_D_lbl V E hNE hM (t + 11) (by omega)))
          hctx)
  exact helim drop hnd_drop (fun t ht => by simp only [drop, List.mem_filter, List.mem_range, bne_iff_ne] at ht; exact ht) hEx'

/-! ### Part 2B: `N11_props`, `IsNumV`, `HoldsAt`, and `BoxCodeV` -/

private theorem zf_empty_exists :
    (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).exC (numV V E hNE hM 11)
        ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM 11) (numCode11V V E hNE hM (numV V E hNE hM 0)))) := by
  have h := zf_to_V_ctx V E hNE hM [] (fun _ h => by cases h) (.ex (fEmpty 0)) (bound_fEmpty 0 1 (by omega))
    (fun V' E' hNE' hM' _ => by
      obtain ⟨z, hz, _⟩ := (internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.1
      exact ⟨z, (eval_fEmpty E' 0 _).mpr hz⟩)
  have hchi : chi [10] (J_trans 0 (.ex (fEmpty 0))) =
      ExC 11 (AndC (D_lbl 11) (chi [11, 10] (J_trans 1 (fNum 0 0)))) := by
    change ExC (firstFresh (liveLabels [10] (.ex (.and (fDomE 1 0) (J_trans 1 (fEmpty 0))))))
      (chi (firstFresh (liveLabels [10] (.ex (.and (fDomE 1 0) (J_trans 1 (fEmpty 0))))) :: [10])
        (.and (fDomE 1 0) (J_trans 1 (fEmpty 0)))) = _
    have hff : firstFresh (liveLabels [10] (.ex (.and (fDomE 1 0) (J_trans 1 (fEmpty 0))))) = 11 := by
      apply firstFresh_exact _ 11 (by omega)
      · intro c hc1 hc2
        have hc10 : c = 10 := by omega
        subst hc10
        unfold liveLabels; rw [List.mem_filterMap]
        refine ⟨0, List.mem_range.mpr (by simp), ?_⟩
        have hf : freeIn 0 (.ex (.and (fDomE 1 0) (J_trans 1 (fEmpty 0)))) = true := by
          simp only [freeIn, Bool.or_eq_true]; exact Or.inl (freeIn_fDomE_e 1 0)
        rw [if_pos hf]; rfl
      · intro hm; unfold liveLabels at hm; rw [List.mem_filterMap] at hm
        obtain ⟨i, hi, hs⟩ := hm; rw [List.mem_range] at hi; simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        split at hs <;> simp_all
    rw [hff]; rfl
  simp only [List.map_nil, List.nil_append, List.length_nil] at h
  rw [hchi, ← exCV_num V E hNE hM, ← andCV_num V E hNE hM, ← (numCodeV_std V E hNE hM 0).1] at h
  exact h

private theorem zf_succ_exists :
    (hilbSysV V E hNE hM).ProvCtx [D_lblV V E hNE hM 12, C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).exC (numV V E hNE hM 11)
        ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM 11) (S_lblV V E hNE hM 12 11))) := by
  have h := zf_to_V_ctx V E hNE hM [12] (fun x hx => by simp at hx; omega) (.ex (fSucc 1 0))
    (bound_fSucc 1 0 2 (by omega) (by omega))
    (fun V' E' _ hM' s => by
      have hpair := hM' fixedPair (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) s
      have hunion := hM' fixedUnion (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) s
      simp only [fixedPair, fixedUnion, eval, pushValue] at hpair hunion
      obtain ⟨sx, hsx⟩ := hpair (s 0) (s 0)
      obtain ⟨p, hp⟩ := hpair (s 0) sx
      obtain ⟨y, hy⟩ := hunion p
      refine ⟨y, (eval_fSucc E' 1 0 _).mpr fun z => ?_⟩
      simp only [pushValue]
      constructor
      · intro hz
        obtain ⟨w, hwp, hzw⟩ := (hy z).1 hz
        rcases (hp w).1 hwp with rfl | rfl
        · exact Or.inl hzw
        · rcases (hsx z).1 hzw with rfl | rfl <;> exact Or.inr rfl
      · rintro (hzx | rfl)
        · exact (hy z).2 ⟨s 0, (hp (s 0)).2 (Or.inl rfl), hzx⟩
        · exact (hy (s 0)).2 ⟨sx, (hp sx).2 (Or.inr rfl), (hsx (s 0)).2 (Or.inl rfl)⟩)
  have hchi : chi [12, 10] (J_trans 1 (.ex (fSucc 1 0))) =
      ExC 11 (AndC (D_lbl 11) (S_lbl 12 11)) := by
    change ExC (firstFresh (liveLabels [12, 10] (.ex (.and (fDomE 2 0) (J_trans 2 (fSucc 1 0))))))
      (chi (firstFresh (liveLabels [12, 10] (.ex (.and (fDomE 2 0) (J_trans 2 (fSucc 1 0))))) :: [12, 10])
        (.and (fDomE 2 0) (J_trans 2 (fSucc 1 0)))) = _
    have hff : firstFresh (liveLabels [12, 10] (.ex (.and (fDomE 2 0) (J_trans 2 (fSucc 1 0))))) = 11 := by
      apply firstFresh_exact _ 11 (by omega)
      · intro c hc1 hc2
        have hc10 : c = 10 := by omega
        subst hc10
        unfold liveLabels; rw [List.mem_filterMap]
        refine ⟨1, List.mem_range.mpr (by simp), ?_⟩
        have hf : freeIn 1 (.ex (.and (fDomE 2 0) (J_trans 2 (fSucc 1 0)))) = true := by
          simp only [freeIn, Bool.or_eq_true]; exact Or.inl (freeIn_fDomE_e 2 0)
        rw [if_pos hf]; rfl
      · intro hm; unfold liveLabels at hm; rw [List.mem_filterMap] at hm
        obtain ⟨i, hi, hs⟩ := hm; rw [List.mem_range] at hi; simp only [List.length_cons, List.length_nil] at hi
        match i with
        | 0 => split at hs <;> simp_all
        | 1 => split at hs <;> simp_all
        | _ + 2 => omega
    rw [hff]
    simp only [chi]
    have hD : chi [11, 12, 10] (fDomE 2 0) = D_lbl 11 := chi_fDomE_head 11 [12]
    have hS : chi [11, 12, 10] (J_trans 2 (fSucc 1 0)) = S_lbl 12 11 := by
      have hr : rename (fun i => if i = 0 then 1 else 0) (fSucc 0 1) = fSucc 1 0 := by simp [fSucc, fIff, rename, lift]
      rw [← hr]
      exact chi_J_trans_pair (fSucc 0 1) (bound_fSucc 0 1 2 (by omega) (by omega)) [11, 12] 1 0 (by simp) (by simp)
    rw [hD, hS]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h
  rw [hchi, ← exCV_num V E hNE hM, ← andCV_num V E hNE hM] at h
  exact h

private theorem ctx_vacUnder_and3 {E0 v a b c : NatV V E}
    (hE0 : (hilbSysV V E hNE hM).Vac v E0)
    (hab : (hilbSysV V E hNE hM).VacUnder E0 v ((hilbSysV V E hNE hM).andC a b))
    (hc : (hilbSysV V E hNE hM).VacUnder E0 v c) :
    (hilbSysV V E hNE hM).VacUnder E0 v ((hilbSysV V E hNE hM).andC a ((hilbSysV V E hNE hM).andC b c)) := by
  let S := hilbSysV V E hNE hM
  refine S.vacUnder_of_iff hE0 ?_ ?_ (S.vacUnder_and hE0 hab hc)
  · apply S.ctx_impI; apply S.ctx_with; intro mem
    have h0 := mem List.mem_cons_self
    exact S.ctx_andI (S.ctx_andE1 (S.ctx_andE1 h0)) (S.ctx_andI (S.ctx_andE2 (S.ctx_andE1 h0)) (S.ctx_andE2 h0))
  · apply S.ctx_impI; apply S.ctx_with; intro mem
    have h0 := mem List.mem_cons_self
    exact S.ctx_andI (S.ctx_andI (S.ctx_andE1 h0) (S.ctx_andE1 (S.ctx_andE2 h0))) (S.ctx_andE2 (S.ctx_andE2 h0))

private theorem ctx_eq_sym {Γ : List (NatV V E)} {a b : Nat} (ha11 : 11 ≤ a) (hb11 : 11 ≤ b)
    (heq : (hilbSysV V E hNE hM).ProvCtx Γ (Eq_lblV V E hNE hM a b))
    (ha : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM a))
    (hb : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM b))
    (hE : (hilbSysV V E hNE hM).ProvCtx Γ (C_emptyV V E hNE hM)) :
    (hilbSysV V E hNE hM).ProvCtx Γ (Eq_lblV V E hNE hM b a) :=
  (hilbSysV V E hNE hM).ctx_apply4 (zf_eq_sym V E hNE hM a b ha11 hb11) heq ha hb hE

private theorem ctx_eq_trans {Γ : List (NatV V E)} {a b c : Nat} (ha11 : 11 ≤ a) (hb11 : 11 ≤ b) (hc11 : 11 ≤ c)
    (h1 : (hilbSysV V E hNE hM).ProvCtx Γ (Eq_lblV V E hNE hM a b))
    (h2 : (hilbSysV V E hNE hM).ProvCtx Γ (Eq_lblV V E hNE hM b c))
    (ha : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM a))
    (hb : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM b))
    (hc : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM c))
    (hE : (hilbSysV V E hNE hM).ProvCtx Γ (C_emptyV V E hNE hM)) :
    (hilbSysV V E hNE hM).ProvCtx Γ (Eq_lblV V E hNE hM a c) :=
  (hilbSysV V E hNE hM).ctx_apply6 (zf_eq_trans V E hNE hM a b c ha11 hb11 hc11) h1 h2 ha hb hc hE

private theorem ctx_succ_congr_left {Γ : List (NatV V E)} {u v w : Nat} (hu11 : 11 ≤ u) (hv11 : 11 ≤ v) (hw11 : 11 ≤ w)
    (heq : (hilbSysV V E hNE hM).ProvCtx Γ (Eq_lblV V E hNE hM u v))
    (hs : (hilbSysV V E hNE hM).ProvCtx Γ (S_lblV V E hNE hM u w))
    (hu : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM u))
    (hv : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM v))
    (hw : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM w))
    (hE : (hilbSysV V E hNE hM).ProvCtx Γ (C_emptyV V E hNE hM)) :
    (hilbSysV V E hNE hM).ProvCtx Γ (S_lblV V E hNE hM v w) :=
  (hilbSysV V E hNE hM).ctx_apply6 (zf_succ_congr_left V E hNE hM u v w hu11 hv11 hw11) heq hs hu hv hw hE

private theorem ctx_succ_congr_right {Γ : List (NatV V E)} {u v w : Nat} (hu11 : 11 ≤ u) (hv11 : 11 ≤ v) (hw11 : 11 ≤ w)
    (heq : (hilbSysV V E hNE hM).ProvCtx Γ (Eq_lblV V E hNE hM u v))
    (hs : (hilbSysV V E hNE hM).ProvCtx Γ (S_lblV V E hNE hM w u))
    (hu : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM u))
    (hv : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM v))
    (hw : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM w))
    (hE : (hilbSysV V E hNE hM).ProvCtx Γ (C_emptyV V E hNE hM)) :
    (hilbSysV V E hNE hM).ProvCtx Γ (S_lblV V E hNE hM w v) :=
  (hilbSysV V E hNE hM).ctx_apply6 (zf_succ_congr_right V E hNE hM u v w hu11 hv11 hw11) heq hs hu hv hw hE

private theorem ctx_succ_uniq {Γ : List (NatV V E)} {a b c d : Nat} (ha11 : 11 ≤ a) (hb11 : 11 ≤ b) (hc11 : 11 ≤ c) (hd11 : 11 ≤ d)
    (heq : (hilbSysV V E hNE hM).ProvCtx Γ (Eq_lblV V E hNE hM a b))
    (hs1 : (hilbSysV V E hNE hM).ProvCtx Γ (S_lblV V E hNE hM a c))
    (hs2 : (hilbSysV V E hNE hM).ProvCtx Γ (S_lblV V E hNE hM b d))
    (ha : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM a))
    (hb : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM b))
    (hc : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM c))
    (hd : (hilbSysV V E hNE hM).ProvCtx Γ (D_lblV V E hNE hM d))
    (hE : (hilbSysV V E hNE hM).ProvCtx Γ (C_emptyV V E hNE hM)) :
    (hilbSysV V E hNE hM).ProvCtx Γ (Eq_lblV V E hNE hM c d) :=
  (hilbSysV V E hNE hM).ctx_apply8 (zf_succ_uniq V E hNE hM a b c d ha11 hb11 hc11 hd11) heq hs1 hs2 ha hb hc hd hE

private theorem step_equiv_helper (a b c : Nat) (ha : 11 ≤ a) (hb : 11 ≤ b) (hc : 11 ≤ c)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (na nb : NatV V E)
    (hvac_ba : (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM b)
      ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM a) na))
    (hvac_ab : (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM a)
      ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM b) nb))
    (_hvac_ca : (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM c) na)
    (hvac_cb : (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM c) nb)
    (hswap : (hilbSysV V E hNE hM).ProvCtx [Eq_lblV V E hNE hM a b, D_lblV V E hNE hM a, D_lblV V E hNE hM b, C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).ic na nb))
    (huniq : (hilbSysV V E hNE hM).ProvCtx [na, nb, D_lblV V E hNE hM a, D_lblV V E hNE hM b, C_emptyV V E hNE hM]
      (Eq_lblV V E hNE hM a b))
    (hex : (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).exC (numV V E hNE hM a) ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM a) na))) :
    let S := hilbSysV V E hNE hM
    let E0 := C_emptyV V E hNE hM
    let N_step := S.exC (numV V E hNE hM b) (S.andC (D_lblV V E hNE hM b) (S.andC nb (S_lblV V E hNE hM b a)))
    let Y := S.exC (numV V E hNE hM c) (S.andC (D_lblV V E hNE hM c)
      (S.andC (S.exC (numV V E hNE hM a) (S.andC (D_lblV V E hNE hM a) (S.andC na (Eq_lblV V E hNE hM a c)))) (S_lblV V E hNE hM c a)))
    S.VacUnder E0 (numV V E hNE hM b) Y ∧
    S.ProvCtx [D_lblV V E hNE hM a, D_lblV V E hNE hM b, nb, S_lblV V E hNE hM b a, E0] Y ∧
    S.ProvCtx [D_lblV V E hNE hM a, N_step, E0] Y ∧
    S.ProvCtx [D_lblV V E hNE hM a, Y, E0] N_step ∧
    S.VacUnder E0 (numV V E hNE hM b) (S.andC (D_lblV V E hNE hM a) N_step) ∧
    S.ProvCtx [D_lblV V E hNE hM a, D_lblV V E hNE hM b, nb, S_lblV V E hNE hM b a, E0] N_step := by
  intro S E0 N_step Y
  let Da := D_lblV V E hNE hM a
  let Db := D_lblV V E hNE hM b
  let Dc := D_lblV V E hNE hM c
  let inner := S.exC (numV V E hNE hM a) (S.andC Da (S.andC na (Eq_lblV V E hNE hM a c)))
  have hvac_b_inner : S.VacUnder E0 (numV V E hNE hM b) inner :=
    S.vacUnder_ex (vac_C_empty V E hNE hM b hb) (vac_C_empty V E hNE hM a ha)
      (ctx_vacUnder_and3 V E hNE hM (vac_C_empty V E hNE hM b hb) hvac_ba
        (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM b a c hb ha hc hab.symm hcb.symm)))
  have hvac_b_Y : S.VacUnder E0 (numV V E hNE hM b) Y :=
    S.vacUnder_ex (vac_C_empty V E hNE hM b hb) (vac_C_empty V E hNE hM c hc)
      (S.vacUnder_and (vac_C_empty V E hNE hM b hb)
        (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM b c hb hc hcb.symm))
        (S.vacUnder_and (vac_C_empty V E hNE hM b hb) hvac_b_inner
          (vac_to_vacUnder V E hNE hM (vac_S_lbl V E hNE hM b c a hb hc ha hcb.symm hab.symm))))
  have hvac_c_N : S.VacUnder E0 (numV V E hNE hM c) N_step :=
    S.vacUnder_ex (vac_C_empty V E hNE hM c hc) (vac_C_empty V E hNE hM b hb)
      (S.vacUnder_and (vac_C_empty V E hNE hM c hc)
        (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM c b hc hb hcb))
        (S.vacUnder_and (vac_C_empty V E hNE hM c hc) hvac_cb
          (vac_to_vacUnder V E hNE hM (vac_S_lbl V E hNE hM c b a hc hb ha hcb hca))))
  have hbody_to_Y : S.ProvCtx [Da, Db, nb, S_lblV V E hNE hM b a, E0] Y := by
    have himp : S.ProvCtx ([Da, Db, nb, S_lblV V E hNE hM b a] ++ [E0])
        (S.ic (S.exC (numV V E hNE hM c) (S.andC Dc (Eq_lblV V E hNE hM c b))) Y) := by
      refine S.ex_imp_under (vac_C_empty V E hNE hM c hc) (fun g hg => ?_) ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM c a hc ha hca)
        · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM c b hc hb hcb)
        · exact hvac_cb
        · exact vac_to_vacUnder V E hNE hM (vac_S_lbl V E hNE hM c b a hc hb ha hcb hca)
      · apply S.ctx_with; intro mem
        have h0 := mem List.mem_cons_self
        have hDc := S.ctx_andE1 h0
        have hEq_cb := S.ctx_andE2 h0
        have hDa := mem (List.mem_cons_of_mem _ List.mem_cons_self)
        have hDb := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hnb := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have hSba := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
        have hEq_bc := ctx_eq_sym V E hNE hM hc hb hEq_cb hDc hDb hE
        have hSca := ctx_succ_congr_left V E hNE hM hb hc ha hEq_bc hSba hDb hDc hDa hE
        have hinner : S.ProvCtx [S.andC Dc (Eq_lblV V E hNE hM c b), S.andC Db nb, E0] inner := by
          have himpA : S.ProvCtx ([S.andC Dc (Eq_lblV V E hNE hM c b), S.andC Db nb] ++ [E0])
              (S.ic (S.exC (numV V E hNE hM a) (S.andC Da na)) inner) := by
            refine S.ex_imp_under (vac_C_empty V E hNE hM a ha) (fun g hg => ?_) ?_
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact S.vacUnder_and (vac_C_empty V E hNE hM a ha)
                  (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM a c ha hc hca.symm))
                  (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM a c b ha hc hb hca.symm hab))
              · exact hvac_ab
            · apply S.ctx_with; intro memA
              have hA0 := memA List.mem_cons_self
              have hA1 := memA (List.mem_cons_of_mem _ List.mem_cons_self)
              have hA2 := memA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              have hE' := memA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              have hDa' := S.ctx_andE1 hA0; have hna' := S.ctx_andE2 hA0
              have hDc' := S.ctx_andE1 hA1; have hEq_cb' := S.ctx_andE2 hA1
              have hDb' := S.ctx_andE1 hA2; have hnb' := S.ctx_andE2 hA2
              have hEq_ab' := S.ctx_apply5 huniq hna' hnb' hDa' hDb' hE'
              have hEq_bc' := ctx_eq_sym V E hNE hM hc hb hEq_cb' hDc' hDb' hE'
              have hEq_ac' := ctx_eq_trans V E hNE hM ha hb hc hEq_ab' hEq_bc' hDa' hDb' hDc' hE'
              exact S.ctx_andI hDa' (S.ctx_andI hna' hEq_ac')
          exact S.ctx_impE himpA (S.ctx_wk (fun x hx => by simp at hx; subst hx; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hex)
        have hinner' := S.ctx_apply3 hinner h0 (S.ctx_andI hDb hnb) hE
        exact S.ctx_andI hDc (S.ctx_andI hinner' hSca)
    apply S.ctx_with; intro mem
    have hDb := mem (List.mem_cons_of_mem _ List.mem_cons_self)
    have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    exact S.ctx_impE himp (S.ctx_apply2 (zf_ex_eq V E hNE hM c b hc hb hcb) hDb hE)
  have hN_to_Y : S.ProvCtx [Da, N_step, E0] Y := by
    have hswapCtx : S.ProvCtx (N_step :: ([Da] ++ [E0])) Y := by
      refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM b) (Γ := [Da])
        (vac_C_empty V E hNE hM b hb)
        (fun g hg => by simp at hg; subst hg; exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM b a hb ha hab.symm))
        hvac_b_Y ?_
      apply S.ctx_with; intro mem
      have h0 := mem List.mem_cons_self
      have hDa := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact S.ctx_apply5 hbody_to_Y hDa (S.ctx_andE1 h0) (S.ctx_andE1 (S.ctx_andE2 h0)) (S.ctx_andE2 (S.ctx_andE2 h0)) hE
    apply S.ctx_with; intro mem
    exact S.ctx_apply3 hswapCtx (mem (List.mem_cons_of_mem _ List.mem_cons_self)) (mem List.mem_cons_self)
      (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hY_to_N : S.ProvCtx [Da, Y, E0] N_step := by
    have hswapCtx : S.ProvCtx (Y :: ([Da] ++ [E0])) N_step := by
      refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM c) (Γ := [Da])
        (vac_C_empty V E hNE hM c hc)
        (fun g hg => by simp at hg; subst hg; exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM c a hc ha hca))
        hvac_c_N ?_
      have hstep : S.ProvCtx ([Dc, inner, S_lblV V E hNE hM c a, Da] ++ [E0]) N_step := by
        have himp : S.ProvCtx ([Dc, inner, S_lblV V E hNE hM c a, Da] ++ [E0])
            (S.ic (S.exC (numV V E hNE hM b) (S.andC Db (Eq_lblV V E hNE hM b c))) N_step) := by
          refine S.ex_imp_under (vac_C_empty V E hNE hM b hb) (fun g hg => ?_) ?_
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl
            · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM b c hb hc hcb.symm)
            · exact hvac_b_inner
            · exact vac_to_vacUnder V E hNE hM (vac_S_lbl V E hNE hM b c a hb hc ha hcb.symm hab.symm)
            · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM b a hb ha hab.symm)
          · apply S.ctx_with; intro mem
            have h0 := mem List.mem_cons_self
            have hDb' := S.ctx_andE1 h0; have hEq_bc' := S.ctx_andE2 h0
            have hDc' := mem (List.mem_cons_of_mem _ List.mem_cons_self)
            have hinner' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hSca' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            have hDa' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            have hE' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
            have hEq_cb' := ctx_eq_sym V E hNE hM hb hc hEq_bc' hDb' hDc' hE'
            have hSba' := ctx_succ_congr_left V E hNE hM hc hb ha hEq_cb' hSca' hDc' hDb' hDa' hE'
            have hnb' : S.ProvCtx [inner, Db, Eq_lblV V E hNE hM b c, Dc, E0] (S.andC Db nb) := by
              refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM a) (Γ := [Db, Eq_lblV V E hNE hM b c, Dc])
                (vac_C_empty V E hNE hM a ha)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl
                  · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM a b ha hb hab)
                  · exact vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM a b c ha hb hc hab hca.symm)
                  · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM a c ha hc hca.symm))
                hvac_ab ?_
              apply S.ctx_with; intro mem2
              have h20 := mem2 List.mem_cons_self
              have hDa2 := S.ctx_andE1 h20; have hna2 := S.ctx_andE1 (S.ctx_andE2 h20); have hEq_ac2 := S.ctx_andE2 (S.ctx_andE2 h20)
              have hDb2 := mem2 (List.mem_cons_of_mem _ List.mem_cons_self)
              have hEq_bc2 := mem2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              have hDc2 := mem2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              have hE2 := mem2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
              have hEq_cb2 := ctx_eq_sym V E hNE hM hb hc hEq_bc2 hDb2 hDc2 hE2
              have hEq_ab2 := ctx_eq_trans V E hNE hM ha hc hb hEq_ac2 hEq_cb2 hDa2 hDc2 hDb2 hE2
              have hnb2 := S.ctx_impE (S.ctx_apply4 hswap hEq_ab2 hDa2 hDb2 hE2) hna2
              exact S.ctx_andI hDb2 hnb2
            exact S.ctx_andI hDb' (S.ctx_andI (S.ctx_andE2 (S.ctx_apply5 hnb' hinner' hDb' hEq_bc' hDc' hE')) hSba')
        apply S.ctx_with; intro mem
        exact S.ctx_impE himp (S.ctx_apply2 (zf_ex_eq V E hNE hM b c hb hc hcb.symm) (mem List.mem_cons_self)
          (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      apply S.ctx_with; intro mem
      have h0 := mem List.mem_cons_self
      exact S.ctx_apply5 hstep (S.ctx_andE1 h0) (S.ctx_andE1 (S.ctx_andE2 h0)) (S.ctx_andE2 (S.ctx_andE2 h0))
        (mem (List.mem_cons_of_mem _ List.mem_cons_self)) (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    apply S.ctx_with; intro mem
    exact S.ctx_apply3 hswapCtx (mem (List.mem_cons_of_mem _ List.mem_cons_self)) (mem List.mem_cons_self)
      (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hvac_b_DaN : S.VacUnder E0 (numV V E hNE hM b) (S.andC Da N_step) := by
    refine S.vacUnder_of_iff (vac_C_empty V E hNE hM b hb) ?_ ?_
      (S.vacUnder_and (vac_C_empty V E hNE hM b hb) (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM b a hb ha hab.symm)) hvac_b_Y)
    · apply S.ctx_impI; apply S.ctx_with; intro mem
      have h0 := mem List.mem_cons_self; have hE := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      exact S.ctx_andI (S.ctx_andE1 h0) (S.ctx_apply3 hY_to_N (S.ctx_andE1 h0) (S.ctx_andE2 h0) hE)
    · apply S.ctx_impI; apply S.ctx_with; intro mem
      have h0 := mem List.mem_cons_self; have hE := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      exact S.ctx_andI (S.ctx_andE1 h0) (S.ctx_apply3 hN_to_Y (S.ctx_andE1 h0) (S.ctx_andE2 h0) hE)
  have hbody_to_N : S.ProvCtx [Da, Db, nb, S_lblV V E hNE hM b a, E0] N_step := by
    apply S.ctx_with; intro mem
    exact S.ctx_apply3 hY_to_N (mem List.mem_cons_self) hbody_to_Y
      (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  exact ⟨hvac_b_Y, hbody_to_Y, hN_to_Y, hY_to_N, hvac_b_DaN, hbody_to_N⟩

private theorem N11_props (k : NatV V E) :
    let S := hilbSysV V E hNE hM
    let E0 := C_emptyV V E hNE hM
    S.VacUnder E0 (numV V E hNE hM 12) (S.andC (D_lblV V E hNE hM 11) (numCode11V V E hNE hM k)) ∧
    S.VacUnder E0 (numV V E hNE hM 11) (S.andC (D_lblV V E hNE hM 12) (numCode12V V E hNE hM k)) ∧
    S.ProvCtx [Eq_lblV V E hNE hM 11 12, D_lblV V E hNE hM 11, D_lblV V E hNE hM 12, E0]
      (S.iffC (numCode11V V E hNE hM k) (numCode12V V E hNE hM k)) ∧
    S.ProvCtx [numCode11V V E hNE hM k, numCode12V V E hNE hM k, D_lblV V E hNE hM 11, D_lblV V E hNE hM 12, E0]
      (Eq_lblV V E hNE hM 11 12) ∧
    S.ProvCtx [E0] (S.exC (numV V E hNE hM 11) (S.andC (D_lblV V E hNE hM 11) (numCode11V V E hNE hM k))) := by
  let S := hilbSysV V E hNE hM
  let E0 := C_emptyV V E hNE hM
  let D11 := D_lblV V E hNE hM 11
  let D12 := D_lblV V E hNE hM 12
  let Eq12 := Eq_lblV V E hNE hM 11 12
  let v11 := numV V E hNE hM 11
  let v12 := numV V E hNE hM 12
  let params : Nat → V := fun i =>
    if i < 8 then psParams V E hNE hM i
    else if i = 8 then v11.val
    else if i = 9 then v12.val
    else if i = 10 then E0.val
    else if i = 11 then D11.val
    else if i = 12 then D12.val
    else Eq12.val
  let fC1 : Formula := .ex (.and (fCalcAndC 15 2 0) (fVacUnder 14 13 0))
  let fC2 : Formula := .ex (.and (fCalcAndC 16 1 0) (fVacUnder 14 12 0))
  let fC3 : Formula := .ex (.and (fCalcIffC 2 1 0) (fProvCtx [17, 15, 16, 14] 0))
  let fC4 : Formula := fProvCtx [1, 0, 14, 15, 13] 16
  let fC5 : Formula := .ex (.ex (.and (fCalcAndC 16 3 1) (.and (fCalcExC 13 1 0) (fProvCtx [15] 0))))
  let φ : Formula := .ex (.ex (.and (fPairForm V E hNE hM) (.and fC1 (.and fC2 (.and fC3 (.and fC4 fC5))))))
  have hspec : ∀ x : NatV V E,
      eval E φ (pushValue params x.val) ↔
        S.VacUnder E0 v12 (S.andC D11 (numCode11V V E hNE hM x)) ∧
        S.VacUnder E0 v11 (S.andC D12 (numCode12V V E hNE hM x)) ∧
        S.ProvCtx [Eq12, D11, D12, E0] (S.iffC (numCode11V V E hNE hM x) (numCode12V V E hNE hM x)) ∧
        S.ProvCtx [numCode11V V E hNE hM x, numCode12V V E hNE hM x, D11, D12, E0] Eq12 ∧
        S.ProvCtx [E0] (S.exC v11 (S.andC D11 (numCode11V V E hNE hM x))) := by
    intro x
    let n11 := numCode11V V E hNE hM x
    let n12 := numCode12V V E hNE hM x
    have hP : ∀ r11 r12,
        eval E (fPairForm V E hNE hM) (pushValue (pushValue (pushValue params x.val) r11) r12) ↔
        NatObject E r11 ∧ NatObject E r12 ∧ r11 = n11.val ∧ r12 = n12.val := by
      intro r11 r12
      rw [eval_congr_bound E (fPairForm V E hNE hM) 11 _ (pushValue (pushValue (pushValue (psParams V E hNE hM) x.val) r11) r12)
        (fPairForm_bound V E hNE hM) (fun i hi => by
          match i with
          | 0 => rfl | 1 => rfl | 2 => rfl
          | j + 3 => simp only [pushValue, params]; rw [if_pos (by omega)])]
      exact fPairForm_iff V E hNE hM x r11 r12
    have hbody :
        let s2 := pushValue (pushValue (pushValue params x.val) n11.val) n12.val
        eval E (.and fC1 (.and fC2 (.and fC3 (.and fC4 fC5)))) s2 ↔
          S.VacUnder E0 v12 (S.andC D11 n11) ∧ S.VacUnder E0 v11 (S.andC D12 n12) ∧
          S.ProvCtx [Eq12, D11, D12, E0] (S.iffC n11 n12) ∧
          S.ProvCtx [n11, n12, D11, D12, E0] Eq12 ∧
          S.ProvCtx [E0] (S.exC v11 (S.andC D11 n11)) := by
      intro s2
      have h1 : eval E fC1 s2 ↔ S.VacUnder E0 v12 (S.andC D11 n11) := by
        simp only [fC1, eval]
        constructor
        · rintro ⟨w, hw, hv⟩
          have hw' := (eval_fCalcAndC V E hNE hM 15 2 0 (pushValue s2 w) D11 n11 rfl rfl).mp hw
          exact (eval_fVacUnder V E hNE hM 14 13 0 (pushValue s2 w) E0 v12 (S.andC D11 n11) rfl rfl hw').mp hv
        · intro hv
          exact ⟨(S.andC D11 n11).val,
            (eval_fCalcAndC V E hNE hM 15 2 0 _ D11 n11 rfl rfl).mpr rfl,
            (eval_fVacUnder V E hNE hM 14 13 0 _ E0 v12 (S.andC D11 n11) rfl rfl rfl).mpr hv⟩
      have h2 : eval E fC2 s2 ↔ S.VacUnder E0 v11 (S.andC D12 n12) := by
        simp only [fC2, eval]
        constructor
        · rintro ⟨w, hw, hv⟩
          have hw' := (eval_fCalcAndC V E hNE hM 16 1 0 (pushValue s2 w) D12 n12 rfl rfl).mp hw
          exact (eval_fVacUnder V E hNE hM 14 12 0 (pushValue s2 w) E0 v11 (S.andC D12 n12) rfl rfl hw').mp hv
        · intro hv
          exact ⟨(S.andC D12 n12).val,
            (eval_fCalcAndC V E hNE hM 16 1 0 _ D12 n12 rfl rfl).mpr rfl,
            (eval_fVacUnder V E hNE hM 14 12 0 _ E0 v11 (S.andC D12 n12) rfl rfl rfl).mpr hv⟩
      have h3 : eval E fC3 s2 ↔ S.ProvCtx [Eq12, D11, D12, E0] (S.iffC n11 n12) := by
        simp only [fC3, eval]
        constructor
        · rintro ⟨w, hw, hp⟩
          have hw' := (eval_fCalcIffC V E hNE hM 2 1 0 (pushValue s2 w) n11 n12 rfl rfl).mp hw
          exact (eval_fProvCtx V E hNE hM [17, 15, 16, 14] [Eq12, D11, D12, E0] 0 (pushValue s2 w) (S.iffC n11 n12) rfl hw').mp hp
        · intro hp
          exact ⟨(S.iffC n11 n12).val,
            (eval_fCalcIffC V E hNE hM 2 1 0 _ n11 n12 rfl rfl).mpr rfl,
            (eval_fProvCtx V E hNE hM [17, 15, 16, 14] [Eq12, D11, D12, E0] 0 _ (S.iffC n11 n12) rfl rfl).mpr hp⟩
      have h4 : eval E fC4 s2 ↔ S.ProvCtx [n11, n12, D11, D12, E0] Eq12 :=
        eval_fProvCtx V E hNE hM [1, 0, 14, 15, 13] [n11, n12, D11, D12, E0] 16 s2 Eq12 rfl rfl
      have h5 : eval E fC5 s2 ↔ S.ProvCtx [E0] (S.exC v11 (S.andC D11 n11)) := by
        simp only [fC5, eval]
        constructor
        · rintro ⟨a, e, ha, he, hp⟩
          have ha' := (eval_fCalcAndC V E hNE hM 16 3 1 (pushValue (pushValue s2 a) e) D11 n11 rfl rfl).mp ha
          have he' := (eval_fCalcExC V E hNE hM 13 1 0 (pushValue (pushValue s2 a) e) v11 (S.andC D11 n11) rfl ha').mp he
          exact (eval_fProvCtx V E hNE hM [15] [E0] 0 (pushValue (pushValue s2 a) e) (S.exC v11 (S.andC D11 n11)) rfl he').mp hp
        · intro hp
          exact ⟨(S.andC D11 n11).val, (S.exC v11 (S.andC D11 n11)).val,
            (eval_fCalcAndC V E hNE hM 16 3 1 _ D11 n11 rfl rfl).mpr rfl,
            (eval_fCalcExC V E hNE hM 13 1 0 _ v11 (S.andC D11 n11) rfl rfl).mpr rfl,
            (eval_fProvCtx V E hNE hM [15] [E0] 0 _ (S.exC v11 (S.andC D11 n11)) rfl rfl).mpr hp⟩
      simp only [eval, h1, h2, h3, h4, h5]
    simp only [φ, eval]
    constructor
    · rintro ⟨r11, r12, hp, hb⟩
      obtain ⟨_, _, rfl, rfl⟩ := (hP r11 r12).mp hp
      exact hbody.mp hb
    · intro h
      exact ⟨n11.val, n12.val, (hP n11.val n12.val).mpr ⟨n11.2, n12.2, rfl, rfl⟩, hbody.mpr h⟩
  have hbase : ∀ z, Empty E z → eval E φ (pushValue params z) := by
    intro z hz
    have hz0 : z = (numV V E hNE hM 0).val := empty_uniq V E hNE hM hz (numV_spec V E hNE hM 0)
    rw [hz0, hspec (numV V E hNE hM 0)]
    have ⟨hstd11, hstd12⟩ := numCodeV_std V E hNE hM 0
    have ⟨hchi11, hchi12⟩ := chi_fEmpty_two 11 12
    refine ⟨?_, ?_, ?_, ?_, zf_empty_exists V E hNE hM⟩
    · rw [hstd11]
      exact S.vacUnder_and (vac_C_empty V E hNE hM 12 (by omega))
        (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 12 11 (by omega) (by omega) (by omega)))
        (vac_to_vacUnder V E hNE hM (vac_chi V E hNE hM [11, 10] (fun x hx => by simp at hx; omega)
          (J_trans 1 (fNum 0 0)) (provC_num_code_bridge.2.2.2.1 (fEmpty 0) 1 2 (bound_fEmpty 0 2 (by omega)) (by omega))
          12 (by omega) (by simp)))
    · rw [hstd12]
      exact S.vacUnder_and (vac_C_empty V E hNE hM 11 (by omega))
        (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 12 (by omega) (by omega) (by omega)))
        (vac_to_vacUnder V E hNE hM (vac_chi V E hNE hM [12, 10] (fun x hx => by simp at hx; omega)
          (J_trans 1 (fNum 0 0)) (provC_num_code_bridge.2.2.2.1 (fEmpty 0) 1 2 (bound_fEmpty 0 2 (by omega)) (by omega))
          11 (by omega) (by simp)))
    · have h := zf_to_V_ctx V E hNE hM [11, 12] (fun x hx => by simp at hx; omega)
        (.imp (.eq 0 1) (fIff (fEmpty 0) (fEmpty 1)))
        ⟨⟨by simp, by simp⟩, ⟨bound_fEmpty 0 2 (by omega), bound_fEmpty 1 2 (by omega)⟩, ⟨bound_fEmpty 1 2 (by omega), bound_fEmpty 0 2 (by omega)⟩⟩
        (fun _ E' _ _ s heq => by have h01 : s 0 = s 1 := heq; simp only [fIff, eval, eval_fEmpty, h01]; exact ⟨id, id⟩)
      simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, fIff, J_trans, chi] at h
      have hEq : chi [11, 12, 10] (fEqE 2 0 1) = Eq_lbl 11 12 := rfl
      rw [hEq, hchi11, hchi12, ← icV_num V E hNE hM, ← andCV_num V E hNE hM, ← icV_num V E hNE hM, ← icV_num V E hNE hM, ← hstd11, ← hstd12] at h
      exact S.ctx_impE_head h
    · have h := zf_to_V_ctx V E hNE hM [11, 12] (fun x hx => by simp at hx; omega)
        (.imp (fEmpty 0) (.imp (fEmpty 1) (.eq 0 1)))
        ⟨bound_fEmpty 0 2 (by omega), bound_fEmpty 1 2 (by omega), ⟨by simp, by simp⟩⟩
        (fun V' E' hNE' hM' s h0 h1 => by
          rw [eval_fEmpty] at h0 h1
          exact (internal_calc_arith_sys V' E' hNE' hM').2.2.2.2.1.2.1 (s 0) (s 1) h0 h1)
      simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, J_trans, chi] at h
      have hEq : chi [11, 12, 10] (fEqE 2 0 1) = Eq_lbl 11 12 := rfl
      rw [hEq, hchi11, hchi12, ← icV_num V E hNE hM, ← icV_num V E hNE hM, ← hstd11, ← hstd12] at h
      exact S.ctx_impE_head2 h
  have hstep : ∀ x x', NatObject E x → Succ E x x' → eval E φ (pushValue params x) → eval E φ (pushValue params x') := by
    intro x x' hx hsx hih
    let xV : NatV V E := ⟨x, hx⟩
    have hx' : NatObject E x' := by
      obtain ⟨b, hb, hbn⟩ := succ_exists V E hNE hM hx
      exact (succ_uniq V E hNE hM hsx hb).symm ▸ hbn
    let x'V : NatV V E := ⟨x', hx'⟩
    obtain ⟨ih_v12, ih_v11, ih_iff, ih_uniq, ih_ex11⟩ := (hspec xV).mp hih
    rw [hspec x'V]
    let n11 := numCode11V V E hNE hM xV
    let n12 := numCode12V V E hNE hM xV
    let n11' := numCode11V V E hNE hM x'V
    let n12' := numCode12V V E hNE hM x'V
    have ⟨hn11', hn12'⟩ := numCodeV_succ V E hNE hM xV x'V hsx
    have ih_11_to_12 : S.ProvCtx [Eq12, D11, D12, E0] (S.ic n11 n12) := S.ctx_andE1 ih_iff
    have ih_12_to_11 : S.ProvCtx [Eq_lblV V E hNE hM 12 11, D12, D11, E0] (S.ic n12 n11) := by
      apply S.ctx_with; intro mem
      have h0 := mem List.mem_cons_self
      have hD12 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hD11 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      exact S.ctx_andE2 (S.ctx_apply4 ih_iff (ctx_eq_sym V E hNE hM (by omega) (by omega) h0 hD12 hD11 hE) hD11 hD12 hE)
    have ih_uniq_sym : S.ProvCtx [n12, n11, D12, D11, E0] (Eq_lblV V E hNE hM 12 11) := by
      apply S.ctx_with; intro mem
      have hn12 := mem List.mem_cons_self
      have hn11 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hD12 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hD11 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      exact ctx_eq_sym V E hNE hM (by omega) (by omega) (S.ctx_apply5 ih_uniq hn11 hn12 hD11 hD12 hE) hD11 hD12 hE
    have ih_ex12 : S.ProvCtx [E0] (S.exC v12 (S.andC D12 n12)) := by
      refine S.ex_elim_under (E0 := E0) (v := v11) (Γ := []) (vac_C_empty V E hNE hM 11 (by omega))
        (fun _ h => by cases h)
        (S.vacUnder_ex (vac_C_empty V E hNE hM 11 (by omega)) (vac_C_empty V E hNE hM 12 (by omega)) ih_v11)
        ih_ex11 ?_
      have himp : S.ProvCtx ([S.andC D11 n11] ++ [E0])
          (S.ic (S.exC v12 (S.andC D12 (Eq_lblV V E hNE hM 12 11))) (S.exC v12 (S.andC D12 n12))) := by
        refine S.ex_imp_under (vac_C_empty V E hNE hM 12 (by omega))
          (fun g hg => by simp at hg; subst hg; exact ih_v12) ?_
        apply S.ctx_with; intro mem
        have h0 := mem List.mem_cons_self; have h1 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
        have hE' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hD12' := S.ctx_andE1 h0; have hEq21' := S.ctx_andE2 h0
        have hD11' := S.ctx_andE1 h1; have hn11' := S.ctx_andE2 h1
        have hEq12' := ctx_eq_sym V E hNE hM (by omega) (by omega) hEq21' hD12' hD11' hE'
        exact S.ctx_andI hD12' (S.ctx_impE (S.ctx_apply4 ih_11_to_12 hEq12' hD11' hD12' hE') hn11')
      apply S.ctx_with; intro mem
      exact S.ctx_impE himp (S.ctx_apply2 (zf_ex_eq V E hNE hM 12 11 (by omega) (by omega) (by omega))
        (S.ctx_andE1 (mem List.mem_cons_self)) (mem (List.mem_cons_of_mem _ List.mem_cons_self)))
    have ⟨hv13_11, hv13_12⟩ := N11_vac_ge13 V E hNE hM 13 (by omega) xV
    have ⟨hv14_11, hv14_12⟩ := N11_vac_ge13 V E hNE hM 14 (by omega) xV
    have ⟨_, _, hN11_Y11, _, hvac12_D11n11', hbody_N11'⟩ :=
      step_equiv_helper V E hNE hM 11 12 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        n11 n12 ih_v12 ih_v11 hv13_11 hv13_12 ih_11_to_12 ih_uniq ih_ex11
    have ⟨_, _, hN12_Y12, _, hvac11_D12n12', hbody_N12'⟩ :=
      step_equiv_helper V E hNE hM 12 11 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        n12 n11 ih_v11 ih_v12 hv14_12 hv14_11 ih_12_to_11 ih_uniq_sym ih_ex12
    rw [← hn11'] at hN11_Y11 hvac12_D11n11' hbody_N11'
    rw [← hn12'] at hN12_Y12 hvac11_D12n12' hbody_N12'
    have ⟨hv13_11', hv13_12'⟩ := N11_vac_ge13 V E hNE hM 13 (by omega) x'V
    have ⟨hv14_11', hv14_12'⟩ := N11_vac_ge13 V E hNE hM 14 (by omega) x'V
    let Y11 := S.exC (numV V E hNE hM 13) (S.andC (D_lblV V E hNE hM 13)
      (S.andC (S.exC v11 (S.andC D11 (S.andC n11 (Eq_lblV V E hNE hM 11 13)))) (S_lblV V E hNE hM 13 11)))
    let Y12 := S.exC (numV V E hNE hM 14) (S.andC (D_lblV V E hNE hM 14)
      (S.andC (S.exC v12 (S.andC D12 (S.andC n12 (Eq_lblV V E hNE hM 12 14)))) (S_lblV V E hNE hM 14 12)))
    have hfwd : S.ProvCtx [Eq12, D11, D12, E0] (S.ic n11' n12') := by
      have hY11_n12' : S.ProvCtx [Y11, Eq12, D11, D12, E0] n12' := by
        refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 13) (Γ := [Eq12, D11, D12])
          (vac_C_empty V E hNE hM 13 (by omega))
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 13 11 12 (by omega) (by omega) (by omega) (by omega) (by omega))
            · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 13 11 (by omega) (by omega) (by omega))
            · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 13 12 (by omega) (by omega) (by omega)))
          hv13_12' ?_
        have hsub : S.ProvCtx [S.exC v11 (S.andC D11 (S.andC n11 (Eq_lblV V E hNE hM 11 13))), D_lblV V E hNE hM 13, S_lblV V E hNE hM 13 12, D12, E0] (S.andC D12 n12') := by
          refine S.ex_elim_head_under (E0 := E0) (v := v11) (Γ := [D_lblV V E hNE hM 13, S_lblV V E hNE hM 13 12, D12])
            (vac_C_empty V E hNE hM 11 (by omega))
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 13 (by omega) (by omega) (by omega))
              · exact vac_to_vacUnder V E hNE hM (vac_S_lbl V E hNE hM 11 13 12 (by omega) (by omega) (by omega) (by omega) (by omega))
              · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 12 (by omega) (by omega) (by omega)))
            hvac11_D12n12' ?_
          apply S.ctx_with; intro mem
          have h0 := mem List.mem_cons_self
          have hD11' := S.ctx_andE1 h0; have hn11' := S.ctx_andE1 (S.ctx_andE2 h0); have hEq11_13' := S.ctx_andE2 (S.ctx_andE2 h0)
          have hD13' := mem (List.mem_cons_of_mem _ List.mem_cons_self)
          have hS13_12' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have hD12' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hE' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          have hEq13_11' := ctx_eq_sym V E hNE hM (by omega) (by omega) hEq11_13' hD11' hD13' hE'
          have hS11_12' := ctx_succ_congr_left V E hNE hM (by omega) (by omega) (by omega) hEq13_11' hS13_12' hD13' hD11' hD12' hE'
          exact S.ctx_andI hD12' (S.ctx_apply5 hbody_N12' hD12' hD11' hn11' hS11_12' hE')
        apply S.ctx_with; intro mem
        have h0 := mem List.mem_cons_self
        have hD13 := S.ctx_andE1 h0; have hIn11 := S.ctx_andE1 (S.ctx_andE2 h0); have hS13_11 := S.ctx_andE2 (S.ctx_andE2 h0)
        have hEq12 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
        have hD11 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hD12 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        have hS13_12 := ctx_succ_congr_right V E hNE hM (by omega) (by omega) (by omega) hEq12 hS13_11 hD11 hD12 hD13 hE
        exact S.ctx_andE2 (S.ctx_apply5 hsub hIn11 hD13 hS13_12 hD12 hE)
      apply S.ctx_impI; apply S.ctx_with; intro mem
      have hn11p := mem List.mem_cons_self
      have hEq12 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hD11 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hD12 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      exact S.ctx_apply5 hY11_n12' (S.ctx_apply3 hN11_Y11 hD11 hn11p hE) hEq12 hD11 hD12 hE
    have hbwd : S.ProvCtx [Eq12, D11, D12, E0] (S.ic n12' n11') := by
      have hY12_n11' : S.ProvCtx [Y12, Eq12, D11, D12, E0] n11' := by
        refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 14) (Γ := [Eq12, D11, D12])
          (vac_C_empty V E hNE hM 14 (by omega))
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 14 11 12 (by omega) (by omega) (by omega) (by omega) (by omega))
            · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 14 11 (by omega) (by omega) (by omega))
            · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 14 12 (by omega) (by omega) (by omega)))
          hv14_11' ?_
        have hsub : S.ProvCtx [S.exC v12 (S.andC D12 (S.andC n12 (Eq_lblV V E hNE hM 12 14))), D_lblV V E hNE hM 14, S_lblV V E hNE hM 14 11, D11, E0] (S.andC D11 n11') := by
          refine S.ex_elim_head_under (E0 := E0) (v := v12) (Γ := [D_lblV V E hNE hM 14, S_lblV V E hNE hM 14 11, D11])
            (vac_C_empty V E hNE hM 12 (by omega))
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 12 14 (by omega) (by omega) (by omega))
              · exact vac_to_vacUnder V E hNE hM (vac_S_lbl V E hNE hM 12 14 11 (by omega) (by omega) (by omega) (by omega) (by omega))
              · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 12 11 (by omega) (by omega) (by omega)))
            hvac12_D11n11' ?_
          apply S.ctx_with; intro mem
          have h0 := mem List.mem_cons_self
          have hD12' := S.ctx_andE1 h0; have hn12' := S.ctx_andE1 (S.ctx_andE2 h0); have hEq12_14' := S.ctx_andE2 (S.ctx_andE2 h0)
          have hD14' := mem (List.mem_cons_of_mem _ List.mem_cons_self)
          have hS14_11' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have hD11' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hE' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          have hEq14_12' := ctx_eq_sym V E hNE hM (by omega) (by omega) hEq12_14' hD12' hD14' hE'
          have hS12_11' := ctx_succ_congr_left V E hNE hM (by omega) (by omega) (by omega) hEq14_12' hS14_11' hD14' hD12' hD11' hE'
          exact S.ctx_andI hD11' (S.ctx_apply5 hbody_N11' hD11' hD12' hn12' hS12_11' hE')
        apply S.ctx_with; intro mem
        have h0 := mem List.mem_cons_self
        have hD14 := S.ctx_andE1 h0; have hIn12 := S.ctx_andE1 (S.ctx_andE2 h0); have hS14_12 := S.ctx_andE2 (S.ctx_andE2 h0)
        have hEq12 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
        have hD11 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hD12 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        have hEq21 := ctx_eq_sym V E hNE hM (by omega) (by omega) hEq12 hD11 hD12 hE
        have hS14_11 := ctx_succ_congr_right V E hNE hM (by omega) (by omega) (by omega) hEq21 hS14_12 hD12 hD11 hD14 hE
        exact S.ctx_andE2 (S.ctx_apply5 hsub hIn12 hD14 hS14_11 hD11 hE)
      apply S.ctx_impI; apply S.ctx_with; intro mem
      have hn12p := mem List.mem_cons_self
      have hEq12 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hD11 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hD12 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      exact S.ctx_apply5 hY12_n11' (S.ctx_apply3 hN12_Y12 hD12 hn12p hE) hEq12 hD11 hD12 hE
    have huniq' : S.ProvCtx [n11', n12', D11, D12, E0] Eq12 := by
      have hEq13_14_sub : S.ProvCtx
          [S.exC v11 (S.andC D11 (S.andC n11 (Eq_lblV V E hNE hM 11 13))),
           S.exC v12 (S.andC D12 (S.andC n12 (Eq_lblV V E hNE hM 12 14))),
           D_lblV V E hNE hM 13, D_lblV V E hNE hM 14, E0] (Eq_lblV V E hNE hM 13 14) := by
        refine S.ex_elim_head_under (E0 := E0) (v := v11)
          (Γ := [S.exC v12 (S.andC D12 (S.andC n12 (Eq_lblV V E hNE hM 12 14))), D_lblV V E hNE hM 13, D_lblV V E hNE hM 14])
          (vac_C_empty V E hNE hM 11 (by omega))
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact S.vacUnder_ex (vac_C_empty V E hNE hM 11 (by omega)) (vac_C_empty V E hNE hM 12 (by omega))
                (ctx_vacUnder_and3 V E hNE hM (vac_C_empty V E hNE hM 11 (by omega)) ih_v11
                  (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 11 12 14 (by omega) (by omega) (by omega) (by omega) (by omega))))
            · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 13 (by omega) (by omega) (by omega))
            · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 14 (by omega) (by omega) (by omega)))
          (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 11 13 14 (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
        let b11 := S.andC D11 (S.andC n11 (Eq_lblV V E hNE hM 11 13))
        have hstep12 : S.ProvCtx [S.exC v12 (S.andC D12 (S.andC n12 (Eq_lblV V E hNE hM 12 14))), b11, D_lblV V E hNE hM 13, D_lblV V E hNE hM 14, E0]
            (Eq_lblV V E hNE hM 13 14) := by
          refine S.ex_elim_head_under (E0 := E0) (v := v12) (Γ := [b11, D_lblV V E hNE hM 13, D_lblV V E hNE hM 14])
            (vac_C_empty V E hNE hM 12 (by omega))
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact ctx_vacUnder_and3 V E hNE hM (vac_C_empty V E hNE hM 12 (by omega)) ih_v12
                  (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 12 11 13 (by omega) (by omega) (by omega) (by omega) (by omega)))
              · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 12 13 (by omega) (by omega) (by omega))
              · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 12 14 (by omega) (by omega) (by omega)))
            (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 12 13 14 (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
          apply S.ctx_with; intro mem
          have h0 := mem List.mem_cons_self; have h1 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
          have hD13' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have hD14' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hE' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          have hD12' := S.ctx_andE1 h0; have hn12' := S.ctx_andE1 (S.ctx_andE2 h0); have hEq12_14' := S.ctx_andE2 (S.ctx_andE2 h0)
          have hD11' := S.ctx_andE1 h1; have hn11' := S.ctx_andE1 (S.ctx_andE2 h1); have hEq11_13' := S.ctx_andE2 (S.ctx_andE2 h1)
          have hEq11_12' := S.ctx_apply5 ih_uniq hn11' hn12' hD11' hD12' hE'
          have hEq13_11' := ctx_eq_sym V E hNE hM (by omega) (by omega) hEq11_13' hD11' hD13' hE'
          have hEq13_12' := ctx_eq_trans V E hNE hM (by omega) (by omega) (by omega) hEq13_11' hEq11_12' hD13' hD11' hD12' hE'
          exact ctx_eq_trans V E hNE hM (by omega) (by omega) (by omega) hEq13_12' hEq12_14' hD13' hD12' hD14' hE'
        apply S.ctx_with; intro mem
        exact S.ctx_apply5 hstep12 (mem (List.mem_cons_of_mem _ List.mem_cons_self)) (mem List.mem_cons_self)
          (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      have hYY : S.ProvCtx [Y11, Y12, D11, D12, E0] Eq12 := by
        have hvac13_Y12 : S.VacUnder E0 (numV V E hNE hM 13) Y12 :=
          S.vacUnder_ex (vac_C_empty V E hNE hM 13 (by omega)) (vac_C_empty V E hNE hM 14 (by omega))
            (S.vacUnder_and (vac_C_empty V E hNE hM 13 (by omega))
              (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 13 14 (by omega) (by omega) (by omega)))
              (S.vacUnder_and (vac_C_empty V E hNE hM 13 (by omega))
                (S.vacUnder_ex (vac_C_empty V E hNE hM 13 (by omega)) (vac_C_empty V E hNE hM 12 (by omega))
                  (S.vacUnder_and (vac_C_empty V E hNE hM 13 (by omega))
                    (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 13 12 (by omega) (by omega) (by omega)))
                    (S.vacUnder_and (vac_C_empty V E hNE hM 13 (by omega)) hv13_12
                      (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 13 12 14 (by omega) (by omega) (by omega) (by omega) (by omega))))))
                (vac_to_vacUnder V E hNE hM (vac_S_lbl V E hNE hM 13 14 12 (by omega) (by omega) (by omega) (by omega) (by omega)))))
        refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 13) (Γ := [Y12, D11, D12])
          (vac_C_empty V E hNE hM 13 (by omega))
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact hvac13_Y12
            · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 13 11 (by omega) (by omega) (by omega))
            · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 13 12 (by omega) (by omega) (by omega)))
          (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 13 11 12 (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
        let body13 := S.andC (D_lblV V E hNE hM 13) (S.andC (S.exC v11 (S.andC D11 (S.andC n11 (Eq_lblV V E hNE hM 11 13)))) (S_lblV V E hNE hM 13 11))
        have hstep14 : S.ProvCtx [Y12, body13, D11, D12, E0] Eq12 := by
          refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 14) (Γ := [body13, D11, D12])
            (vac_C_empty V E hNE hM 14 (by omega))
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact S.vacUnder_and (vac_C_empty V E hNE hM 14 (by omega))
                  (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 14 13 (by omega) (by omega) (by omega)))
                  (S.vacUnder_and (vac_C_empty V E hNE hM 14 (by omega))
                    (S.vacUnder_ex (vac_C_empty V E hNE hM 14 (by omega)) (vac_C_empty V E hNE hM 11 (by omega))
                      (S.vacUnder_and (vac_C_empty V E hNE hM 14 (by omega))
                        (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 14 11 (by omega) (by omega) (by omega)))
                        (S.vacUnder_and (vac_C_empty V E hNE hM 14 (by omega)) hv14_11
                          (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 14 11 13 (by omega) (by omega) (by omega) (by omega) (by omega))))))
                    (vac_to_vacUnder V E hNE hM (vac_S_lbl V E hNE hM 14 13 11 (by omega) (by omega) (by omega) (by omega) (by omega))))
              · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 14 11 (by omega) (by omega) (by omega))
              · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 14 12 (by omega) (by omega) (by omega)))
            (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 14 11 12 (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
          apply S.ctx_with; intro mem
          have h0 := mem List.mem_cons_self; have h1 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
          have hD11 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have hD12 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          have hD14 := S.ctx_andE1 h0; have hIn12 := S.ctx_andE1 (S.ctx_andE2 h0); have hS14_12 := S.ctx_andE2 (S.ctx_andE2 h0)
          have hD13 := S.ctx_andE1 h1; have hIn11 := S.ctx_andE1 (S.ctx_andE2 h1); have hS13_11 := S.ctx_andE2 (S.ctx_andE2 h1)
          have hEq13_14 := S.ctx_apply5 hEq13_14_sub hIn11 hIn12 hD13 hD14 hE
          exact ctx_succ_uniq V E hNE hM (by omega) (by omega) (by omega) (by omega) hEq13_14 hS13_11 hS14_12 hD13 hD14 hD11 hD12 hE
        apply S.ctx_with; intro mem
        exact S.ctx_apply5 hstep14 (mem (List.mem_cons_of_mem _ List.mem_cons_self)) (mem List.mem_cons_self)
          (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      apply S.ctx_with; intro mem
      have hn11p := mem List.mem_cons_self
      have hn12p := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hD11 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hD12 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      exact S.ctx_apply5 hYY (S.ctx_apply3 hN11_Y11 hD11 hn11p hE) (S.ctx_apply3 hN12_Y12 hD12 hn12p hE) hD11 hD12 hE
    have hex11' : S.ProvCtx [E0] (S.exC v11 (S.andC D11 n11')) := by
      refine S.ex_elim_under (E0 := E0) (v := v12) (Γ := []) (vac_C_empty V E hNE hM 12 (by omega))
        (fun _ h => by cases h)
        (S.vacUnder_ex (vac_C_empty V E hNE hM 12 (by omega)) (vac_C_empty V E hNE hM 11 (by omega)) hvac12_D11n11')
        ih_ex12 ?_
      have himp : S.ProvCtx ([S.andC D12 n12] ++ [E0])
          (S.ic (S.exC v11 (S.andC D11 (S_lblV V E hNE hM 12 11))) (S.exC v11 (S.andC D11 n11'))) := by
        refine S.ex_imp_under (vac_C_empty V E hNE hM 11 (by omega))
          (fun g hg => by simp at hg; subst hg; exact ih_v11) ?_
        apply S.ctx_with; intro mem
        have h0 := mem List.mem_cons_self; have h1 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
        have hE' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        exact S.ctx_andI (S.ctx_andE1 h0) (S.ctx_apply5 hbody_N11' (S.ctx_andE1 h0) (S.ctx_andE1 h1) (S.ctx_andE2 h1) (S.ctx_andE2 h0) hE')
      apply S.ctx_with; intro mem
      exact S.ctx_impE himp (S.ctx_apply2 (zf_succ_exists V E hNE hM)
        (S.ctx_andE1 (mem List.mem_cons_self)) (mem (List.mem_cons_of_mem _ List.mem_cons_self)))
    exact ⟨hvac12_D11n11', hvac11_D12n12', S.ctx_andI hfwd hbwd, huniq', hex11'⟩
  have hφ_b : Bound φ 15 := by
    refine ⟨bound_mono _ (fPairForm_bound V E hNE hM) (by omega),
      ⟨bound_fCalcAndC 15 2 0 18 (by omega) (by omega) (by omega), bound_fVacUnder 14 13 0 18 (by omega) (by omega) (by omega)⟩,
      ⟨bound_fCalcAndC 16 1 0 18 (by omega) (by omega) (by omega), bound_fVacUnder 14 12 0 18 (by omega) (by omega) (by omega)⟩,
      ⟨bound_fCalcIffC 2 1 0 18 (by omega) (by omega) (by omega), bound_fProvCtx [17, 15, 16, 14] 0 18 (by simp) (by omega)⟩,
      bound_fProvCtx [1, 0, 14, 15, 13] 16 17 (by simp) (by omega),
      ⟨bound_fCalcAndC 16 3 1 19 (by omega) (by omega) (by omega), bound_fCalcExC 13 1 0 19 (by omega) (by omega) (by omega),
        bound_fProvCtx [15] 0 19 (by simp) (by omega)⟩⟩
  exact (hspec k).mp (omega_ind V E hNE hM 14 φ hφ_b params hbase hstep k.val k.2)

/-! #### `IsNumV v k` (`v ≥ 14`) and Its Five Fundamental Lemmas -/

private noncomputable def IsNumV (v : Nat) (k : NatV V E) : NatV V E :=
  (hilbSysV V E hNE hM).exC (numV V E hNE hM 11)
    ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM 11)
      ((hilbSysV V E hNE hM).andC (numCode11V V E hNE hM k) (Eq_lblV V E hNE hM 11 v)))

private noncomputable def IsNum12V (v : Nat) (k : NatV V E) : NatV V E :=
  (hilbSysV V E hNE hM).exC (numV V E hNE hM 12)
    ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM 12)
      ((hilbSysV V E hNE hM).andC (numCode12V V E hNE hM k) (Eq_lblV V E hNE hM 12 v)))

private theorem IsNumV_vac (w v : Nat) (hw : 12 ≤ w) (hv : 14 ≤ v) (hne : w ≠ v) (k : NatV V E) :
    (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM w) (IsNumV V E hNE hM v k) := by
  let S := hilbSysV V E hNE hM
  refine S.vacUnder_ex (vac_C_empty V E hNE hM w (by omega)) (vac_C_empty V E hNE hM 11 (by omega)) ?_
  by_cases h12 : w = 12
  · subst h12
    exact ctx_vacUnder_and3 V E hNE hM (vac_C_empty V E hNE hM 12 (by omega)) (N11_props V E hNE hM k).1
      (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 12 11 v (by omega) (by omega) (by omega) (by omega) (by omega)))
  · exact S.vacUnder_and (vac_C_empty V E hNE hM w (by omega))
      (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM w 11 (by omega) (by omega) (by omega)))
      (S.vacUnder_and (vac_C_empty V E hNE hM w (by omega)) (N11_vac_ge13 V E hNE hM w (by omega) k).1
        (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM w 11 v (by omega) (by omega) (by omega) (by omega) hne)))

private theorem IsNum12V_vac (w v : Nat) (hw : 11 ≤ w) (hw12 : w ≠ 12) (hv : 14 ≤ v) (hne : w ≠ v) (k : NatV V E) :
    (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM w) (IsNum12V V E hNE hM v k) := by
  let S := hilbSysV V E hNE hM
  refine S.vacUnder_ex (vac_C_empty V E hNE hM w hw) (vac_C_empty V E hNE hM 12 (by omega)) ?_
  by_cases h11 : w = 11
  · subst h11
    exact ctx_vacUnder_and3 V E hNE hM (vac_C_empty V E hNE hM 11 (by omega)) (N11_props V E hNE hM k).2.1
      (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 11 12 v (by omega) (by omega) (by omega) (by omega) (by omega)))
  · exact S.vacUnder_and (vac_C_empty V E hNE hM w hw)
      (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM w 12 hw (by omega) hw12))
      (S.vacUnder_and (vac_C_empty V E hNE hM w hw) (N11_vac_ge13 V E hNE hM w (by omega) k).2
        (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM w 12 v hw (by omega) (by omega) hw12 hne)))

private theorem IsNumV_to_12 (v : Nat) (hv : 14 ≤ v) (k : NatV V E) :
    (hilbSysV V E hNE hM).ProvCtx [IsNumV V E hNE hM v k, D_lblV V E hNE hM v, C_emptyV V E hNE hM]
      (IsNum12V V E hNE hM v k) := by
  let S := hilbSysV V E hNE hM
  let E0 := C_emptyV V E hNE hM
  let D11 := D_lblV V E hNE hM 11
  let D12 := D_lblV V E hNE hM 12
  let Dv := D_lblV V E hNE hM v
  let n11 := numCode11V V E hNE hM k
  let n12 := numCode12V V E hNE hM k
  refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 11) (Γ := [Dv])
    (vac_C_empty V E hNE hM 11 (by omega))
    (fun g hg => by simp at hg; subst hg; exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 v (by omega) (by omega) (by omega)))
    (IsNum12V_vac V E hNE hM 11 v (by omega) (by omega) hv (by omega) k) ?_
  have himp : S.ProvCtx ([S.andC D11 (S.andC n11 (Eq_lblV V E hNE hM 11 v)), Dv] ++ [E0])
      (S.ic (S.exC (numV V E hNE hM 12) (S.andC D12 (Eq_lblV V E hNE hM 12 11))) (IsNum12V V E hNE hM v k)) := by
    refine S.ex_imp_under (vac_C_empty V E hNE hM 12 (by omega)) (fun g hg => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ctx_vacUnder_and3 V E hNE hM (vac_C_empty V E hNE hM 12 (by omega)) (N11_props V E hNE hM k).1
          (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 12 11 v (by omega) (by omega) (by omega) (by omega) (by omega)))
      · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 12 v (by omega) (by omega) (by omega))
    · apply S.ctx_with; intro mem
      have h0 := mem List.mem_cons_self; have h1 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hDv' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hE' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hD12' := S.ctx_andE1 h0; have hEq21' := S.ctx_andE2 h0
      have hD11' := S.ctx_andE1 h1; have hn11' := S.ctx_andE1 (S.ctx_andE2 h1); have hEq1v' := S.ctx_andE2 (S.ctx_andE2 h1)
      have hEq12' := ctx_eq_sym V E hNE hM (by omega) (by omega) hEq21' hD12' hD11' hE'
      have hn12' := S.ctx_impE (S.ctx_apply4 (S.ctx_andE1 (N11_props V E hNE hM k).2.2.1) hEq12' hD11' hD12' hE') hn11'
      have hEq2v' := ctx_eq_trans V E hNE hM (by omega) (by omega) (by omega) hEq21' hEq1v' hD12' hD11' hDv' hE'
      exact S.ctx_andI hD12' (S.ctx_andI hn12' hEq2v')
  apply S.ctx_with; intro mem
  exact S.ctx_impE himp (S.ctx_apply2 (zf_ex_eq V E hNE hM 12 11 (by omega) (by omega) (by omega))
    (S.ctx_andE1 (mem List.mem_cons_self)) (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

private theorem IsNumV_exists (v : Nat) (hv : 14 ≤ v) (k : NatV V E) :
    (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).exC (numV V E hNE hM v) ((hilbSysV V E hNE hM).andC (D_lblV V E hNE hM v) (IsNumV V E hNE hM v k))) := by
  let S := hilbSysV V E hNE hM
  let E0 := C_emptyV V E hNE hM
  let D11 := D_lblV V E hNE hM 11
  let D12 := D_lblV V E hNE hM 12
  let Dv := D_lblV V E hNE hM v
  let n11 := numCode11V V E hNE hM k
  let n12 := numCode12V V E hNE hM k
  have hex12 : S.ProvCtx [E0] (S.exC (numV V E hNE hM 12) (S.andC D12 n12)) := by
    refine S.ex_elim_under (E0 := E0) (v := numV V E hNE hM 11) (Γ := []) (vac_C_empty V E hNE hM 11 (by omega))
      (fun _ h => by cases h)
      (S.vacUnder_ex (vac_C_empty V E hNE hM 11 (by omega)) (vac_C_empty V E hNE hM 12 (by omega)) (N11_props V E hNE hM k).2.1)
      (N11_props V E hNE hM k).2.2.2.2 ?_
    have himp : S.ProvCtx ([S.andC D11 n11] ++ [E0])
        (S.ic (S.exC (numV V E hNE hM 12) (S.andC D12 (Eq_lblV V E hNE hM 12 11))) (S.exC (numV V E hNE hM 12) (S.andC D12 n12))) := by
      refine S.ex_imp_under (vac_C_empty V E hNE hM 12 (by omega))
        (fun g hg => by simp at hg; subst hg; exact (N11_props V E hNE hM k).1) ?_
      apply S.ctx_with; intro mem
      have h0 := mem List.mem_cons_self; have h1 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hE' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hD12' := S.ctx_andE1 h0; have hEq21' := S.ctx_andE2 h0
      have hD11' := S.ctx_andE1 h1; have hn11' := S.ctx_andE2 h1
      have hEq12' := ctx_eq_sym V E hNE hM (by omega) (by omega) hEq21' hD12' hD11' hE'
      exact S.ctx_andI hD12' (S.ctx_impE (S.ctx_apply4 (S.ctx_andE1 (N11_props V E hNE hM k).2.2.1) hEq12' hD11' hD12' hE') hn11')
    apply S.ctx_with; intro mem
    exact S.ctx_impE himp (S.ctx_apply2 (zf_ex_eq V E hNE hM 12 11 (by omega) (by omega) (by omega))
      (S.ctx_andE1 (mem List.mem_cons_self)) (mem (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine S.ex_elim_under (E0 := E0) (v := numV V E hNE hM 12) (Γ := []) (vac_C_empty V E hNE hM 12 (by omega))
    (fun _ h => by cases h)
    (S.vacUnder_ex (vac_C_empty V E hNE hM 12 (by omega)) (vac_C_empty V E hNE hM v (by omega))
      (S.vacUnder_and (vac_C_empty V E hNE hM 12 (by omega))
        (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 12 v (by omega) (by omega) (by omega)))
        (IsNumV_vac V E hNE hM 12 v (by omega) hv (by omega) k)))
    hex12 ?_
  have himpV : S.ProvCtx ([S.andC D12 n12] ++ [E0])
      (S.ic (S.exC (numV V E hNE hM v) (S.andC Dv (Eq_lblV V E hNE hM v 12))) (S.exC (numV V E hNE hM v) (S.andC Dv (IsNumV V E hNE hM v k)))) := by
    refine S.ex_imp_under (vac_C_empty V E hNE hM v (by omega))
      (fun g hg => by
        simp at hg; subst hg
        exact S.vacUnder_and (vac_C_empty V E hNE hM v (by omega))
          (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM v 12 (by omega) (by omega) (by omega)))
          (N11_vac_ge13 V E hNE hM v (by omega) k).2) ?_
    have himp11 : S.ProvCtx ([S.andC Dv (Eq_lblV V E hNE hM v 12), S.andC D12 n12] ++ [E0])
        (S.ic (S.exC (numV V E hNE hM 11) (S.andC D11 (Eq_lblV V E hNE hM 11 12))) (IsNumV V E hNE hM v k)) := by
      refine S.ex_imp_under (vac_C_empty V E hNE hM 11 (by omega)) (fun g hg => ?_) ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact S.vacUnder_and (vac_C_empty V E hNE hM 11 (by omega))
            (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 v (by omega) (by omega) (by omega)))
            (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 11 v 12 (by omega) (by omega) (by omega) (by omega) (by omega)))
        · exact (N11_props V E hNE hM k).2.1
      · apply S.ctx_with; intro mem
        have h0 := mem List.mem_cons_self; have h1 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
        have h2 := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hE'' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have hD11'' := S.ctx_andE1 h0; have hEq12'' := S.ctx_andE2 h0
        have hDv'' := S.ctx_andE1 h1; have hEqv2'' := S.ctx_andE2 h1
        have hD12'' := S.ctx_andE1 h2; have hn12'' := S.ctx_andE2 h2
        have hn11'' := S.ctx_impE (S.ctx_apply4 (S.ctx_andE2 (N11_props V E hNE hM k).2.2.1) hEq12'' hD11'' hD12'' hE'') hn12''
        have hEq2v'' := ctx_eq_sym V E hNE hM (by omega) (by omega) hEqv2'' hDv'' hD12'' hE''
        have hEq1v'' := ctx_eq_trans V E hNE hM (by omega) (by omega) (by omega) hEq12'' hEq2v'' hD11'' hD12'' hDv'' hE''
        exact S.ctx_andI hD11'' (S.ctx_andI hn11'' hEq1v'')
    apply S.ctx_with; intro mem
    have h0 := mem List.mem_cons_self; have h1 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
    have hE' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact S.ctx_andI (S.ctx_andE1 h0) (S.ctx_impE himp11 (S.ctx_apply2 (zf_ex_eq V E hNE hM 11 12 (by omega) (by omega) (by omega)) (S.ctx_andE1 h1) hE'))
  apply S.ctx_with; intro mem
  exact S.ctx_impE himpV (S.ctx_apply2 (zf_ex_eq V E hNE hM v 12 (by omega) (by omega) (by omega))
    (S.ctx_andE1 (mem List.mem_cons_self)) (mem (List.mem_cons_of_mem _ List.mem_cons_self)))

private theorem IsNumV_uniq (v w : Nat) (hv : 14 ≤ v) (hw : 14 ≤ w) (_hne : v ≠ w) (k : NatV V E) :
    (hilbSysV V E hNE hM).ProvCtx
      [IsNumV V E hNE hM v k, IsNumV V E hNE hM w k, D_lblV V E hNE hM v, D_lblV V E hNE hM w, C_emptyV V E hNE hM]
      (Eq_lblV V E hNE hM v w) := by
  let S := hilbSysV V E hNE hM
  let E0 := C_emptyV V E hNE hM
  let Dv := D_lblV V E hNE hM v
  let Dw := D_lblV V E hNE hM w
  have hcore : S.ProvCtx [IsNumV V E hNE hM v k, IsNum12V V E hNE hM w k, Dv, Dw, E0] (Eq_lblV V E hNE hM v w) := by
    refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 11) (Γ := [IsNum12V V E hNE hM w k, Dv, Dw])
      (vac_C_empty V E hNE hM 11 (by omega))
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact IsNum12V_vac V E hNE hM 11 w (by omega) (by omega) hw (by omega) k
        · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 v (by omega) (by omega) (by omega))
        · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 w (by omega) (by omega) (by omega)))
      (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 11 v w (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
    let b11 := S.andC (D_lblV V E hNE hM 11) (S.andC (numCode11V V E hNE hM k) (Eq_lblV V E hNE hM 11 v))
    have hstep12 : S.ProvCtx [IsNum12V V E hNE hM w k, b11, Dv, Dw, E0] (Eq_lblV V E hNE hM v w) := by
      refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 12) (Γ := [b11, Dv, Dw])
        (vac_C_empty V E hNE hM 12 (by omega))
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact ctx_vacUnder_and3 V E hNE hM (vac_C_empty V E hNE hM 12 (by omega)) (N11_props V E hNE hM k).1
              (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 12 11 v (by omega) (by omega) (by omega) (by omega) (by omega)))
          · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 12 v (by omega) (by omega) (by omega))
          · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 12 w (by omega) (by omega) (by omega)))
        (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 12 v w (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
      apply S.ctx_with; intro mem
      have h0 := mem List.mem_cons_self; have h1 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hDv' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hDw' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hE' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hD12' := S.ctx_andE1 h0; have hn12' := S.ctx_andE1 (S.ctx_andE2 h0); have hEq2w' := S.ctx_andE2 (S.ctx_andE2 h0)
      have hD11' := S.ctx_andE1 h1; have hn11' := S.ctx_andE1 (S.ctx_andE2 h1); have hEq1v' := S.ctx_andE2 (S.ctx_andE2 h1)
      have hEq12' := S.ctx_apply5 (N11_props V E hNE hM k).2.2.2.1 hn11' hn12' hD11' hD12' hE'
      have hEqv1' := ctx_eq_sym V E hNE hM (by omega) (by omega) hEq1v' hD11' hDv' hE'
      have hEqv2' := ctx_eq_trans V E hNE hM (by omega) (by omega) (by omega) hEqv1' hEq12' hDv' hD11' hD12' hE'
      exact ctx_eq_trans V E hNE hM (by omega) (by omega) (by omega) hEqv2' hEq2w' hDv' hD12' hDw' hE'
    apply S.ctx_with; intro mem
    exact S.ctx_apply5 hstep12 (mem (List.mem_cons_of_mem _ List.mem_cons_self)) (mem List.mem_cons_self)
      (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  apply S.ctx_with; intro mem
  have hIv := mem List.mem_cons_self
  have hIw := mem (List.mem_cons_of_mem _ List.mem_cons_self)
  have hDv := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hDw := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  exact S.ctx_apply5 hcore hIv (S.ctx_apply3 (IsNumV_to_12 V E hNE hM w hw k) hIw hDw hE) hDv hDw hE

private theorem IsNumV_zero (v : Nat) (hv : 14 ≤ v) :
    (hilbSysV V E hNE hM).ProvCtx [IsNumV V E hNE hM v (numV V E hNE hM 0), D_lblV V E hNE hM v, C_emptyV V E hNE hM]
      (numV V E hNE hM (chi [v, 10] (J_trans 1 (fEmpty 0)))) := by
  let S := hilbSysV V E hNE hM
  let E0 := C_emptyV V E hNE hM
  refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 11) (Γ := [D_lblV V E hNE hM v])
    (vac_C_empty V E hNE hM 11 (by omega))
    (fun g hg => by simp at hg; subst hg; exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 v (by omega) (by omega) (by omega)))
    (vac_to_vacUnder V E hNE hM (vac_chi V E hNE hM [v, 10] (fun x hx => by simp at hx; omega)
      (J_trans 1 (fEmpty 0)) (provC_num_code_bridge.2.2.2.1 (fEmpty 0) 1 2 (bound_fEmpty 0 2 (by omega)) (by omega))
      11 (by omega) (by simp; omega))) ?_
  have hzf := zf_to_V_ctx V E hNE hM [11, v] (fun x hx => by simp at hx; omega)
    (.imp (.eq 0 1) (.imp (fEmpty 0) (fEmpty 1)))
    ⟨⟨by simp, by simp⟩, bound_fEmpty 0 2 (by omega), bound_fEmpty 1 2 (by omega)⟩
    (fun _ E' _ _ s heq h0 => by have h01 : s 0 = s 1 := heq; rw [eval_fEmpty] at h0 ⊢; exact h01 ▸ h0)
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, J_trans, chi] at hzf
  have hEq : chi [11, v, 10] (fEqE 2 0 1) = Eq_lbl 11 v := rfl
  have ⟨h0, h1⟩ := chi_fEmpty_two 11 v
  rw [hEq, h0, h1, ← icV_num V E hNE hM, ← icV_num V E hNE hM, ← (numCodeV_std V E hNE hM 0).1] at hzf
  have hzf' := S.ctx_impE_head2 hzf
  apply S.ctx_with; intro mem
  have hhd := mem List.mem_cons_self
  exact S.ctx_apply5 hzf' (S.ctx_andE2 (S.ctx_andE2 hhd)) (S.ctx_andE1 (S.ctx_andE2 hhd)) (S.ctx_andE1 hhd)
    (mem (List.mem_cons_of_mem _ List.mem_cons_self)) (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

private theorem IsNumV_succ (u v : Nat) (hu : 14 ≤ u) (hv : 14 ≤ v) (_hne : u ≠ v)
    (k k' : NatV V E) (hsk : Succ E k.val k'.val) :
    (hilbSysV V E hNE hM).ProvCtx
      [IsNumV V E hNE hM u k, IsNumV V E hNE hM v k', D_lblV V E hNE hM u, D_lblV V E hNE hM v, C_emptyV V E hNE hM]
      (S_lblV V E hNE hM u v) := by
  let S := hilbSysV V E hNE hM
  let E0 := C_emptyV V E hNE hM
  let Du := D_lblV V E hNE hM u
  let Dv := D_lblV V E hNE hM v
  let D11 := D_lblV V E hNE hM 11
  let D12 := D_lblV V E hNE hM 12
  let D13 := D_lblV V E hNE hM 13
  let n11 := numCode11V V E hNE hM k
  let n12 := numCode12V V E hNE hM k
  have ⟨ih_v12, ih_v11, ih_iff, ih_uniq, ih_ex11⟩ := N11_props V E hNE hM k
  have ⟨hv13_11, hv13_12⟩ := N11_vac_ge13 V E hNE hM 13 (by omega) k
  have ⟨_, _, hN11_Y11, _, _, _⟩ :=
    step_equiv_helper V E hNE hM 11 12 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      n11 n12 ih_v12 ih_v11 hv13_11 hv13_12 (S.ctx_andE1 ih_iff) ih_uniq ih_ex11
  rw [← (numCodeV_succ V E hNE hM k k' hsk).1] at hN11_Y11
  let Y11 := S.exC (numV V E hNE hM 13) (S.andC D13
    (S.andC (S.exC (numV V E hNE hM 11) (S.andC D11 (S.andC n11 (Eq_lblV V E hNE hM 11 13)))) (S_lblV V E hNE hM 13 11)))
  have hEq13_u_sub : S.ProvCtx
      [S.exC (numV V E hNE hM 11) (S.andC D11 (S.andC n11 (Eq_lblV V E hNE hM 11 13))),
       IsNum12V V E hNE hM u k, D13, Du, E0] (Eq_lblV V E hNE hM 13 u) := by
    refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 11) (Γ := [IsNum12V V E hNE hM u k, D13, Du])
      (vac_C_empty V E hNE hM 11 (by omega))
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact IsNum12V_vac V E hNE hM 11 u (by omega) (by omega) hu (by omega) k
        · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 13 (by omega) (by omega) (by omega))
        · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 u (by omega) (by omega) (by omega)))
      (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 11 13 u (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
    let b11 := S.andC D11 (S.andC n11 (Eq_lblV V E hNE hM 11 13))
    have hstep12 : S.ProvCtx [IsNum12V V E hNE hM u k, b11, D13, Du, E0] (Eq_lblV V E hNE hM 13 u) := by
      refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 12) (Γ := [b11, D13, Du])
        (vac_C_empty V E hNE hM 12 (by omega))
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact ctx_vacUnder_and3 V E hNE hM (vac_C_empty V E hNE hM 12 (by omega)) ih_v12
              (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 12 11 13 (by omega) (by omega) (by omega) (by omega) (by omega)))
          · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 12 13 (by omega) (by omega) (by omega))
          · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 12 u (by omega) (by omega) (by omega)))
        (vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 12 13 u (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
      apply S.ctx_with; intro mem
      have h0 := mem List.mem_cons_self; have h1 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hD13'' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hDu'' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hE'' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hD12'' := S.ctx_andE1 h0; have hn12'' := S.ctx_andE1 (S.ctx_andE2 h0); have hEq2u'' := S.ctx_andE2 (S.ctx_andE2 h0)
      have hD11'' := S.ctx_andE1 h1; have hn11'' := S.ctx_andE1 (S.ctx_andE2 h1); have hEq1_13'' := S.ctx_andE2 (S.ctx_andE2 h1)
      have hEq12'' := S.ctx_apply5 ih_uniq hn11'' hn12'' hD11'' hD12'' hE''
      have hEq13_1'' := ctx_eq_sym V E hNE hM (by omega) (by omega) hEq1_13'' hD11'' hD13'' hE''
      have hEq13_2'' := ctx_eq_trans V E hNE hM (by omega) (by omega) (by omega) hEq13_1'' hEq12'' hD13'' hD11'' hD12'' hE''
      exact ctx_eq_trans V E hNE hM (by omega) (by omega) (by omega) hEq13_2'' hEq2u'' hD13'' hD12'' hDu'' hE''
    apply S.ctx_with; intro mem
    exact S.ctx_apply5 hstep12 (mem (List.mem_cons_of_mem _ List.mem_cons_self)) (mem List.mem_cons_self)
      (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hstep13 : S.ProvCtx [Y11, D11, Eq_lblV V E hNE hM 11 v, IsNum12V V E hNE hM u k, Du, Dv, E0] (S_lblV V E hNE hM u v) := by
    refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 13) (Γ := [D11, Eq_lblV V E hNE hM 11 v, IsNum12V V E hNE hM u k, Du, Dv])
      (vac_C_empty V E hNE hM 13 (by omega))
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 13 11 (by omega) (by omega) (by omega))
        · exact vac_to_vacUnder V E hNE hM (vac_Eq_lbl V E hNE hM 13 11 v (by omega) (by omega) (by omega) (by omega) (by omega))
        · exact IsNum12V_vac V E hNE hM 13 u (by omega) (by omega) hu (by omega) k
        · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 13 u (by omega) (by omega) (by omega))
        · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 13 v (by omega) (by omega) (by omega)))
      (vac_to_vacUnder V E hNE hM (vac_S_lbl V E hNE hM 13 u v (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
    apply S.ctx_with; intro mem
    have h0 := mem List.mem_cons_self
    have hD13' := S.ctx_andE1 h0; have hIn11' := S.ctx_andE1 (S.ctx_andE2 h0); have hS13_11' := S.ctx_andE2 (S.ctx_andE2 h0)
    have hD11' := mem (List.mem_cons_of_mem _ List.mem_cons_self)
    have hEq1v' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hIu12' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hDu' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hDv' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    have hE' := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    have hS13_v' := ctx_succ_congr_right V E hNE hM (by omega) (by omega) (by omega) hEq1v' hS13_11' hD11' hDv' hD13' hE'
    have hEq13_u' := S.ctx_apply5 hEq13_u_sub hIn11' hIu12' hD13' hDu' hE'
    exact ctx_succ_congr_left V E hNE hM (by omega) (by omega) (by omega) hEq13_u' hS13_v' hD13' hDu' hDv' hE'
  have hcore : S.ProvCtx [IsNumV V E hNE hM v k', IsNum12V V E hNE hM u k, Du, Dv, E0] (S_lblV V E hNE hM u v) := by
    refine S.ex_elim_head_under (E0 := E0) (v := numV V E hNE hM 11) (Γ := [IsNum12V V E hNE hM u k, Du, Dv])
      (vac_C_empty V E hNE hM 11 (by omega))
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact IsNum12V_vac V E hNE hM 11 u (by omega) (by omega) hu (by omega) k
        · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 u (by omega) (by omega) (by omega))
        · exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM 11 v (by omega) (by omega) (by omega)))
      (vac_to_vacUnder V E hNE hM (vac_S_lbl V E hNE hM 11 u v (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
    apply S.ctx_with; intro mem
    have h0 := mem List.mem_cons_self
    have hD11 := S.ctx_andE1 h0; have hn11' := S.ctx_andE1 (S.ctx_andE2 h0); have hEq1v := S.ctx_andE2 (S.ctx_andE2 h0)
    have hIu12 := mem (List.mem_cons_of_mem _ List.mem_cons_self)
    have hDu := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hDv := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    exact S.ctx_apply7 hstep13 (S.ctx_apply3 hN11_Y11 hD11 hn11' hE) hD11 hEq1v hIu12 hDu hDv hE
  apply S.ctx_with; intro mem
  have hIu := mem List.mem_cons_self
  have hIv := mem (List.mem_cons_of_mem _ List.mem_cons_self)
  have hDu := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hDv := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hE := mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  exact S.ctx_apply5 hcore hIv (S.ctx_apply3 (IsNumV_to_12 V E hNE hM u hu k) hIu hDu hE) hDu hDv hE

set_option linter.constructorNameAsVariable false in
theorem isnum_system_main :
      ∃ (n11 n12 : V → V) (isNum : Nat → V → V) (fP : Formula) (ps : Nat → V),
        Bound fP 11 ∧
        (∀ k, PalomarZF207History.NatObject E k →
          PalomarZF207History.NatObject E (n11 k) ∧ PalomarZF207History.NatObject E (n12 k)) ∧
        (∀ k r11 r12, PalomarZF207History.NatObject E k →
          (eval E fP (pushValue (pushValue (pushValue ps k) r11) r12) ↔
            PalomarZF207History.NatObject E r11 ∧ PalomarZF207History.NatObject E r12 ∧
            r11 = n11 k ∧ r12 = n12 k)) ∧
        (∀ m : Nat, ∀ km, PalomarZF207History.Numeral E m km →
          PalomarZF207History.Numeral E
            (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fNum m 0)))
            (n11 km)) ∧
        (∀ v : Nat, 14 ≤ v → ∀ k, PalomarZF207History.NatObject E k →
          PalomarZF207History.NatObject E (isNum v k) ∧
          ∃ v11 d11 eq11v a1 a2 n2 u2,
            PalomarZF207History.Numeral E 11 v11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.fDomE 1 0)) d11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, v, 10] (PalomarZF207ChiGate.fEqE 2 0 1)) eq11v ∧
            (∃ ne i1, PalomarZF207Internal.CalcNc E eq11v ne ∧ PalomarZF207Internal.CalcIc E (n11 k) ne i1 ∧ PalomarZF207Internal.CalcNc E i1 a1) ∧
            (∃ na1 i2, PalomarZF207Internal.CalcNc E a1 na1 ∧ PalomarZF207Internal.CalcIc E d11 na1 i2 ∧ PalomarZF207Internal.CalcNc E i2 a2) ∧
            PalomarZF207Internal.CalcNc E a2 n2 ∧ PalomarZF207Internal.CalcUc E v11 n2 u2 ∧
            PalomarZF207Internal.CalcNc E u2 (isNum v k)) ∧
        (∀ w v : Nat, 12 ≤ w → 14 ≤ v → w ≠ v → ∀ k, PalomarZF207History.NatObject E k →
          ∀ vw e0 u i r,
            PalomarZF207History.Numeral E w vw →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207Internal.CalcUc E vw (isNum v k) u →
            PalomarZF207Internal.CalcIc E (isNum v k) u i →
            PalomarZF207Internal.CalcIc E e0 i r →
            PalomarZF207ChiGate.InternalProvC E r) ∧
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
            PalomarZF207ChiGate.InternalProvC E r) ∧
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
            PalomarZF207ChiGate.InternalProvC E r) ∧
        (∀ v : Nat, 14 ≤ v → ∀ z, PalomarZF207History.Empty E z →
          ∀ dv e0 fz i1 i2 r,
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.fDomE 1 0)) dv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fEmpty 0))) fz →
            PalomarZF207Internal.CalcIc E e0 fz i1 →
            PalomarZF207Internal.CalcIc E dv i1 i2 →
            PalomarZF207Internal.CalcIc E (isNum v z) i2 r →
            PalomarZF207ChiGate.InternalProvC E r) ∧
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
            PalomarZF207ChiGate.InternalProvC E r) := by
  let S := hilbSysV V E hNE hM
  let isNum : Nat → V → V := fun v k =>
    if hk : NatObject E k then (IsNumV V E hNE hM v ⟨k, hk⟩).val else (numV V E hNE hM 0).val
  refine ⟨n11Fun V E hNE hM, n12Fun V E hNE hM, isNum, fPairForm V E hNE hM, psParams V E hNE hM,
    fPairForm_bound V E hNE hM, ncPkg_nat V E hNE hM, ncPkg_iff V E hNE hM,
    fun m km hkm => (ncPkg_std V E hNE hM m km hkm).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _ k hk
    have his : isNum v k = (IsNumV V E hNE hM v ⟨k, hk⟩).val := dif_pos hk
    rw [his]
    generalize hd : chi [11, 10] (fDomE 1 0) = d
    generalize he : chi [11, v, 10] (fEqE 2 0 1) = e
    have hD11 : Numeral E d (D_lblV V E hNE hM 11).val := by
      have heq : D_lbl 11 = d := hd
      dsimp only [D_lblV]; rw [heq]; exact numV_spec V E hNE hM d
    have hEq11 : Numeral E e (Eq_lblV V E hNE hM 11 v).val := by
      have heq : Eq_lbl 11 v = e := he
      dsimp only [Eq_lblV]; rw [heq]; exact numV_spec V E hNE hM e
    refine ⟨(IsNumV V E hNE hM v ⟨k, hk⟩).2,
      (numV V E hNE hM 11).val, (D_lblV V E hNE hM 11).val, (Eq_lblV V E hNE hM 11 v).val,
      (S.andC (numCode11V V E hNE hM ⟨k, hk⟩) (Eq_lblV V E hNE hM 11 v)).val,
      (S.andC (D_lblV V E hNE hM 11) (S.andC (numCode11V V E hNE hM ⟨k, hk⟩) (Eq_lblV V E hNE hM 11 v))).val,
      (ncV V E hNE hM (S.andC (D_lblV V E hNE hM 11) (S.andC (numCode11V V E hNE hM ⟨k, hk⟩) (Eq_lblV V E hNE hM 11 v)))).val,
      (ucV V E hNE hM (numV V E hNE hM 11) (ncV V E hNE hM (S.andC (D_lblV V E hNE hM 11) (S.andC (numCode11V V E hNE hM ⟨k, hk⟩) (Eq_lblV V E hNE hM 11 v))))).val,
      numV_spec V E hNE hM 11, hD11, hEq11, ?_, ?_,
      ncV_spec V E hNE hM _, ucV_spec V E hNE hM (numV V E hNE hM 11) _, ncV_spec V E hNE hM _⟩
    · exact ⟨_, _, ncV_spec V E hNE hM _, icV_spec V E hNE hM (numCode11V V E hNE hM ⟨k, hk⟩) _, ncV_spec V E hNE hM _⟩
    · exact ⟨_, _, ncV_spec V E hNE hM _, icV_spec V E hNE hM (D_lblV V E hNE hM 11) _, ncV_spec V E hNE hM _⟩
  · intro w v hw hv hne k hk vw e0 u i r hvw he0 hu hi hr
    have his : isNum v k = (IsNumV V E hNE hM v ⟨k, hk⟩).val := dif_pos hk
    rw [his] at hu hi
    have evw := numeral_eq_numV V E hNE hM hvw
    have ee0 : e0 = (C_emptyV V E hNE hM).val := by
      generalize hm : chi [10] (fEmpty 0) = m at he0
      have h := numeral_eq_numV V E hNE hM he0
      rw [← hm, ← C_empty_def] at h; exact h
    subst evw; subst ee0
    have eu := calcUc_uniq V E hNE hM hu (ucV_spec V E hNE hM (numV V E hNE hM w) (IsNumV V E hNE hM v ⟨k, hk⟩)); subst eu
    have ei := calcIc_uniq V E hNE hM hi (icV_spec V E hNE hM (IsNumV V E hNE hM v ⟨k, hk⟩) _); subst ei
    have er := calcIc_uniq V E hNE hM hr (icV_spec V E hNE hM (C_emptyV V E hNE hM) _); subst er
    exact IsNumV_vac V E hNE hM w v hw hv hne ⟨k, hk⟩
  · intro v hv k hk vv dv e0 na i1 a n2 u2 ex r hvv hdv he0 hna hi1 ha hn2 hu2 hex hr
    have his : isNum v k = (IsNumV V E hNE hM v ⟨k, hk⟩).val := dif_pos hk
    rw [his] at hna
    have evv := numeral_eq_numV V E hNE hM hvv
    have edv : dv = (D_lblV V E hNE hM v).val := by
      generalize hm : chi [v, 10] (fDomE 1 0) = m at hdv
      have h := numeral_eq_numV V E hNE hM hdv
      rw [← hm, ← D_lbl_def] at h; exact h
    have ee0 : e0 = (C_emptyV V E hNE hM).val := by
      generalize hm : chi [10] (fEmpty 0) = m at he0
      have h := numeral_eq_numV V E hNE hM he0
      rw [← hm, ← C_empty_def] at h; exact h
    subst evv; subst edv; subst ee0
    have ena := calcNc_uniq V E hNE hM hna (ncV_spec V E hNE hM (IsNumV V E hNE hM v ⟨k, hk⟩)); subst ena
    have ei1 := calcIc_uniq V E hNE hM hi1 (icV_spec V E hNE hM (D_lblV V E hNE hM v) _); subst ei1
    have ea := calcNc_uniq V E hNE hM ha (ncV_spec V E hNE hM _); subst ea
    have en2 := calcNc_uniq V E hNE hM hn2 (ncV_spec V E hNE hM _); subst en2
    have eu2 := calcUc_uniq V E hNE hM hu2 (ucV_spec V E hNE hM (numV V E hNE hM v) _); subst eu2
    have eex := calcNc_uniq V E hNE hM hex (ncV_spec V E hNE hM _); subst eex
    have er := calcIc_uniq V E hNE hM hr (icV_spec V E hNE hM (C_emptyV V E hNE hM) _); subst er
    exact IsNumV_exists V E hNE hM v hv ⟨k, hk⟩
  · intro v w hv hw hne k hk dv dw e0 eqvw i1 i2 i3 i4 r hdv hdw he0 heq hi1 hi2 hi3 hi4 hr
    have hisv : isNum v k = (IsNumV V E hNE hM v ⟨k, hk⟩).val := dif_pos hk
    have hisw : isNum w k = (IsNumV V E hNE hM w ⟨k, hk⟩).val := dif_pos hk
    rw [hisv] at hr; rw [hisw] at hi4
    have edv : dv = (D_lblV V E hNE hM v).val := by
      generalize hm : chi [v, 10] (fDomE 1 0) = m at hdv
      have h := numeral_eq_numV V E hNE hM hdv
      rw [← hm, ← D_lbl_def] at h; exact h
    have edw : dw = (D_lblV V E hNE hM w).val := by
      generalize hm : chi [w, 10] (fDomE 1 0) = m at hdw
      have h := numeral_eq_numV V E hNE hM hdw
      rw [← hm, ← D_lbl_def] at h; exact h
    have ee0 : e0 = (C_emptyV V E hNE hM).val := by
      generalize hm : chi [10] (fEmpty 0) = m at he0
      have h := numeral_eq_numV V E hNE hM he0
      rw [← hm, ← C_empty_def] at h; exact h
    have eeq : eqvw = (Eq_lblV V E hNE hM v w).val := by
      generalize hm : chi [v, w, 10] (fEqE 2 0 1) = m at heq
      have h := numeral_eq_numV V E hNE hM heq
      rw [← hm] at h; exact h
    subst edv; subst edw; subst ee0; subst eeq
    have ei1 := calcIc_uniq V E hNE hM hi1 (icV_spec V E hNE hM (C_emptyV V E hNE hM) (Eq_lblV V E hNE hM v w)); subst ei1
    have ei2 := calcIc_uniq V E hNE hM hi2 (icV_spec V E hNE hM (D_lblV V E hNE hM w) _); subst ei2
    have ei3 := calcIc_uniq V E hNE hM hi3 (icV_spec V E hNE hM (D_lblV V E hNE hM v) _); subst ei3
    have ei4 := calcIc_uniq V E hNE hM hi4 (icV_spec V E hNE hM (IsNumV V E hNE hM w ⟨k, hk⟩) _); subst ei4
    have er := calcIc_uniq V E hNE hM hr (icV_spec V E hNE hM (IsNumV V E hNE hM v ⟨k, hk⟩) _); subst er
    exact IsNumV_uniq V E hNE hM v w hv hw hne ⟨k, hk⟩
  · intro v hv z hz dv e0 fz i1 i2 r hdv he0 hfz hi1 hi2 hr
    have ez : z = (numV V E hNE hM 0).val := empty_uniq V E hNE hM hz (numV_spec V E hNE hM 0)
    have hzk : NatObject E z := ez ▸ (numV V E hNE hM 0).2
    have his : isNum v z = (IsNumV V E hNE hM v (numV V E hNE hM 0)).val := by
      simp only [isNum, dif_pos hzk]
      have : (⟨z, hzk⟩ : NatV V E) = numV V E hNE hM 0 := Subtype.ext ez
      rw [this]
    rw [his] at hr
    have edv : dv = (D_lblV V E hNE hM v).val := by
      generalize hm : chi [v, 10] (fDomE 1 0) = m at hdv
      have h := numeral_eq_numV V E hNE hM hdv
      rw [← hm, ← D_lbl_def] at h; exact h
    have ee0 : e0 = (C_emptyV V E hNE hM).val := by
      generalize hm : chi [10] (fEmpty 0) = m at he0
      have h := numeral_eq_numV V E hNE hM he0
      rw [← hm, ← C_empty_def] at h; exact h
    have efz : fz = (numV V E hNE hM (chi [v, 10] (J_trans 1 (fEmpty 0)))).val := by
      generalize hm : chi [v, 10] (J_trans 1 (fEmpty 0)) = m at hfz ⊢
      exact numeral_eq_numV V E hNE hM hfz
    subst edv; subst ee0; subst efz
    have ei1 := calcIc_uniq V E hNE hM hi1 (icV_spec V E hNE hM (C_emptyV V E hNE hM) _); subst ei1
    have ei2 := calcIc_uniq V E hNE hM hi2 (icV_spec V E hNE hM (D_lblV V E hNE hM v) _); subst ei2
    have er := calcIc_uniq V E hNE hM hr (icV_spec V E hNE hM (IsNumV V E hNE hM v (numV V E hNE hM 0)) _); subst er
    exact IsNumV_zero V E hNE hM v hv
  · intro u v hu hv hne k k' hk hsk du dv e0 suv i1 i2 i3 i4 r hdu hdv he0 hsuv hi1 hi2 hi3 hi4 hr
    have hk' : NatObject E k' := by
      obtain ⟨b, hb, hbn⟩ := succ_exists V E hNE hM hk
      exact (succ_uniq V E hNE hM hsk hb).symm ▸ hbn
    have hisu : isNum u k = (IsNumV V E hNE hM u ⟨k, hk⟩).val := dif_pos hk
    have hisv : isNum v k' = (IsNumV V E hNE hM v ⟨k', hk'⟩).val := dif_pos hk'
    rw [hisu] at hr; rw [hisv] at hi4
    have edu : du = (D_lblV V E hNE hM u).val := by
      generalize hm : chi [u, 10] (fDomE 1 0) = m at hdu
      have h := numeral_eq_numV V E hNE hM hdu
      rw [← hm, ← D_lbl_def] at h; exact h
    have edv : dv = (D_lblV V E hNE hM v).val := by
      generalize hm : chi [v, 10] (fDomE 1 0) = m at hdv
      have h := numeral_eq_numV V E hNE hM hdv
      rw [← hm, ← D_lbl_def] at h; exact h
    have ee0 : e0 = (C_emptyV V E hNE hM).val := by
      generalize hm : chi [10] (fEmpty 0) = m at he0
      have h := numeral_eq_numV V E hNE hM he0
      rw [← hm, ← C_empty_def] at h; exact h
    have esuv : suv = (S_lblV V E hNE hM u v).val := by
      generalize hm : chi [u, v, 10] (J_trans 2 (fSucc 0 1)) = m at hsuv
      have h := numeral_eq_numV V E hNE hM hsuv
      rw [← hm, ← S_lbl_def] at h; exact h
    subst edu; subst edv; subst ee0; subst esuv
    have ei1 := calcIc_uniq V E hNE hM hi1 (icV_spec V E hNE hM (C_emptyV V E hNE hM) (S_lblV V E hNE hM u v)); subst ei1
    have ei2 := calcIc_uniq V E hNE hM hi2 (icV_spec V E hNE hM (D_lblV V E hNE hM v) _); subst ei2
    have ei3 := calcIc_uniq V E hNE hM hi3 (icV_spec V E hNE hM (D_lblV V E hNE hM u) _); subst ei3
    have ei4 := calcIc_uniq V E hNE hM hi4 (icV_spec V E hNE hM (IsNumV V E hNE hM v ⟨k', hk'⟩) _); subst ei4
    have er := calcIc_uniq V E hNE hM hr (icV_spec V E hNE hM (IsNumV V E hNE hM u ⟨k, hk⟩) _); subst er
    exact IsNumV_succ V E hNE hM u v hu hv hne ⟨k, hk⟩ ⟨k', hk'⟩ hsk

end FinalCtx

end SolSigma1Final

theorem solution :
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∃ (n11 n12 : V → V) (isNum : Nat → V → V) (fP : Formula) (ps : Nat → V),
        Bound fP 11 ∧
        (∀ k, PalomarZF207History.NatObject E k →
          PalomarZF207History.NatObject E (n11 k) ∧ PalomarZF207History.NatObject E (n12 k)) ∧
        (∀ k r11 r12, PalomarZF207History.NatObject E k →
          (eval E fP (pushValue (pushValue (pushValue ps k) r11) r12) ↔
            PalomarZF207History.NatObject E r11 ∧ PalomarZF207History.NatObject E r12 ∧
            r11 = n11 k ∧ r12 = n12 k)) ∧
        (∀ m : Nat, ∀ km, PalomarZF207History.Numeral E m km →
          PalomarZF207History.Numeral E
            (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fNum m 0)))
            (n11 km)) ∧
        (∀ v : Nat, 14 ≤ v → ∀ k, PalomarZF207History.NatObject E k →
          PalomarZF207History.NatObject E (isNum v k) ∧
          ∃ v11 d11 eq11v a1 a2 n2 u2,
            PalomarZF207History.Numeral E 11 v11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.fDomE 1 0)) d11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, v, 10] (PalomarZF207ChiGate.fEqE 2 0 1)) eq11v ∧
            (∃ ne i1, PalomarZF207Internal.CalcNc E eq11v ne ∧ PalomarZF207Internal.CalcIc E (n11 k) ne i1 ∧ PalomarZF207Internal.CalcNc E i1 a1) ∧
            (∃ na1 i2, PalomarZF207Internal.CalcNc E a1 na1 ∧ PalomarZF207Internal.CalcIc E d11 na1 i2 ∧ PalomarZF207Internal.CalcNc E i2 a2) ∧
            PalomarZF207Internal.CalcNc E a2 n2 ∧ PalomarZF207Internal.CalcUc E v11 n2 u2 ∧
            PalomarZF207Internal.CalcNc E u2 (isNum v k)) ∧
        (∀ w v : Nat, 12 ≤ w → 14 ≤ v → w ≠ v → ∀ k, PalomarZF207History.NatObject E k →
          ∀ vw e0 u i r,
            PalomarZF207History.Numeral E w vw →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207Internal.CalcUc E vw (isNum v k) u →
            PalomarZF207Internal.CalcIc E (isNum v k) u i →
            PalomarZF207Internal.CalcIc E e0 i r →
            PalomarZF207ChiGate.InternalProvC E r) ∧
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
            PalomarZF207ChiGate.InternalProvC E r) ∧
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
            PalomarZF207ChiGate.InternalProvC E r) ∧
        (∀ v : Nat, 14 ≤ v → ∀ z, PalomarZF207History.Empty E z →
          ∀ dv e0 fz i1 i2 r,
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.fDomE 1 0)) dv →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [v, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fEmpty 0))) fz →
            PalomarZF207Internal.CalcIc E e0 fz i1 →
            PalomarZF207Internal.CalcIc E dv i1 i2 →
            PalomarZF207Internal.CalcIc E (isNum v z) i2 r →
            PalomarZF207ChiGate.InternalProvC E r) ∧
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
            PalomarZF207ChiGate.InternalProvC E r) :=
  fun V E hNE hM => SolSigma1Final.isnum_system_main V E hNE hM
