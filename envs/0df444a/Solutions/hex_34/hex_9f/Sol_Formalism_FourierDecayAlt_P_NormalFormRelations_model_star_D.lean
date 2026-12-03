-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.model_star_D
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:23:30.243655+00:00
-- url     : https://prove2.me/submissions/6edb37ad-2445-473b-ac47-a302aa20d20e

import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn
import Theorems.hex_f8.hex_77.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_star_c
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}


set_option autoImplicit false

private theorem star_prod_commuting {A : Type*} [Monoid A] [StarMul A]
    (s : List A)
    (h : ∀ a ∈ s, ∀ b ∈ s, Commute (star a) (star b)) :
    star s.prod = (s.map star).prod := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have hs : ∀ x ∈ s, ∀ y ∈ s, Commute (star x) (star y) := by
      intro x hx y hy
      exact h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have hc : Commute (star a) ((s.map star).prod) := by
      apply Commute.list_prod_right
      intro b hb
      rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
      exact h a (List.mem_cons_self ..) c (List.mem_cons_of_mem a hc)
    rw [List.prod_cons, star_mul, ih hs, List.map_cons, List.prod_cons]
    exact hc.eq.symm

private theorem star_ofFn_commuting {A : Type*} [Monoid A] [StarMul A]
    {r : ℕ} (f g : Fin r → A)
    (hs : ∀ i, star (f i) = g i)
    (hc : ∀ i j, Commute (g i) (g j)) :
    star (List.ofFn f).prod = (List.ofFn g).prod := by
  have h : ∀ a ∈ List.ofFn f, ∀ b ∈ List.ofFn f, Commute (star a) (star b) := by
    intro a ha b hb
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    rcases List.mem_ofFn.mp hb with ⟨j, rfl⟩
    simpa only [hs i, hs j] using hc i j
  rw [star_prod_commuting _ h]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  exact hs i

theorem solution (hM : MA.IsModelLevel P (MA.DQ P) L) : star L.Dr = L.Drb ∧ star L.Dri = L.Drbi := by
  constructor
  · change star (List.ofFn L.c).prod = (List.ofFn L.cb).prod
    apply star_ofFn_commuting L.c L.cb
    · intro i
      exact (model_star_c hM i).2.1
    · intro i j
      exact L.fns_comm _ (by simp [LevelData.fns]) _ (by simp [LevelData.fns])
  · change star (List.ofFn L.ci).prod = (List.ofFn L.cbi).prod
    apply star_ofFn_commuting L.ci L.cbi
    · intro i
      exact (model_star_c hM i).2.2
    · intro i j
      exact L.fns_comm _ (by simp [LevelData.fns]) _ (by simp [LevelData.fns])

end
