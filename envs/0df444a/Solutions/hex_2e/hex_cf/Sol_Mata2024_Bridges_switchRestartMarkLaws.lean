-- Prove2me | solution 1 for Mata2024.Bridges.switchRestartMarkLaws
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:47:42.237953+00:00
-- url     : https://prove2.me/submissions/6d49205d-b634-463e-92f0-d52235d62800

import Theorems.hex_d9.hex_34.Thm_Mata2024_Bridges_independentDisjointFamilies
import Theorems.hex_f2.hex_43.Thm_Mata2024_Bridges_independentFamilyLaw
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) (hij : i ≠ j) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let H := S.mark (0,i,j)
    let M (ω : Ω) (a : A) := S.mark (a.val.1+1,a.val.2.1,a.val.2.2) ω
    IndepFun H M (S.Pmap i) ∧
      (S.Pmap i).map H = S.jumpLaw i j ∧
      (S.Pmap i).map M = (S.Pmap j).map (fun ω (a : A) => S.mark a.val ω) := by
  dsimp only
  have H := hS
  obtain ⟨_,_,_,_,_,hM,_,_,_,_,hML,hInd,_⟩ := H
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let f (_ : Unit) : ℕ×E×E := (0,i,j)
  let g (a : A) : ℕ×E×E := (a.val.1+1,a.val.2.1,a.val.2.2)
  have hg : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h)) (by simpa only [g] using congrArg (fun z : ℕ×E×E => z.2) h)
  have hfg : Disjoint (range f) (range g) := by
    refine Set.disjoint_left.mpr ?_
    rintro a ⟨⟨⟩,rfl⟩ ⟨k,hk⟩
    exact Nat.succ_ne_zero _ (congrArg Prod.fst hk)
  have hm (a : ℕ×E×E) : Measurable (S.mark a) := hM a.1 a.2.1 a.2.2
  have h := Mata2024.Bridges.independentDisjointFamilies (S.Pmap i) S.mark hm (hInd i).2.1 f g hfg
  have h' := h.comp (measurable_pi_apply ()) measurable_id
  refine ⟨h',hML i 0 i j hij,?_⟩
  apply Mata2024.Bridges.independentFamilyLaw (S.Pmap i) (S.Pmap j)
    (fun a : A => S.mark (g a)) (fun a : A => S.mark a.val) (fun a => hm (g a)) (fun a => hm a.val)
    ((hInd i).2.1.precomp hg) ((hInd j).2.1.precomp Subtype.val_injective)
  intro a
  exact (hML i (a.val.1+1) a.val.2.1 a.val.2.2 a.property).trans (hML j a.val.1 a.val.2.1 a.val.2.2 a.property).symm
