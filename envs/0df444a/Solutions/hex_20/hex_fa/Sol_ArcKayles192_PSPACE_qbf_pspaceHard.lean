-- Prove2me | solution 1 for ArcKayles192.PSPACE.qbf_pspaceHard
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:54:20.635189+00:00
-- url     : https://prove2.me/submissions/3805ea39-8059-40c2-bcb1-ccd3356e9805

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH
import Theorems.hex_cc.hex_11.Thm_ArcKayles192_PSPACE_QBFH_encCfg_inj
import Theorems.hex_bc.hex_fe.Thm_ArcKayles192_PSPACE_QBFH_run_bound
import Theorems.hex_41.hex_79.Thm_ArcKayles192_PSPACE_QBFH_step_polytime
import Theorems.hex_6f.hex_b3.Thm_ArcKayles192_PSPACE_QBFH_qbfOf_holds_iff
import Theorems.hex_6e.hex_a0.Thm_ArcKayles192_PSPACE_QBFH_build_polytime
import Theorems.hex_e8.hex_c2.Thm_ArcKayles192_PSPACE_QBFH_prep_polytime
import Theorems.hex_3d.hex_12.Thm_AMRangeAvoid_Characterization_Aux_circuit_compiler
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime

section
namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem ucode_length (B j : ℕ) : (ucode B j).length = B := by
  simp only [ucode, List.length_append, List.length_replicate]; omega

theorem flatMap_const_length {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, h, ih]; ring

theorem encCfg_length (M : FinTM2) (P : ℕ) (c : CfgT M) :
    (encCfg M P c).length = encLen M P := by
  unfold encCfg encLen
  rw [List.length_append, List.length_append, ucode_length, ucode_length,
    flatMap_const_length _ _ (P * width M)]
  · have : (kList M).length = Fintype.card M.K := by simp [kList]
    rw [this]; ring
  · intro k
    rw [flatMap_const_length _ _ (width M)]
    · simp
    · intro i; exact ucode_length _ _

end ArcKayles192.PSPACE.QBFH
end

section
namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem stepAux_sym (M : FinTM2) :
    ∀ (q : Turing.TM2.Stmt M.Γ M.Λ M.σ), pushed M q ⊆ ⋃ l, pushed M (M.m l) →
    ∀ (v : M.σ) (S : ∀ k, List (M.Γ k)), (∀ k, ∀ γ ∈ S k, γ ∈ Sym M k) →
    ∀ k, ∀ γ ∈ (Turing.TM2.stepAux q v S).stk k, γ ∈ Sym M k := by
  intro q
  induction q with
  | push k' f q ih =>
    intro hq v S hS
    apply ih (fun x hx => hq (Or.inr hx))
    intro k γ hγ
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.mem_cons] at hγ
      rcases hγ with rfl | hγ
      · exact Or.inl (hq (Or.inl ⟨v, rfl⟩))
      · exact hS _ _ hγ
    · rw [Function.update_of_ne hk] at hγ; exact hS _ _ hγ
  | peek k' f q ih => intro hq v S hS; exact ih hq _ _ hS
  | pop k' f q ih =>
    intro hq v S hS
    apply ih hq
    intro k γ hγ
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at hγ
      exact hS _ _ (List.mem_of_mem_tail hγ)
    · rw [Function.update_of_ne hk] at hγ; exact hS _ _ hγ
  | load a q ih => intro hq v S hS; exact ih hq _ _ hS
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro hq v S hS
    simp only [Turing.TM2.stepAux]
    cases p v
    · exact ih₂ (fun x hx => hq (Or.inr hx)) v S hS
    · exact ih₁ (fun x hx => hq (Or.inl hx)) v S hS
  | goto l => intro _ v S hS; exact hS
  | halt => intro _ v S hS; exact hS

theorem sym_reach (M : FinTM2) (l : List (M.Γ M.k₀)) (c : CfgT M)
    (h : StateTransition.Reaches M.step (initList M l) c) :
    ∀ k, ∀ γ ∈ c.stk k, γ ∈ Sym M k := by
  induction h with
  | refl =>
    intro k γ _
    by_cases hk : k = M.k₀
    · exact Or.inr (Or.inl hk)
    · simp [initList, hk] at *
  | @tail b c' _ hbc ih =>
    rcases b with ⟨_ | lab, v, S⟩
    · simp [FinTM2.step, Turing.TM2.step] at hbc
      exact absurd hbc (Option.not_mem_none _)
    · have hbc' : c' = Turing.TM2.stepAux (M.m lab) v S := by
        simp only [FinTM2.step, Turing.TM2.step] at hbc
        exact (Option.mem_some_iff.mp hbc).symm
      subst hbc'
      exact stepAux_sym M (M.m lab) (fun x hx => Set.mem_iUnion.2 ⟨lab, hx⟩) v S ih

end ArcKayles192.PSPACE.QBFH
end

section
namespace ArcKayles192.PSPACE.QBFH
open Turing AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Aux
  OptimalQueuingComplexity.Restless

theorem ofFn_getD_eq (N : ℕ) (y : List Bool) (hy : y.length = N) :
    List.ofFn (fun i : Fin N => y.getD i false) = y := by
  subst hy
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getD_eq_getElem?_getD]

noncomputable def transferOut {α β : Type} {ea : α → List Bool} {g : α → List Bool}
    {eb : β → List Bool} {f : α → β}
    (T : TM2ComputableInPolyTime ea (fun b : List Bool => b) g) (h : ∀ a, g a = eb (f a)) :
    TM2ComputableInPolyTime ea eb f :=
  ⟨T.toTM2ComputableAux, T.time, fun a => by
    have := T.outputsFun a
    rw [h a] at this
    exact this⟩

theorem reaches_iterate (M : FinTM2) (c0 : CfgT M) (t : ℕ) :
    StateTransition.Reaches M.step c0 ((stepTotal M)^[t] c0) := by
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize hc : (stepTotal M)^[t] c0 = c at ih
    cases hs : M.step c with
    | none =>
      have : stepTotal M c = c := by simp only [stepTotal, hs]; rfl
      rw [this]; exact ih
    | some c' =>
      have : stepTotal M c = c' := by simp only [stepTotal, hs]; rfl
      rw [this]; exact Relation.ReflTransGen.tail ih hs

theorem haltList_stk_ne (M : FinTM2) (s : List (M.Γ M.k₁)) (k : M.K) (hk : k ≠ M.k₁) :
    (haltList M s).stk k = [] := by
  simp [haltList, hk]

theorem haltList_stk_k1 (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

theorem stackSize_haltList (M : FinTM2) (x : M.Γ M.k₁) :
    stackSize M (haltList M [x]) = 1 := by
  unfold stackSize
  rw [Finset.sum_eq_single M.k₁]
  · rw [haltList_stk_k1]; rfl
  · intro k _ hk; rw [haltList_stk_ne M _ k hk]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem good_haltList (M : FinTM2) (P : ℕ) (x : M.Γ M.k₁) (hP : 1 ≤ P) :
    Good M P (haltList M [x]) := by
  refine ⟨fun k γ hγ => ?_, by rw [stackSize_haltList]; exact hP⟩
  by_cases hk : k = M.k₁
  · exact Or.inr (Or.inr hk)
  · rw [haltList_stk_ne M _ k hk] at hγ; simp at hγ

theorem qbf_pspaceHard_glue :
    PSPACEHard QBFBackdoor.encCNF (fun I : QBFBackdoor.CNFInst => I.φ.holds) := by
  intro L hL
  obtain ⟨g, h, p, hg, hspace⟩ := hL

  have : Finite (h.tm.Γ h.tm.k₁) := Finite.of_equiv Bool h.outputAlphabet.symm
  let M := h.tm
  let inv : Bool → M.Γ M.k₀ := h.inputAlphabet.invFun
  let oinv : Bool → M.Γ M.k₁ := h.outputAlphabet.invFun
  obtain ⟨hs, hsPoly, hsSpec⟩ := step_polytime M
  obtain ⟨F, hF, hFspec⟩ := circuit_compiler hs hsPoly

  let P : List Bool → ℕ := fun w => p.eval w.length
  let N : List Bool → ℕ := fun w => encLen M (P w)
  let Cof : List Bool → Circuit := fun w =>
    Classical.choose (hFspec (List.replicate (P w) true) (N w) (N w))
  have hC : ∀ w, F (tupleCode [List.replicate (P w) true, List.replicate (N w) true,
        List.replicate (N w) true]) = (Cof w).code ∧ (Cof w).valid = true ∧
      (Cof w).inputs = N w ∧ (Cof w).outputs.length = N w ∧
      ∀ z : Word (N w), (Cof w).eval (wordBits z) = List.ofFn (fun i : Fin (N w) =>
        (hs (tupleCode [List.replicate (P w) true, wordBits z])).getD i false) :=
    fun w => Classical.choose_spec (hFspec (List.replicate (P w) true) (N w) (N w))
  let c0 : List Bool → CfgT M := fun w => initList M (w.map inv)
  let X : List Bool → List Bool := fun w => encCfg M (P w) (c0 w)
  let Y : List Bool → List Bool := fun w => encCfg M (P w) (haltList M [oinv true])
  let f : List Bool → QBFBackdoor.CNFInst := fun w => qbfOf (N w) (N w) (Cof w) (X w) (Y w)
  refine ⟨f, ?_, ?_⟩
  ·
    obtain ⟨prep, hprep, hprepSpec⟩ := prep_polytime M inv (oinv true) p F hF
    obtain ⟨build, hbuild, hbuildSpec⟩ := build_polytime
    obtain ⟨T⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime hprep.some hbuild.some
    refine ⟨transferOut T (fun w => ?_)⟩
    show build (prep w) = QBFBackdoor.encCNF (f w)
    rw [hprepSpec w]
    have hw := hC w
    have h1 : F (tupleCode [List.replicate (p.eval w.length) true,
        List.replicate (encLen M (p.eval w.length)) true,
        List.replicate (encLen M (p.eval w.length)) true]) = (Cof w).code := hw.1
    rw [h1]
    exact hbuildSpec (N w) (N w) (Cof w) (X w) (Y w) hw.2.1 hw.2.2.1 hw.2.2.2.1
      (encCfg_length _ _ _) (encCfg_length _ _ _)
  ·
    intro w
    have hw := hC w
    have hgood : ∀ c, StateTransition.Reaches M.step (c0 w) c → Good M (P w) c := fun c hc =>
      ⟨sym_reach M _ c hc, hspace w c hc⟩

    have hcirc : ∀ c : CfgT M, Good M (P w) c → Good M (P w) (stepTotal M c) →
        (Cof w).eval (encCfg M (P w) c) = encCfg M (P w) (stepTotal M c) := by
      intro c hc hc'
      have hz := hw.2.2.2.2 (bitsWord (N w) (encCfg M (P w) c))
      have hb : wordBits (bitsWord (N w) (encCfg M (P w) c)) = encCfg M (P w) c :=
        ofFn_getD_eq _ _ (encCfg_length _ _ _)
      rw [hb] at hz
      rw [hz, hsSpec (P w) c hc hc']
      exact ofFn_getD_eq _ _ (encCfg_length _ _ _)
    have hiter : ∀ t, (Cof w).eval^[t] (X w) = encCfg M (P w) ((stepTotal M)^[t] (c0 w)) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        exact hcirc _ (hgood _ (reaches_iterate M _ t)) (by
          rw [← Function.iterate_succ_apply' (stepTotal M)]
          exact hgood _ (reaches_iterate M _ (t + 1)))

    have hout := h.outputsFun w
    let cf : CfgT M := haltList M [oinv (g w)]
    have hev : StateTransition.EvalsTo M.step (c0 w) (some cf) := hout
    have hrun : (stepTotal M)^[2 ^ N w] (c0 w) = cf :=
      run_bound M (P w) (c0 w) cf hgood hev rfl
    have hcfgood : Good M (P w) cf := by
      rw [← hrun]; exact hgood _ (reaches_iterate M _ _)
    have hP : 1 ≤ P w := by
      have := hcfgood.2; rw [stackSize_haltList] at this; exact this
    have hsem := qbfOf_holds_iff (N w) (N w) (Cof w) (X w) (Y w) hw.2.1 hw.2.2.1 hw.2.2.2.1
      (encCfg_length _ _ _) (encCfg_length _ _ _)
    show w ∈ L ↔ (f w).φ.holds
    rw [show (f w).φ.holds ↔ _ from hsem, hiter, hrun]
    refine (hg w).symm.trans ?_
    constructor
    · intro hgw
      show encCfg M (P w) cf = encCfg M (P w) (haltList M [oinv true])
      simp only [cf, hgw]
    · intro he
      have := encCfg_inj M (P w) _ _ hcfgood (good_haltList M (P w) _ hP) he
      have h2 := congrArg (fun c : CfgT M => c.stk M.k₁) this
      simp only [cf, haltList_stk_k1, List.cons.injEq, and_true] at h2
      have h3 := congrArg h.outputAlphabet h2
      simpa [oinv] using h3

end ArcKayles192.PSPACE.QBFH
end

theorem solution : OptimalQueuingComplexity.Restless.PSPACEHard QBFBackdoor.encCNF
    (fun I : QBFBackdoor.CNFInst => I.φ.holds) :=
  ArcKayles192.PSPACE.QBFH.qbf_pspaceHard_glue
