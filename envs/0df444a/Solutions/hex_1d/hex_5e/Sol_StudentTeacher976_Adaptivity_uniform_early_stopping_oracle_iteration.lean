-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_early_stopping_oracle_iteration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T13:12:00.303348+00:00
-- url     : https://prove2.me/submissions/143b972c-841c-4de2-8801-c3b321616e95

import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_e9.hex_4a.Thm_StudentTeacher976_Adaptivity_uniform_bounded_oracle_iteration
import Theorems.hex_c0.hex_65.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_conditional

set_option autoImplicit false

section
set_option autoImplicit false
open QAdvFew.PoQOracle
namespace StudentTeacher976.Adaptivity

private def haltMachine (b : Bool) : OTM where
  k := 0
  g := 0
  δ := fun _ a c => (if b then 1 else 2, a, 1, c, 1)

private theorem haltMachine_result (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).result O x 1 = some b := by
  cases b <;> rfl

private theorem altLen_const (lengths : List ℕ) (start : Bool) (P : Prop) :
    AvgPHETH.AltLen lengths start (fun _ => P) ↔ P := by
  induction lengths generalizing start with
  | nil => rfl
  | cons n ns ih =>
    cases start with
    | false =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · intro h; exact h (List.replicate n false) (by simp)
      · exact fun h _ _ => h
    | true =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · rintro ⟨w, hw, h⟩; exact h
      · intro h; exact ⟨List.replicate n false, by simp, h⟩

 theorem empty_mem_sigma (i : ℕ) : (∅ : Language) ∈ Sigma i := by
  refine ⟨haltMachine false, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result false (fun _ => false) s)
  · intro x
    simp only [Set.mem_empty_iff_false]
    have hres : ∀ ys : List Word,
        (haltMachine false).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ False := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true False).symm

 theorem univ_mem_sigma (i : ℕ) : (Set.univ : Language) ∈ Sigma i := by
  refine ⟨haltMachine true, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) s)
  · intro x
    simp only [Set.mem_univ]
    have hres : ∀ ys : List Word,
        (haltMachine true).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ True := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true True).symm

private theorem bitOf_symOf (g : ℕ) (b : Bool) : OTM.bitOf (OTM.symOf g b) = some b := by
  cases b <;> rfl

theorem init_readBits (M : OTM) (x : Word) :
    OTM.readBits (M.init x).work (M.init x).whi = x := by
  classical
  have hmap : (List.range (x.length + 1)).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ))) =
      x.map some ++ [none] := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hj : j < x.length
      · rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
        have hji : (j : ℤ) < x.length := by exact_mod_cast hj
        simp only [OTM.init, Int.natCast_nonneg, hji, and_self, if_true, Int.toNat_natCast]
        rw [List.getD_eq_getElem _ _ hj, bitOf_symOf]
      · have heq : j = x.length := by simp only [List.length_map, List.length_range] at hj1; omega
        subst j
        simp [OTM.init, OTM.bitOf, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < M.g + 3 by omega)]
  unfold OTM.readBits
  change ((List.map (fun j : ℤ => OTM.bitOf ((M.init x).work j))
      ((List.range ((x.length : ℤ) + 1).toNat).flatMap (fun j : ℕ => [(j : ℤ)]))).takeWhile
      (·.isSome)).reduceOption = x
  rw [← List.map_eq_flatMap, List.map_map]
  change (((List.range ((x.length : ℤ) + 1).toNat).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ)))).takeWhile
      (·.isSome)).reduceOption = x
  have hnat : ((x.length : ℤ) + 1).toNat = x.length + 1 := by omega
  rw [hnat, hmap]
  clear hmap hnat
  induction x with
  | nil => rfl
  | cons b x ih => simpa using congrArg (List.cons b) ih

private theorem haltMachine_output (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).output O x 1 = x := by
  change OTM.readBits (Function.update ((haltMachine b).init x).work 0
      (((haltMachine b).init x).work 0)) (max (x.length : ℤ) 0) = x
  rw [Function.update_eq_self, max_eq_left (by omega)]
  exact init_readBits (haltMachine b) x

 theorem inFP_id (i : ℕ) : InFP i (fun x => x) := by
  refine ⟨fun _ => false, haltMachine true, 1, ?_, ?_⟩
  · simpa using empty_mem_sigma i
  · intro x
    constructor
    · simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) x)
    · simpa using haltMachine_output true (fun _ => false) x

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem pure_word_machine (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) (O : Oracle) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ x : Word,
      M.result O x (p.eval x.length)=some ((f x).headD false) ∧
      M.output O x (p.eval x.length)=f x := by
  obtain ⟨M,hM⟩ := pure_function_native_realization f hf.computableInPolyTime
  obtain ⟨p,hp⟩ := hM O
  exact ⟨M,p,hp⟩

theorem pure_inFP (i : ℕ) (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) : InFP i f := by
  obtain ⟨M,p,hM⟩ := pure_word_machine f hf (fun _ => false)
  refine ⟨fun _ => false,M,p,by simpa using empty_mem_sigma i,?_⟩
  intro x
  exact ⟨by rw [(hM x).1]; rfl,(hM x).2⟩

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.UniformEarlyStopping
open QAdvFew.PoQOracle Turing.MultiTapeTM
private def stopped (F C : Word → Word) (s : Word) : Word :=
  if (C s).headD false then s else F s
private theorem stopped_prefix (F C : Word → Word) (s : Word) (t : ℕ) :
    ∃ j≤t, (stopped F C)^[t] s = F^[j] s ∧
      (j=t ∨ (C (F^[j] s)).headD false=true) ∧
      ∀ k<j,(C (F^[k] s)).headD false=false := by
  induction t with
  | zero =>
    refine ⟨0,le_rfl,rfl,Or.inl rfl,?_⟩
    intro k hk
    omega
  | succ t ih =>
    obtain ⟨j,hj,hvalue,hterm,hpre⟩ := ih
    by_cases hh : (C (F^[j] s)).headD false=true
    · refine ⟨j,hj.trans (Nat.le_succ t),?_,Or.inr hh,hpre⟩
      calc
        (stopped F C)^[t+1] s = stopped F C ((stopped F C)^[t] s) := by
          rw [Function.iterate_succ_apply']
        _ = stopped F C (F^[j] s) := congrArg (stopped F C) hvalue
        _ = F^[j] s := by simp only [stopped,if_pos hh]
    · have he : j=t := hterm.resolve_right hh
      subst j
      have hc : (C (F^[t] s)).headD false=false := by
        cases h : (C (F^[t] s)).headD false
        · rfl
        · exact False.elim (hh h)
      refine ⟨t+1,le_rfl,?_,Or.inl rfl,?_⟩
      · calc
          (stopped F C)^[t+1] s = stopped F C ((stopped F C)^[t] s) := by
            rw [Function.iterate_succ_apply']
          _ = stopped F C (F^[t] s) := congrArg (stopped F C) hvalue
          _ = F (F^[t] s) := by simp only [stopped,hc,Bool.false_eq_true,↓reduceIte]
          _ = F^[t+1] s := by rw [Function.iterate_succ_apply']
      · intro k hk
        by_cases hkt : k<t
        · exact hpre k hkt
        · have he : k=t := by omega
          subst k
          exact hc
/-- Stop at the first true condition, within the original bounded orbit. -/
theorem uniform (i : ℕ) (F C : Word → Word) (hF : InFP i F) (hC : InFP i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ)
    (horbit : ∀ x : Word,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    InFP i (fun x => S^[(prep x).1] (prep x).2) ∧
      ∀ x : Word, ∃ j≤(prep x).1,
        S^[(prep x).1] (prep x).2 = F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := by
  have hS : InFP i (stopped F C) := uniform_oracle_function_conditional i C
    (fun s => s) F hC (pure_inFP i _ ComputableTidilyInPolyTime.id') hF
  have hbound : ∀ x : Word,∀ t≤(prep x).1,
      ((stopped F C)^[t] (prep x).2).length≤B.eval x.length := by
    intro x t ht
    obtain ⟨j,hj,hvalue,hterm,hpre⟩ := stopped_prefix F C (prep x).2 t
    rw [hvalue]
    exact horbit x j (hj.trans ht)
  exact ⟨uniform_bounded_oracle_iteration i (stopped F C) hS prep hp B hbound,
    fun x => stopped_prefix F C (prep x).2 (prep x).1⟩
end StudentTeacher976.Adaptivity.UniformEarlyStopping
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM
theorem solution (i : ℕ) (F C : Word → Word) (hF : InFP i F) (hC : InFP i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ)
    (horbit : ∀ x : Word,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    InFP i (fun x => S^[(prep x).1] (prep x).2) ∧
      ∀ x : Word, ∃ j≤(prep x).1,
        S^[(prep x).1] (prep x).2 = F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := UniformEarlyStopping.uniform i F C hF hC prep hp B horbit
end
