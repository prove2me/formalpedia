-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.history_independent_round_compression
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T11:10:42.723182+00:00
-- url     : https://prove2.me/submissions/21c48efa-6f0d-4fbb-badc-fe1bb9ac58db

import Theorems.hex_76.hex_7b.Thm_StudentTeacher976_Adaptivity_causal_block_round_compression
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity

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
namespace StudentTeacher976.Adaptivity.HistoryIndependentViaBlocks
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem positive_resources {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) (hw : StudentWins P r q f) :
    ∀ n,0<resource r n ∧ 0<resource q n := by
  intro n
  let x : Word := List.replicate n false
  let H : List (List Word) := List.replicate (resource r n)
    (List.replicate (resource q n) (List.replicate (P.refutationLength.eval n) false))
  have hH : HistoryShape (resource r x.length) (resource q x.length) (P.refutationLength.eval x.length) H := by
    refine ⟨by simp [H,x],?_⟩
    intro B hB
    have he : B=List.replicate (resource q n) (List.replicate (P.refutationLength.eval n) false) :=
      (List.mem_replicate.mp hB).2
    subst B
    refine ⟨by simp [x],?_⟩
    intro z hz
    have hez : z=List.replicate (P.refutationLength.eval n) false := (List.mem_replicate.mp hz).2
    rw [hez,List.length_replicate]
    simp [x]
  obtain ⟨t,ht,j,hj,hh⟩ := hw x H hH
  have htr : t<resource r n := by simpa only [x,List.length_replicate] using ht
  have hjq : j<resource q n := by simpa only [x,List.length_replicate] using hj
  omega

theorem compress {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (hdep : ∀ x t H K,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) K →
      f x t H=f x t K) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P (fun _ => 1) (fun n => r n*q n) g ∧
      StudentWins P (fun _ => 1) (fun n => r n*q n) g := by
  have hone : PolyTimeLength (fun _ => 1) := by
    change InFP 0 (fun _ : Word => [true])
    exact pure_inFP 0 _ (ComputableTidilyInPolyTime.const [true])
  have hpos := positive_resources P r q f hwin
  apply causal_block_round_compression i P (fun _ => 1) r q hone hr hq
    (fun n => (hpos n).1) (fun n => (hpos n).2) f hf
    (by simpa only [one_mul] using hshape) (by simpa only [one_mul] using hwin)
  intro x a H K ha hH hK hprefix
  apply hdep x a H K
  · simpa only [resource,one_mul] using ha
  · exact hH
  · exact hK
end StudentTeacher976.Adaptivity.HistoryIndependentViaBlocks
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (hdep : ∀ x t H K,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) K →
      f x t H=f x t K) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P (fun _ => 1) (fun n => r n*q n) g ∧
      StudentWins P (fun _ => 1) (fun n => r n*q n) g := HistoryIndependentViaBlocks.compress P r q hr hq f hf hshape hwin hdep
end
