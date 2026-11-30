-- Prove2me | solution 1 for ForestPersuasion.Compact.lp_value_computable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:36:39.920428+00:00
-- url     : https://prove2.me/submissions/4f563f55-fe83-46c2-9410-cb61343034c8

import Theorems.hex_08.hex_df.Thm_Lax759944Proofs_GenericTimeSimulation_ramInTime_to_turingInPolynomialOverhead
import Definitions.hex_12.hex_93.Def_Turing_SubsequentialTransducer_run
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_e6.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Bits
import Definitions.hex_c7.hex_03.Def_ForestPersuasion_Symmetric_Encoding
import Theorems.hex_59.hex_17.Thm_Lax109476Proofs_RamUniformSolver_exists_exact_polynomial_time_solver
import Definitions.hex_61.hex_70.Def_ForestPersuasion_Compact_LP
import Theorems.hex_73.hex_c5.Thm_ForestPersuasion_Compact_lp_generator
import Theorems.hex_d3.hex_6c.Thm_Turing_SubsequentialTransducer_tm2_polytime
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Mathlib.Computability.TuringMachine.Computable

section
open Turing Lax759944.BinaryWordEncoding Polynomial

namespace ForestPersuasion.VALAux

theorem natPoly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

theorem ram_to_tm2 {f : List ℕ → List ℕ} (hf : Lax759944.RamPolytime.RamPolytime f) :
    Nonempty (TM2ComputableInPolyTime encode encode f) := by
  obtain ⟨p, wB, tB, hp⟩ := hf
  obtain ⟨H, wO, tO, hwle, hsim⟩ :=
    Lax759944Proofs.GenericTimeSimulation.ramInTime_to_turingInPolynomialOverhead p wB
  refine ⟨{ toTM2ComputableAux := H, time := tO.comp (X + tB), outputsFun := fun x => ?_ }⟩
  refine Classical.choice ?_
  obtain ⟨hfit, hrun⟩ := hp x
  obtain ⟨t, ht, hr⟩ := hrun (wO.eval (bitSize x)) (hwle _)
  obtain ⟨h⟩ := hsim x (f x) t hfit hr
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  rw [eval_comp, eval_add, eval_X]
  exact natPoly_eval_mono _ (Nat.add_le_add_left ht _)

end ForestPersuasion.VALAux
end

section
open Turing Turing.MultiTapeTM Lax759944.BinaryWordEncoding

namespace ForestPersuasion.VALAux

set_option backward.isDefEq.respectTransparency false in
inductive T2S where
  | start | inside | bit
  deriving DecidableEq, Fintype

def symOf (b : Bool) : Symbol := if b then .one else .zero

def t2step : T2S → Bool → T2S × List Symbol
  | .start, true => (.bit, [.separator])
  | .start, false => (.start, [.separator])
  | .inside, true => (.bit, [])
  | .inside, false => (.start, [])
  | .bit, b => (.inside, [symOf b])

def t2run : List Bool → List Symbol :=
  Turing.SubsequentialTransducer.run t2step (fun _ => []) .start

theorem t2_inside (w : List Bool) (rest : List Bool) :
    Turing.SubsequentialTransducer.run t2step (fun _ => []) .inside
      (w.flatMap (fun b => [true, b]) ++ false :: rest) =
      w.map symOf ++ Turing.SubsequentialTransducer.run t2step (fun _ => []) .start rest := by
  induction w with
  | nil => simp [Turing.SubsequentialTransducer.run, t2step]
  | cons b w ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
    simp only [Turing.SubsequentialTransducer.run, t2step, List.nil_append, List.singleton_append,
      List.cons_append]
    rw [ih]

theorem t2_frame (w : List Bool) (rest : List Bool) :
    Turing.SubsequentialTransducer.run t2step (fun _ => []) .start (frame w ++ rest) =
      (Symbol.separator :: w.map symOf) ++
        Turing.SubsequentialTransducer.run t2step (fun _ => []) .start rest := by
  cases w with
  | nil => simp [frame, Turing.SubsequentialTransducer.run, t2step]
  | cons b w =>
    have h := t2_inside w rest
    simp only [frame, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
      List.singleton_append] at h ⊢
    simp only [Turing.SubsequentialTransducer.run, t2step, List.cons_append,
      List.nil_append, List.map_cons]
    rw [h]

theorem t2run_encList (L : List ℕ) : t2run (encList encNat L) = encode L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold t2run at ih ⊢
    rw [encList_cons, t2_frame, ih]
    simp [encode, encodeNat, encNat_apply, symOf]


set_option backward.isDefEq.respectTransparency false in
inductive T3S where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6
  deriving DecidableEq, Fintype

def bitOf : Symbol → Bool
  | .one => true
  | _ => false

def t3step : T3S → Symbol → T3S × List Bool
  | .q0, .separator => (.q1, [])
  | .q0, _ => (.q0, [])
  | .q1, .separator => (.q2, [])
  | .q1, _ => (.q1, [])
  | .q2, .separator => (.q4, [false])
  | .q2, .one => (.q3, [])
  | .q2, .zero => (.q2, [])
  | .q3, .separator => (.q4, [true])
  | .q3, _ => (.q3, [])
  | .q4, .separator => (.q5, [false])
  | .q4, b => (.q4, [true, bitOf b])
  | .q5, .separator => (.q6, [false])
  | .q5, b => (.q5, [true, bitOf b])
  | .q6, _ => (.q6, [])

def t3fin : T3S → List Bool
  | .q5 => [false]
  | _ => []

def t3run : List Symbol → List Bool := Turing.SubsequentialTransducer.run t3step t3fin .q0

theorem r3_q6 (l : List Symbol) : Turing.SubsequentialTransducer.run t3step t3fin .q6 l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simpa [Turing.SubsequentialTransducer.run, t3step] using ih

theorem r3_q1 (w : List Bool) (R : List Symbol) : Turing.SubsequentialTransducer.run t3step t3fin .q1 (w.map symOf ++ R) = Turing.SubsequentialTransducer.run t3step t3fin .q1 R := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simpa [Turing.SubsequentialTransducer.run, t3step, symOf] using ih

theorem r3_q4 (w : List Bool) (R : List Symbol) :
    Turing.SubsequentialTransducer.run t3step t3fin .q4 (w.map symOf ++ Symbol.separator :: R) =
      w.flatMap (fun b => [true, b]) ++ false :: Turing.SubsequentialTransducer.run t3step t3fin .q5 R := by
  induction w with
  | nil => simp [Turing.SubsequentialTransducer.run, t3step]
  | cons b w ih =>
    cases b <;> simp [Turing.SubsequentialTransducer.run, t3step, symOf, bitOf, ih]

theorem r3_q5_end (w : List Bool) (R : List Symbol) (hR : R = [] ∨ ∃ R', R = Symbol.separator :: R') :
    Turing.SubsequentialTransducer.run t3step t3fin .q5 (w.map symOf ++ R) = w.flatMap (fun b => [true, b]) ++ [false] := by
  induction w with
  | nil =>
    rcases hR with rfl | ⟨R', rfl⟩
    · rfl
    · simp [Turing.SubsequentialTransducer.run, t3step, r3_q6]
  | cons b w ih =>
    cases b <;> simp [Turing.SubsequentialTransducer.run, t3step, symOf, bitOf, ih]

theorem lax_encodeNat (n : ℕ) : encodeNat n = Symbol.separator :: (Nat.bits n).map symOf := rfl

theorem encode_rest_shape (rest : List ℕ) :
    encode rest = [] ∨ ∃ R', encode rest = Symbol.separator :: R' := by
  cases rest with
  | nil => left; rfl
  | cons r rest =>
    right
    exact ⟨(Nat.bits r).map symOf ++ encode rest, by simp [encode, lax_encodeNat]⟩


theorem t3run_spec (t s a d : ℕ) (hs : s = 0 ∨ s = 1) (rest : List ℕ) :
    t3run (encode (t :: s :: a :: d :: rest)) =
      [decide (s = 1)] ++ ForestPersuasion.Symmetric.encodeNat a ++
        ForestPersuasion.Symmetric.encodeNat d := by
  have he : encode (t :: s :: a :: d :: rest) =
      encodeNat t ++ encodeNat s ++ encodeNat a ++ encodeNat d ++ encode rest := by
    simp [encode, List.append_assoc]
  rw [he]
  simp only [lax_encodeNat, t3run, List.cons_append, List.append_assoc]
  simp only [Turing.SubsequentialTransducer.run, t3step, List.nil_append]
  rw [r3_q1]
  rcases hs with rfl | rfl
  · have h0 : Nat.bits 0 = [] := by decide
    simp only [h0, List.map_nil, List.nil_append, Turing.SubsequentialTransducer.run,
      t3step]
    rw [r3_q4, r3_q5_end _ _ (encode_rest_shape rest)]
    simp [ForestPersuasion.Symmetric.encodeNat]
  · have h1 : Nat.bits 1 = [true] := by decide
    simp only [h1, List.map_cons, List.map_nil, symOf, List.cons_append, List.nil_append,
      Turing.SubsequentialTransducer.run, t3step, if_true]
    rw [r3_q4, r3_q5_end _ _ (encode_rest_shape rest)]
    simp [ForestPersuasion.Symmetric.encodeNat]

end ForestPersuasion.VALAux
end

section
open ForestPersuasion.Symmetric ForestPersuasion.Compact
open Lax109476.LinearProgram Lax109476.RationalCertificates Lax109476.RationalEncoding
open Lax109476.FarkasCertificate Lax109476.RecessionDirection

namespace ForestPersuasion.VALAux

/-! ## Enumerations -/

theorem nodup_flatMap_proj {α β : Type} (l : List α) (f : α → List β) (π : β → α)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) (hπ : ∀ a ∈ l, ∀ x ∈ f a, π x = a) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hl
  intro a b ha hb hab
  rw [Function.onFun, List.disjoint_left]
  intro x hxa hxb
  exact hab ((hπ a ha x hxa).symm.trans (hπ b hb x hxb))

theorem stList_nodup (n : ℕ) : (stList n).Nodup := by
  unfold stList
  refine nodup_flatMap_proj _ _ Prod.fst (List.nodup_finRange _) (fun g _ => ?_) (by simp)
  exact (List.nodup_finRange _).map (fun a b h => by simpa using h)

theorem stList_mem {n : ℕ} (a : St n) : a ∈ stList n := by
  simp [stList]

theorem wList_nodup (n : ℕ) : (wList n).Nodup := by
  unfold wList
  refine nodup_flatMap_proj _ _ (fun w => w.1) (List.nodup_finRange _) (fun j _ => ?_)
    (by simp; aesop)
  refine nodup_flatMap_proj _ _ (fun w => w.2.1) (List.nodup_finRange _) (fun ξ _ => ?_)
    (by simp; aesop)
  refine nodup_flatMap_proj _ _ (fun w => w.2.2.1) (stList_nodup n) (fun a _ => ?_)
    (by simp)
  exact (List.nodup_finRange _).map (fun a b h => by simpa using h)

theorem yList_nodup (n : ℕ) : (yList n).Nodup := by
  unfold yList
  refine nodup_flatMap_proj _ _ (fun w => w.1) (List.nodup_finRange _) (fun j _ => ?_)
    (by simp; aesop)
  refine nodup_flatMap_proj _ _ (fun w => w.2.1) (List.nodup_finRange _) (fun ξ _ => ?_)
    (by simp; aesop)
  refine nodup_flatMap_proj _ _ (fun w => w.2.2.1) (stList_nodup n) (fun a _ => ?_)
    (by simp; aesop)
  refine nodup_flatMap_proj _ _ (fun w => w.2.2.2.1) (List.nodup_finRange _) (fun c _ => ?_)
    (by simp; aesop)
  exact (stList_nodup n).map (fun a b h => by simpa using h)

theorem varList_nodup (n : ℕ) : (varList n).Nodup := by
  unfold varList
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨List.nodup_singleton _, (wList_nodup n).map (fun a b h => by simpa using h), ?_⟩,
    (yList_nodup n).map (fun a b h => by simpa using h), ?_⟩
  · intro a ha b hb
    simp only [List.mem_singleton, List.mem_map] at ha hb
    obtain ⟨w, _, rfl⟩ := hb
    subst ha
    simp
  · intro a ha b hb
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha hb
    obtain ⟨y, _, rfl⟩ := hb
    rcases ha with rfl | ⟨w, _, rfl⟩ <;> simp

theorem varList_mem {n : ℕ} (v : Var n) : v ∈ varList n := by
  rcases v with u | w | y
  · simp [varList]
  · obtain ⟨j, ξ, a, c⟩ := w
    simp only [varList, List.mem_append, List.mem_map]
    left; right
    exact ⟨(j, ξ, a, c), by simp [wList, stList_mem], rfl⟩
  · obtain ⟨j, ξ, a, c, b⟩ := y
    simp only [varList, List.mem_append, List.mem_map]
    right
    exact ⟨(j, ξ, a, c, b), by simp [yList, stList_mem], rfl⟩

theorem yList_mem {n : ℕ} (y : YIdx n) : y ∈ yList n := by
  obtain ⟨j, ξ, a, c, b⟩ := y
  simp [yList, stList_mem]

theorem eqnList_mem {n : ℕ} (e : Eqn n) : e ∈ eqnList n := by
  cases e with
  | ovf j ξ a c b =>
    simp only [eqnList, List.mem_append, List.mem_map]
    left; left; left; left; right
    exact ⟨(j, ξ, a, c, b), yList_mem _, rfl⟩
  | _ => simp [eqnList, stList_mem]

theorem rowList_mem {n : ℕ} (s : Bool) (e : Eqn n) : (s, e) ∈ rowList n := by
  simp only [rowList, List.mem_flatMap]
  exact ⟨e, eqnList_mem e, by cases s <;> simp⟩

/-- Indexing of variables. -/
def varEquiv (n : ℕ) : Fin (varList n).length ≃ Var n :=
  List.Nodup.getEquivOfForallMemList (varList n) (varList_nodup n) varList_mem

theorem sum_varList {M : Type} [AddCommMonoid M] (n : ℕ) (f : Var n → M) :
    ∑ j : Fin (varList n).length, f ((varList n).get j) = ∑ v, f v :=
  Equiv.sum_comp (varEquiv n) f

/-! ## The rational program -/

/-- The inequality-form rational program encoded by `lpWord`. -/
def prog (R : RawInstance) : Program ℚ (rowList R.n).length (varList R.n).length where
  A i j := (entryZ R ((rowList R.n).get i) ((varList R.n).get j) : ℚ)
  b i := (rowRhsZ R ((rowList R.n).get i) : ℚ)
  c j := (objZ ((varList R.n).get j) : ℚ)

theorem encodeRational_int (z : ℤ) : encodeRational (z : ℚ) = encodeIntAsRat z := by
  simp only [encodeRational, encodeIntAsRat, Rat.num_intCast, Rat.den_intCast]
  by_cases h : z < 0 <;> simp [h]

theorem ofFn_get_map {α β : Type} (l : List α) (f : α → β) :
    List.ofFn (fun i : Fin l.length => f (l.get i)) = l.map f := by
  apply List.ext_getElem <;> simp

theorem fm_aux {α β γ : Type} (L : List α) (g : α → List β) (e : β → List γ) :
    (L.map g).flatten.flatMap e = L.flatMap (fun r => (g r).flatMap e) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_append, List.flatMap_cons, ih]

theorem fm_map {α β γ : Type} (L : List α) (g : α → β) (e : β → List γ) :
    (L.map g).flatMap e = L.flatMap (fun r => e (g r)) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.flatMap_cons, ih]

theorem lpWord_eq (R : RawInstance) : lpWord R = encodeProgram (prog R) := by
  simp only [encodeProgram, encodeVector, prog, lpWord]
  rw [ofFn_get_map (rowList R.n) (fun r => (rowRhsZ R r : ℚ)),
    ofFn_get_map (varList R.n) (fun v => (objZ v : ℚ))]
  have hA : (List.ofFn fun i : Fin (rowList R.n).length =>
      List.ofFn fun j : Fin (varList R.n).length =>
        (entryZ R ((rowList R.n).get i) ((varList R.n).get j) : ℚ)) =
      (rowList R.n).map (fun r => (varList R.n).map (fun v => (entryZ R r v : ℚ))) := by
    rw [← ofFn_get_map (rowList R.n)]
    congr 1
    funext i
    exact ofFn_get_map (varList R.n) (fun v => (entryZ R ((rowList R.n).get i) v : ℚ))
  rw [hA, fm_aux, fm_map, fm_map]
  simp only [fm_map, encodeRational_int]

/-! ## Real feasibility -/

/-- Real feasibility of a point of the rational program. -/
def PFR (R : RawInstance) (z : Fin (varList R.n).length → ℝ) : Prop :=
  (∀ j, 0 ≤ z j) ∧ ∀ i, ∑ j, ((prog R).A i j : ℝ) * z j ≤ ((prog R).b i : ℝ)

theorem rowval (R : RawInstance) (x : Var R.n → ℝ) (i : Fin (rowList R.n).length) :
    ∑ j, ((prog R).A i j : ℝ) * x ((varList R.n).get j) =
      if ((rowList R.n).get i).1 then ∑ v, (coefZ R ((rowList R.n).get i).2 v : ℝ) * x v
      else -∑ v, (coefZ R ((rowList R.n).get i).2 v : ℝ) * x v := by
  simp only [prog]
  rw [sum_varList R.n (fun v => ((entryZ R ((rowList R.n).get i) v : ℚ) : ℝ) * x v)]
  generalize (rowList R.n).get i = r
  obtain ⟨sg, e⟩ := r
  cases sg <;> simp [entryZ, Finset.sum_neg_distrib]

theorem rhsval (R : RawInstance) (i : Fin (rowList R.n).length) :
    ((prog R).b i : ℝ) =
      if ((rowList R.n).get i).1 then (rhsZ R ((rowList R.n).get i).2 : ℝ)
      else -(rhsZ R ((rowList R.n).get i).2 : ℝ) := by
  simp only [prog, rowRhsZ]
  split_ifs <;> simp

theorem pfr_of_feasible (R : RawInstance) (x : Var R.n → ℝ) (hx : Feasible R x) :
    PFR R (fun j => x ((varList R.n).get j)) := by
  refine ⟨fun j => hx.1 _, fun i => ?_⟩
  rw [rowval, rhsval]
  have := hx.2 ((rowList R.n).get i).2
  split_ifs
  · exact this.le
  · rw [this]

theorem feasible_of_pfr (R : RawInstance) (z : Fin (varList R.n).length → ℝ) (hz : PFR R z) :
    Feasible R (fun v => z ((varEquiv R.n).symm v)) := by
  have hzz : z = fun j => (fun v => z ((varEquiv R.n).symm v)) ((varList R.n).get j) := by
    funext j
    have : (varEquiv R.n).symm ((varList R.n).get j) = j := (varEquiv R.n).symm_apply_apply j
    simp only [this]
  refine ⟨fun v => hz.1 _, fun e => ?_⟩
  obtain ⟨i1, hi1⟩ := List.get_of_mem (rowList_mem true e)
  obtain ⟨i0, hi0⟩ := List.get_of_mem (rowList_mem false e)
  have h1 := hz.2 i1
  have h0 := hz.2 i0
  rw [hzz, rowval, rhsval, hi1] at h1
  rw [hzz, rowval, rhsval, hi0] at h0
  simp only [if_true] at h1
  simp only [Bool.false_eq_true, if_false, neg_le_neg_iff] at h0
  exact le_antisymm h1 h0

theorem objval (R : RawInstance) (x : Var R.n → ℝ) :
    ∑ j, ((prog R).c j : ℝ) * x ((varList R.n).get j) = x vVal := by
  simp only [prog]
  rw [sum_varList R.n (fun v => ((objZ v : ℚ) : ℝ) * x v), Fintype.sum_sum_type]
  simp [objZ]

/-! ## Certificates -/

/-- The value read off a certificate: the first rational coordinate after the tag. -/
def firstRat {m n : ℕ} : Certificate m n → ℚ
  | .optimal x _ => (List.ofFn x).headD 0
  | .infeasible y => (List.ofFn y).headD 0
  | .unbounded x _ => (List.ofFn x).headD 0

theorem varList_length_pos (n : ℕ) : 0 < (varList n).length := by
  simp [varList]

theorem rowList_length_pos (n : ℕ) : 0 < (rowList n).length :=
  List.length_pos_of_mem (rowList_mem true (Eqn.obj : Eqn n))

theorem varList_get_zero (n : ℕ) :
    (varList n).get ⟨0, varList_length_pos n⟩ = vVal := by
  simp [varList]

theorem varEquiv_symm_vVal (n : ℕ) : (varEquiv n).symm vVal = ⟨0, varList_length_pos n⟩ := by
  apply (varEquiv n).injective
  rw [Equiv.apply_symm_apply]
  exact (varList_get_zero n).symm

/-- Weak-duality / certificate core: a valid certificate for the program of a feasible bounded
instance is optimal, and its first coordinate is the maximum of the real objective. -/
theorem cert_greatest (R : RawInstance) (cert : Certificate (rowList R.n).length (varList R.n).length)
    (hvalid : IsValidCertificate (prog R) cert)
    (hfeas : ∃ x, Feasible R x) (hbdd : ∃ C : ℝ, ∀ x, Feasible R x → x vVal ≤ C) :
    IsGreatest {v : ℝ | ∃ x, Feasible R x ∧ x vVal = v} (firstRat cert : ℝ) := by
  -- double-sum exchange used repeatedly
  have hswap : ∀ (y : Fin (rowList R.n).length → ℝ) (z : Fin (varList R.n).length → ℝ),
      ∑ i, y i * ∑ j, ((prog R).A i j : ℝ) * z j =
        ∑ j, z j * ∑ i, ((prog R).A i j : ℝ) * y i := by
    intro y z
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _; ring
  obtain ⟨x0, hx0⟩ := hfeas
  obtain ⟨C, hC⟩ := hbdd
  cases cert with
  | infeasible y =>
    exfalso
    obtain ⟨hy0, hcol, hneg⟩ := hvalid
    have hp := pfr_of_feasible R x0 hx0
    set z := fun j => x0 ((varList R.n).get j)
    have h1 : 0 ≤ ∑ i, (y i : ℝ) * ∑ j, ((prog R).A i j : ℝ) * z j := by
      rw [hswap]
      apply Finset.sum_nonneg; intro j _
      apply mul_nonneg (hp.1 j)
      have := hcol j
      simp only [columnValue] at this
      have : (0 : ℝ) ≤ ((∑ i, (prog R).A i j * y i : ℚ) : ℝ) := by exact_mod_cast this
      simpa using this
    have h2 : ∑ i, (y i : ℝ) * ∑ j, ((prog R).A i j : ℝ) * z j ≤ ∑ i, (y i : ℝ) * ((prog R).b i : ℝ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp.2 i) (by exact_mod_cast hy0 i)
    have h3 : ∑ i, (y i : ℝ) * ((prog R).b i : ℝ) < 0 := by
      simp only [dualValue] at hneg
      have : ((∑ i, (prog R).b i * y i : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
      simpa [mul_comm] using this
    linarith
  | unbounded x d =>
    exfalso
    obtain ⟨⟨hx0', hxrow⟩, hd0, hdrow, hdpos⟩ := hvalid
    -- the ray x + t d stays feasible
    have hray : ∀ t : ℝ, 0 ≤ t → PFR R (fun j => (x j : ℝ) + t * (d j : ℝ)) := by
      intro t ht
      refine ⟨fun j => add_nonneg (by exact_mod_cast hx0' j)
        (mul_nonneg ht (by exact_mod_cast hd0 j)), fun i => ?_⟩
      have hxr : ∑ j, ((prog R).A i j : ℝ) * (x j : ℝ) ≤ ((prog R).b i : ℝ) := by
        have := hxrow i; simp only [rowValue] at this
        have : ((∑ j, (prog R).A i j * x j : ℚ) : ℝ) ≤ ((prog R).b i : ℝ) := by exact_mod_cast this
        simpa using this
      have hdr : ∑ j, ((prog R).A i j : ℝ) * (d j : ℝ) ≤ 0 := by
        have := hdrow i; simp only [rowValue] at this
        have : ((∑ j, (prog R).A i j * d j : ℚ) : ℝ) ≤ 0 := by exact_mod_cast this
        simpa using this
      have : ∑ j, ((prog R).A i j : ℝ) * ((x j : ℝ) + t * (d j : ℝ)) =
          ∑ j, ((prog R).A i j : ℝ) * (x j : ℝ) + t * ∑ j, ((prog R).A i j : ℝ) * (d j : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [this]
      nlinarith
    have hobj : ∀ z : Fin (varList R.n).length → ℝ, PFR R z →
        ∑ j, ((prog R).c j : ℝ) * z j ≤ C := by
      intro z hz
      have hf := feasible_of_pfr R z hz
      have := hC _ hf
      rw [← objval R (fun v => z ((varEquiv R.n).symm v))] at this
      have e : ∀ j, (varEquiv R.n).symm ((varList R.n).get j) = j :=
        fun j => (varEquiv R.n).symm_apply_apply j
      simp only [e] at this
      exact this
    set cx := ∑ j, ((prog R).c j : ℝ) * (x j : ℝ)
    set cd := ∑ j, ((prog R).c j : ℝ) * (d j : ℝ)
    have hcd : 0 < cd := by
      simp only [primalValue] at hdpos
      have : (0 : ℝ) < ((∑ j, (prog R).c j * d j : ℚ) : ℝ) := by exact_mod_cast hdpos
      simpa using this
    have key : ∀ t : ℝ, 0 ≤ t → cx + t * cd ≤ C := by
      intro t ht
      have := hobj _ (hray t ht)
      have e : ∑ j, ((prog R).c j : ℝ) * ((x j : ℝ) + t * (d j : ℝ)) = cx + t * cd := by
        simp only [cx, cd, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      linarith
    have := key ((|C - cx| + 1) / cd) (by positivity)
    rw [div_mul_cancel₀ _ hcd.ne'] at this
    have := le_abs_self (C - cx)
    linarith
  | optimal x y =>
    obtain ⟨⟨hx0', hxrow⟩, ⟨hy0, hycol⟩, heq⟩ := hvalid
    have hpx : PFR R (fun j => (x j : ℝ)) := by
      refine ⟨fun j => Rat.cast_nonneg.mpr (hx0' j), fun i => ?_⟩
      have := hxrow i; simp only [rowValue] at this
      have : ((∑ j, (prog R).A i j * x j : ℚ) : ℝ) ≤ ((prog R).b i : ℝ) := by exact_mod_cast this
      simpa using this
    have hfirst : (firstRat (Certificate.optimal x y : Certificate _ _) : ℝ) =
        (x ⟨0, varList_length_pos R.n⟩ : ℝ) := by
      simp only [firstRat]
      obtain ⟨k, hk⟩ : ∃ k, (varList R.n).length = k + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (varList_length_pos R.n)).symm⟩
      have : ∀ (L : ℕ) (hL : L = k + 1) (x : Fin L → ℚ),
          (List.ofFn x).headD 0 = x ⟨0, by omega⟩ := by
        intro L hL x; subst hL; simp [List.ofFn_succ]
      rw [this _ hk x]
    have hval : ∑ j, ((prog R).c j : ℝ) * (x j : ℝ) = (x ⟨0, varList_length_pos R.n⟩ : ℝ) := by
      have := objval R (fun v => (x ((varEquiv R.n).symm v) : ℝ))
      have e : ∀ j, (varEquiv R.n).symm ((varList R.n).get j) = j :=
        fun j => (varEquiv R.n).symm_apply_apply j
      simp only [e] at this
      rw [this, varEquiv_symm_vVal]
    -- weak duality bound for every real feasible point
    have hdual : ∀ z : Fin (varList R.n).length → ℝ, PFR R z →
        ∑ j, ((prog R).c j : ℝ) * z j ≤ ∑ i, ((prog R).b i : ℝ) * (y i : ℝ) := by
      intro z hz
      calc ∑ j, ((prog R).c j : ℝ) * z j
          ≤ ∑ j, z j * ∑ i, ((prog R).A i j : ℝ) * (y i : ℝ) := by
            apply Finset.sum_le_sum; intro j _
            rw [mul_comm]
            apply mul_le_mul_of_nonneg_left _ (hz.1 j)
            have := hycol j; simp only [columnValue] at this
            have : ((prog R).c j : ℝ) ≤ ((∑ i, (prog R).A i j * y i : ℚ) : ℝ) := by
              exact_mod_cast this
            simpa using this
        _ = ∑ i, (y i : ℝ) * ∑ j, ((prog R).A i j : ℝ) * z j := (hswap _ _).symm
        _ ≤ ∑ i, (y i : ℝ) * ((prog R).b i : ℝ) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz.2 i) (by exact_mod_cast hy0 i)
        _ = ∑ i, ((prog R).b i : ℝ) * (y i : ℝ) := by
            apply Finset.sum_congr rfl; intro i _; ring
    have hdualeq : ∑ i, ((prog R).b i : ℝ) * (y i : ℝ) = ∑ j, ((prog R).c j : ℝ) * (x j : ℝ) := by
      simp only [primalValue, dualValue] at heq
      have : ((∑ j, (prog R).c j * x j : ℚ) : ℝ) = ((∑ i, (prog R).b i * y i : ℚ) : ℝ) := by
        exact_mod_cast heq
      simpa using this.symm
    rw [hfirst]
    constructor
    · refine ⟨_, feasible_of_pfr R _ hpx, ?_⟩
      show (x ((varEquiv R.n).symm vVal) : ℝ) = _
      rw [varEquiv_symm_vVal]
    · rintro v ⟨x', hx', rfl⟩
      have h := hdual _ (pfr_of_feasible R x' hx')
      rw [objval, hdualeq, hval] at h
      exact h

end ForestPersuasion.VALAux
end

open Turing Turing.MultiTapeTM ForestPersuasion.Symmetric ForestPersuasion.Compact
open Lax109476.LinearProgram Lax109476.RationalCertificates Lax109476.RationalEncoding

namespace ForestPersuasion.VALAux

def reindex {α α' β : Type} {αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (ea' : α' → List αΓ) (g : α' → α)
    (hg : ∀ a, ea (g a) = ea' a) : TM2ComputableInPolyTime ea' eb (f ∘ g) where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun a := by have := h.outputsFun (g a); rw [hg a] at this; exact this

def recast {α β β' : Type} {αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (eb' : β' → List βΓ) (f' : α → β')
    (hf : ∀ a, eb (f a) = eb' (f' a)) : TM2ComputableInPolyTime ea eb' f' where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun a := by have := h.outputsFun a; rw [hf a] at this; exact this

theorem headD_flat {L : ℕ} (hL : 0 < L) (x : Fin L → ℚ) :
    ∃ rest, encodeVector x = encodeRational ((List.ofFn x).headD 0) ++ rest := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  exact ⟨(List.ofFn (fun i : Fin k => x i.succ)).flatMap encodeRational,
    by simp [encodeVector, List.ofFn_succ]⟩

theorem cert_shape {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c : Certificate m n) :
    ∃ t rest, encodeCertificate c = t :: (encodeRational (firstRat c) ++ rest) := by
  cases c with
  | optimal x y =>
    obtain ⟨r, hr⟩ := headD_flat hn x
    exact ⟨0, r ++ encodeVector y, by simp [encodeCertificate, firstRat, hr]⟩
  | infeasible y =>
    obtain ⟨r, hr⟩ := headD_flat hm y
    exact ⟨1, r, by simp [encodeCertificate, firstRat, hr]⟩
  | unbounded x d =>
    obtain ⟨r, hr⟩ := headD_flat hn x
    exact ⟨2, r ++ encodeVector d, by simp [encodeCertificate, firstRat, hr]⟩

theorem t3_cert {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c : Certificate m n) :
    t3run (Lax759944.BinaryWordEncoding.encode (encodeCertificate c)) = encodeRat (firstRat c) := by
  obtain ⟨t, rest, h⟩ := cert_shape hm hn c
  rw [h]
  have e : encodeRational (firstRat c) ++ rest =
      (if (firstRat c).num < 0 then 1 else 0) :: (firstRat c).num.natAbs :: (firstRat c).den :: rest := by
    simp [encodeRational]
  rw [e, t3run_spec _ _ _ _ (by split_ifs <;> simp)]
  have hd : decide ((if (firstRat c).num < 0 then 1 else 0) = 1) = decide ((firstRat c).num < 0) := by
    by_cases hq : (firstRat c).num < 0 <;> simp [hq]
  rw [hd]
  rfl

end ForestPersuasion.VALAux

open ForestPersuasion.VALAux in
theorem solution :
    ∃ g : Instance → ℚ, Nonempty (Turing.TM2ComputableInPolyTime encodeInstance encodeRat g) ∧
      ∀ I : Instance, (∃ x, Feasible I.val x) →
        (∃ C : ℝ, ∀ x, Feasible I.val x → x vVal ≤ C) →
        IsGreatest {v : ℝ | ∃ x, Feasible I.val x ∧ x vVal = v} (g I : ℝ) := by
  obtain ⟨F, hF, hFeq⟩ := lp_generator
  obtain ⟨solve, hsolve, hcert⟩ :=
    Lax109476Proofs.RamUniformSolver.exists_exact_polynomial_time_solver
  let cert : (I : Instance) → Certificate (rowList I.val.n).length (varList I.val.n).length :=
    fun I => Classical.choose (hcert _ _ (prog I.val))
  have hcs : ∀ I, solve (encodeProgram (prog I.val)) = encodeCertificate (cert I) ∧
      IsValidCertificate (prog I.val) (cert I) :=
    fun I => Classical.choose_spec (hcert _ _ (prog I.val))
  refine ⟨fun I => firstRat (cert I), ?_,
    fun I hf hb => cert_greatest I.val (cert I) (hcs I).2 hf hb⟩
  obtain ⟨h1⟩ := Turing.MultiTapeTM.computableInPolyTime_to_tm2 hF
  obtain ⟨h2⟩ := Turing.SubsequentialTransducer.tm2_polytime t2step
    (fun _ => ([] : List Lax759944.BinaryWordEncoding.Symbol)) T2S.start
  obtain ⟨h3⟩ := ram_to_tm2 hsolve
  obtain ⟨h4⟩ := Turing.SubsequentialTransducer.tm2_polytime t3step t3fin T3S.q0
  have a1 := recast (reindex h1 encodeInstance encodeInstance (fun _ => rfl))
    (id : List Bool → List Bool) (fun I => encList encNat (F (encodeInstance I))) (fun _ => rfl)
  obtain ⟨a2⟩ := a1.comp_of_polytime h2
  have a3 := recast a2 Lax759944.BinaryWordEncoding.encode (fun I => F (encodeInstance I))
    (fun I => t2run_encList _)
  obtain ⟨a4⟩ := a3.comp_of_polytime h3
  have a5 := recast a4 (id : List Lax759944.BinaryWordEncoding.Symbol → _)
    (fun I => Lax759944.BinaryWordEncoding.encode (solve (F (encodeInstance I)))) (fun _ => rfl)
  obtain ⟨a6⟩ := a5.comp_of_polytime h4
  refine ⟨recast a6 encodeRat (fun I => firstRat (cert I)) (fun I => ?_)⟩
  show t3run (Lax759944.BinaryWordEncoding.encode (solve (F (encodeInstance I)))) =
    encodeRat (firstRat (cert I))
  rw [hFeq I, lpWord_eq, (hcs I).1]
  exact t3_cert (rowList_length_pos _) (varList_length_pos _) _
