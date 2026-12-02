-- Prove2me | solution 1 for OracleSNARG.PublicLB.equation_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:55:12.711154+00:00
-- url     : https://prove2.me/submissions/8369b9b1-4c31-4ac3-b73b-500c10117ff4

import Mathlib
import Definitions.hex_11.hex_8b.Def_OWFLocalDesc_Negligible
import Definitions.hex_47.hex_c2.Def_OracleSNARG_PublicLB_Majority
import Definitions.hex_fa.hex_ba.Def_OracleSNARG_PublicLB_Algorithms
import Definitions.hex_23.hex_80.Def_OracleSNARG_PublicLB_Scheme
import Definitions.hex_05.hex_39.Def_OracleSNARG_PublicLB_ProofObjects

section
set_option autoImplicit false

namespace OracleSNARG.Dev.Core
open OracleSNARG.PublicLB

theorem xcrs_length (n : ℕ) {c : List Bool} (h : c.length < n) : (xcrs n c).length = n := by
  simp [xcrs]; omega

end OracleSNARG.Dev.Core
end

section
set_option autoImplicit false
open Classical

namespace OracleSNARG.Dev.Fd
open OracleSNARG.PublicLB

theorem eq4_apply (S : Scheme) (n : ℕ → ℕ) (lam : ℕ) :
    eq4Exp S n lam true = ∑' crs, (S.gen lam) crs * ∑' r, (PMF.uniformOfFintype (Fin (S.prover lam).coins → Bool)) r *
      (if (verifierRun S n lam crs r).eval O1 = true then 1 else 0) := by
  have : eq4Exp S n lam = PMF.bind (S.gen lam) (fun crs => PMF.bind (PMF.uniformOfFintype (Fin (S.prover lam).coins → Bool)) (fun r => PMF.pure ((verifierRun S n lam crs r).eval O1))) := rfl
  rw [this]
  simp only [PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr (fun crs => ?_); congr 1
  refine tsum_congr (fun r => ?_); congr 1
  by_cases hb : (verifierRun S n lam crs r).eval O1 = true <;> simp [hb]

end OracleSNARG.Dev.Fd
end

section
set_option autoImplicit false

namespace OracleSNARG.Dev.Circ
open OracleSNARG.PublicLB OracleSNARG.Dev.Core

def prevW (j : ℕ) : ℕ := if j = 0 then 0 else 2 + 6 * (j - 1)

def blk (j : ℕ) : List Gate :=
  [.inputLen 0 j, .input 0 j, .and (2 + 6 * j) (3 + 6 * j), .not (2 + 6 * j),
    .and (5 + 6 * j) (prevW j), .or (4 + 6 * j) (6 + 6 * j)]

def gatesOf (m : ℕ) : List Gate := [.const true, .const false] ++ (List.range m).flatMap blk

def chooser (m : ℕ) : RCircuit where
  coins := 0
  gates := gatesOf m
  outputs := [(List.range m).map fun j => (0, 7 + 6 * j)]

theorem evalGates_append (O : Oracle) (inp : List (List Bool)) (r : ℕ → Bool)
    (a b : List Gate) (vals : List Bool) :
    evalGates O inp r (a ++ b) vals = evalGates O inp r b (evalGates O inp r a vals) := by
  induction a generalizing vals with
  | nil => rfl
  | cons g a ih => simp only [List.cons_append, evalGates]; exact ih _

/-- bit `j` of `x_crs`. -/
def bitf (crs : List Bool) (j : ℕ) : Bool :=
  (decide (j < crs.length) && crs.getD j false) || (!decide (j < crs.length) && decide (j ≤ crs.length))

theorem xcrs_getD (m : ℕ) (crs : List Bool) (j : ℕ) :
    (xcrs m crs).getD j false = bitf crs j := by
  unfold xcrs bitf
  rcases lt_trichotomy j crs.length with h | h | h
  · simp [h, List.getElem?_append_left h]
  · subst h
    simp [List.getD_append_right]
  · have h1 : ¬ j < crs.length := by omega
    have h2 : ¬ j ≤ crs.length := by omega
    simp only [h1, h2, decide_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.or_false]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    obtain ⟨t, ht⟩ : ∃ t, j - crs.length = t + 1 := ⟨j - crs.length - 1, by omega⟩
    rw [ht]
    simp [List.getD_cons_succ, List.getD_replicate]

theorem block_eval (O : Oracle) (crs : List Bool) (r : ℕ → Bool) (J : ℕ) (vals : List Bool)
    (hs : vals.length = 2 + 6 * J) (hprev : vals.getD (prevW J) false = decide (J ≤ crs.length)) :
    evalGates O [crs] r (blk J) vals =
      vals ++ [decide (J < crs.length), crs.getD J false,
        decide (J < crs.length) && crs.getD J false, !decide (J < crs.length),
        !decide (J < crs.length) && decide (J ≤ crs.length), bitf crs J] := by
  have hp : prevW J < vals.length := by
    unfold prevW; split_ifs <;> omega
  simp only [blk, evalGates, Gate.eval, List.append_assoc, List.cons_append, List.nil_append]
  simp (disch := omega) only [List.getD_append, List.getD_append_right]
  rw [hs]
  have hprev' : vals[prevW J]?.getD false = decide (J ≤ crs.length) := by
    simpa [List.getD_eq_getElem?_getD] using hprev
  simp [hprev', Nat.add_sub_add_right, bitf, List.getD_eq_getElem?_getD]

theorem gatesOf_succ (J : ℕ) : gatesOf (J + 1) = gatesOf J ++ blk J := by
  simp [gatesOf, List.range_succ, List.flatMap_append]

theorem inv_eval (O : Oracle) (crs : List Bool) (r : ℕ → Bool) (J : ℕ) :
    (evalGates O [crs] r (gatesOf J) []).length = 2 + 6 * J ∧
    (evalGates O [crs] r (gatesOf J) []).getD 0 false = true ∧
    ∀ j < J, (evalGates O [crs] r (gatesOf J) []).getD (2 + 6 * j) false = decide (j < crs.length) ∧
      (evalGates O [crs] r (gatesOf J) []).getD (7 + 6 * j) false = bitf crs j := by
  induction J with
  | zero => simp [gatesOf, evalGates, Gate.eval]
  | succ J ih =>
    obtain ⟨hl, h0, hj⟩ := ih
    set V := evalGates O [crs] r (gatesOf J) [] with hV
    have hprev : V.getD (prevW J) false = decide (J ≤ crs.length) := by
      unfold prevW
      split_ifs with h
      · subst h; simpa using h0
      · have := (hj (J - 1) (by omega)).1
        rw [this]; congr 1; apply propext; omega
    have hb := block_eval O crs r J V hl hprev
    rw [gatesOf_succ, evalGates_append]
    rw [← hV, hb]
    refine ⟨by simp [hl]; ring, ?_, ?_⟩
    · rw [List.getD_append _ _ _ _ (by omega)]; exact h0
    · intro j hjJ
      by_cases hjj : j < J
      · have := hj j hjj
        constructor
        · rw [List.getD_append _ _ _ _ (by omega)]; exact this.1
        · rw [List.getD_append _ _ _ _ (by omega)]; exact this.2
      · have : j = J := by omega
        subst this
        constructor
        · rw [List.getD_append_right _ _ _ _ (by omega), hl]; simp
        · rw [List.getD_append_right _ _ _ _ (by omega), hl]
          have : 7 + 6 * j - (2 + 6 * j) = 5 := by omega
          rw [this]; simp

theorem chooser_aux (m : ℕ) (crs : List Bool) (hc : crs.length < m) (O : Oracle) (c : ℕ → Bool) :
    (List.range m).filterMap (fun x =>
      if (evalGates O [crs] c (gatesOf m) []).getD 0 false = true then
        some ((evalGates O [crs] c (gatesOf m) []).getD (7 + 6 * x) false) else none) = xcrs m crs := by
  obtain ⟨hl, h0, hj⟩ := inv_eval O crs c m
  set V := evalGates O [crs] c (gatesOf m) [] with hV
  have : (List.range m).filterMap (fun x =>
      if V.getD 0 false = true then some (V.getD (7 + 6 * x) false) else none) =
      (List.range m).map (fun x => V.getD (7 + 6 * x) false) := by
    have hf : (fun x => if V.getD 0 false = true then some (V.getD (7 + 6 * x) false) else none) =
        fun x => some (V.getD (7 + 6 * x) false) := by
      funext x; rw [if_pos h0]
    rw [hf, List.filterMap_eq_map']
  rw [this]
  apply List.ext_getElem
  · simp [xcrs_length _ hc]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    have := (hj i h1).2
    rw [this]
    have h3 := xcrs_getD m crs i
    rw [List.getD_eq_getElem _ _ h2] at h3
    exact h3.symm

theorem chooser_eval (m : ℕ) (crs : List Bool) (hc : crs.length < m) (O : Oracle)
    (r : Fin (chooser m).coins → Bool) :
    (chooser m).eval O [crs] r = [xcrs m crs] := by
  unfold RCircuit.eval chooser
  simp only [List.map_cons, List.map_nil, Function.comp, List.filterMap_map]
  rw [chooser_aux m crs hc O _]

theorem weight_sum_eq (gs : List Gate) (h : ∀ g ∈ gs, g.weight = 1) :
    (gs.map Gate.weight).sum = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h g (by simp), ih (fun g' hg' => h g' (by simp [hg']))]
    omega

theorem chooser_size (m : ℕ) : (chooser m).size = 2 + 7 * m := by
  have hw : ∀ g ∈ gatesOf m, g.weight = 1 := by
    intro g hg
    simp only [gatesOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      blk] at hg
    rcases hg with (rfl | rfl) | ⟨j, _, hg⟩
    · rfl
    · rfl
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hlen : (gatesOf m).length = 2 + 6 * m := by
    simp [gatesOf, blk, List.length_flatMap, List.sum_const_nat]
    ring
  unfold RCircuit.size chooser
  simp only [weight_sum_eq _ hw, hlen]
  simp
  ring

end OracleSNARG.Dev.Circ
end

section
set_option autoImplicit false
open Classical

namespace OracleSNARG.Dev.Eq4
open OracleSNARG.PublicLB OracleSNARG.Dev.Core OracleSNARG.Dev.Circ

theorem C_O1 (N : ℕ) (x : List Bool) (hN : 0 < N) : C O1 N x = true := by
  unfold C maj ones row O1
  simp [Finset.filter_true_of_mem]
  omega

theorem chooser_run (m : ℕ) (crs : List Bool) (hc : crs.length < m) (O : Oracle) :
    (chooser m).run O [crs] = PMF.pure [xcrs m crs] := by
  unfold RCircuit.run
  have : ∀ r, (chooser m).eval O [crs] r = [xcrs m crs] := fun r => chooser_eval m crs hc O r
  simp only [this]
  have h2 : (PMF.uniformOfFintype (Fin (chooser m).coins → Bool)).map (fun _ => [xcrs m crs]) =
      (PMF.uniformOfFintype (Fin (chooser m).coins → Bool)).bind (fun _ => PMF.pure [xcrs m crs]) := rfl
  rw [h2, PMF.bind_const]

theorem fail_apply (S : Scheme) (n N : ℕ → ℕ) (lam : ℕ) (hN : 0 < N lam)
    (hc : ∀ crs ∈ (S.gen lam).support, crs.length < n lam) :
    completenessFail n N S O1 (fun lam => chooser (n lam)) lam true =
      ∑' crs, (S.gen lam) crs * ∑' r, (PMF.uniformOfFintype (Fin (S.prover lam).coins → Bool)) r *
        (if (verifierRun S n lam crs r).eval O1 = false then 1 else 0) := by
  show (PMF.bind (S.gen lam) fun crs => PMF.bind ((chooser (n lam)).run O1 [crs]) fun xs =>
    PMF.bind ((S.prover lam).run O1 [crs, xs.getD 0 []]) fun ps =>
      PMF.pure (decide ((xs.getD 0 []).length = n lam ∧ C O1 (N lam) (xs.getD 0 []) = true ∧
        (S.verifier lam crs (xs.getD 0 []) (ps.getD 0 [])).eval O1 = false))) true = _
  rw [PMF.bind_apply]
  refine tsum_congr (fun crs => ?_)
  by_cases hg : (S.gen lam) crs = 0
  · simp [hg]
  congr 1
  have hc' := hc crs ((PMF.mem_support_iff _ _).2 hg)
  rw [chooser_run _ _ hc', PMF.pure_bind]
  unfold RCircuit.run
  rw [PMF.bind_map]
  simp only [Function.comp, PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr (fun r => ?_)
  congr 1
  have h1 : ([xcrs (n lam) crs].getD 0 []).length = n lam := by
    simpa using xcrs_length _ hc'
  have h2 := C_O1 (N lam) ([xcrs (n lam) crs].getD 0 []) hN
  have e : (decide (([xcrs (n lam) crs].getD 0 []).length = n lam ∧
              C O1 (N lam) ([xcrs (n lam) crs].getD 0 []) = true ∧
                (S.verifier lam crs ([xcrs (n lam) crs].getD 0 [])
                        (((S.prover lam).eval O1 [crs, [xcrs (n lam) crs].getD 0 []] r).getD 0 [])).eval
                    O1 = false)) = decide ((verifierRun S n lam crs r).eval O1 = false) := by
    simp only [h1, h2, true_and, and_true]
    rfl
  rw [e]
  by_cases hv : (verifierRun S n lam crs r).eval O1 = false <;> simp [hv]

end OracleSNARG.Dev.Eq4

namespace OracleSNARG.PublicLB
open OracleSNARG.PublicLB OracleSNARG.Dev.Core OracleSNARG.Dev.Circ OracleSNARG.Dev.Eq4 OracleSNARG.Dev.Fd

theorem chk_equation_4 (n N : ℕ → ℕ) (S : Scheme) (hn : PolyBounded n)
    (hodd : ∀ lam, Odd (N lam))
    (hcrs : ∀ᶠ lam in Filter.atTop, ∀ crs ∈ (S.gen lam).support, crs.length < n lam)
    (hcompl : AdaptiveComplete n N S) :
    ∃ ν : ℕ → ℝ, OWFLocalDesc.Negligible ν ∧
      ∀ lam : ℕ, 1 - ν lam ≤ (eq4Exp S n lam true).toReal := by
  classical
  have hA : IsPolySize (fun lam => chooser (n lam)) := by
    obtain ⟨p, hp⟩ := hn
    refine ⟨Polynomial.C 7 * p + Polynomial.C 2, fun lam => ?_⟩
    rw [chooser_size]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have := hp lam
    omega
  obtain ⟨ν, hν, hf⟩ := hcompl O1 _ hA
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.1 hcrs
  refine ⟨fun lam => if L0 ≤ lam then ν lam else 1, ?_, ?_⟩
  · intro p hp
    obtain ⟨n0, hn0⟩ := hν p hp
    refine ⟨max n0 L0, fun m hm => ?_⟩
    show (if L0 ≤ m then ν m else 1) ≤ _
    rw [if_pos (le_trans (le_max_right _ _) hm)]
    exact hn0 m (le_trans (le_max_left _ _) hm)
  · intro lam
    by_cases hl : L0 ≤ lam
    swap
    · simp only [if_neg hl, sub_self]
      exact ENNReal.toReal_nonneg
    simp only [if_pos hl]
    have hN : 0 < N lam := (hodd lam).pos
    have hF := fail_apply S n N lam hN (hL0 lam hl)
    set U := PMF.uniformOfFintype (Fin (S.prover lam).coins → Bool) with hU
    set G := S.gen lam with hG
    have hi : ∀ crs r, (if (verifierRun S n lam crs r).eval O1 = true then (1 : ENNReal) else 0) +
        (if (verifierRun S n lam crs r).eval O1 = false then 1 else 0) = 1 := by
      intro crs r
      cases h : (verifierRun S n lam crs r).eval O1 <;> simp
    have hsum : eq4Exp S n lam true + completenessFail n N S O1 (fun lam => chooser (n lam)) lam true = 1 := by
      rw [eq4_apply, hF, ← ENNReal.tsum_add]
      have : ∀ crs, G crs * (∑' r, U r * (if (verifierRun S n lam crs r).eval O1 = true then (1 : ENNReal) else 0)) +
          G crs * (∑' r, U r * (if (verifierRun S n lam crs r).eval O1 = false then (1 : ENNReal) else 0)) = G crs := by
        intro crs
        rw [← mul_add, ← ENNReal.tsum_add]
        simp_rw [← mul_add, hi, mul_one]
        rw [PMF.tsum_coe, mul_one]
      exact (tsum_congr this).trans (PMF.tsum_coe _)
    have h4ne : eq4Exp S n lam true ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have hFne : completenessFail n N S O1 (fun lam => chooser (n lam)) lam true ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have h1 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h4ne hFne] at h1
    have h2 := hf lam
    simp only [ENNReal.toReal_one] at h1
    linarith

end OracleSNARG.PublicLB
end

theorem solution : type_of% @OracleSNARG.PublicLB.chk_equation_4 := @OracleSNARG.PublicLB.chk_equation_4
