-- Prove2me | Definitions.hex_03.hex_74.Def_CB_38
-- name    : CB_38
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:37:35.856997+00:00
-- url     : https://prove2.me/theorems/03741ed3-f30b-5242-b75b-a6ceefe7b429
-- title:
--   Coordinating Boundaries library, part 38
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.LM3.Poly3`, `Solutions.LM3.Corr3` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_23`, `Definitions.Def_CB_33`, `Definitions.Def_CB_37`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_01.hex_3d.Def_CB_23
import Definitions.hex_72.hex_4b.Def_CB_33
import Definitions.hex_94.hex_a9.Def_CB_37

section
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace CoordBoundaries.Throughput.LM3
open Alg Smp LM LPS
theorem wtL_length (π : List (ℕ × ℕ) × List ℕ × ℕ) (hist : List ℕ) : (wtL π hist).length ≤ π.1.length + 1 := by
  rw [wtL_eq']
  simp only [List.length_append, List.length_map, List.length_singleton, selL]
  have h1 := List.length_filter_le (fun p : (ℕ × ℕ) × ℕ => decide (p.1.1 = hist.length)) (List.zip π.1 π.2.1)
  have h2 : (List.zip π.1 π.2.1).length ≤ π.1.length := by simp
  omega
theorem runSeqW_pt : ComputableTidilyInPolyTime
    (fun x : (List (ℕ × ℕ) × List ℕ × ℕ) × (ℕ × ℕ) × List Bool => runSeq (wtL x.1) x.2.1.1 x.2.1.2 [] x.2.2)
    (encPair encPi (encPair (encPair encUnary encUnary) encBits)) (encList encNat) := by
  have hLb : PolyBounded (fun p : List (ℕ × ℕ) × List ℕ × ℕ => (encPi p).length) (fun p => p.1.length + 1) :=
    (show ComputableTidilyInPolyTime (fun p : List (ℕ × ℕ) × List ℕ × ℕ => p.1.length + 1) encPi encUnary by fun_prop).polyBounded
  exact (runSeq_polytime encPi wtL wtL_pt.computableInPolyTime (fun p => p.1.length + 1) hLb wtL_length).tidy
abbrev encX : ℕ × LInst × List Bool ↪ List Bool := encPair encUnary (encPair encL encBits)
abbrev encLP := encPair (encList (encList encIntBin)) (encPair (encList encIntBin) (encList encIntBin))
theorem lmOf_pt (cand : ℕ × LInst → List (ℕ × ℕ)) (hc : ComputableTidilyInPolyTime cand (encPair encUnary encL) encE)
    (f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ)))
    (hf : ComputableTidilyInPolyTime f encLP (encOption encE)) :
    ComputableTidilyInPolyTime (lmOf cand f) encX encS := by
  unfold lmOf
  have hE : ComputableTidilyInPolyTime (fun x : ℕ × LInst × List Bool => cand (x.1, x.2.1)) encX encE :=
    hc.comp (by fun_prop)
  have hL : ComputableTidilyInPolyTime (fun x : ℕ × LInst × List Bool => x.2.1) encX encL := by fun_prop
  have hv := hf.comp (lpData_pt.comp (hL.prod hE))
  apply optionElimWithInput hv (const [])
  unfold post
  have hE' : ComputableTidilyInPolyTime (fun p : (ℕ × LInst × List Bool) × List (ℕ × ℕ) => cand (p.1.1, p.1.2.1))
      (encPair encX encE) encE := hE.comp (fst _ _)
  have hL' : ComputableTidilyInPolyTime (fun p : (ℕ × LInst × List Bool) × List (ℕ × ℕ) => p.1.2.1)
      (encPair encX encE) encL := hL.comp (fst _ _)
  have hs : ComputableTidilyInPolyTime (fun p : (ℕ × LInst × List Bool) × List (ℕ × ℕ) => p.2)
      (encPair encX encE) encE := snd _ _
  have hpi : ComputableTidilyInPolyTime
      (fun p : (ℕ × LInst × List Bool) × List (ℕ × ℕ) => (cand (p.1.1, p.1.2.1), aLof p.2, Qof p.2))
      (encPair encX encE) encPi :=
    hE'.prod ((aLof_pt.comp hs).prod (Qof_pt' hs))
  have hb : ComputableTidilyInPolyTime (fun p : (ℕ × LInst × List Bool) × List (ℕ × ℕ) => Nat.log 2 p.1.1)
      (encPair encX encE) encUnary :=
    unary_log_two.comp (show ComputableTidilyInPolyTime (fun p : (ℕ × LInst × List Bool) × List (ℕ × ℕ) => p.1.1) _ encUnary by fun_prop)
  have hn : ComputableTidilyInPolyTime (fun p : (ℕ × LInst × List Bool) × List (ℕ × ℕ) => p.1.2.1.2.length)
      (encPair encX encE) encUnary := by fun_prop
  have hcs : ComputableTidilyInPolyTime (fun p : (ℕ × LInst × List Bool) × List (ℕ × ℕ) => p.1.2.2)
      (encPair encX encE) encBits := by fun_prop
  have hr := runSeqW_pt.comp (hpi.prod ((hb.prod hn).prod hcs))
  have hch := chosen_pt.comp (hL'.prod (hE'.prod hr))
  exact greedy_pt.comp (hL'.prod hch)
end CoordBoundaries.Throughput.LM3
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM3
open Alg Smp LM LPS
theorem sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith
theorem coins_le (n fuel : ℕ) (h1 : (n + 2) ^ 2 ≤ fuel) (h2 : 16 ≤ fuel) :
    n * Nat.log 2 fuel ≤ fuel := by
  set k := Nat.log 2 fuel
  have hk : 2 ^ k ≤ fuel := Nat.pow_log_le_self 2 (by omega)
  rcases le_or_gt n k with h | h
  · have : n * k ≤ k * k := Nat.mul_le_mul_right _ h
    rcases le_or_gt 4 k with h4 | h4
    · exact this.trans ((sq_le_two_pow k h4).trans hk)
    · have : k * k ≤ 9 := by interval_cases k <;> norm_num
      omega
  · have : n * k ≤ n * n := Nat.mul_le_mul_left _ h.le
    nlinarith
theorem err_nat (n N ec fuel : ℕ) (hN : N ≤ (n + 2) ^ ec) (hf : (n + 2) ^ (ec + 11) ≤ fuel) :
    100 * (n * (N + 1) * n) ≤ fuel := by
  have h1 : N + 1 ≤ 2 * (n + 2) ^ ec := by
    have : 1 ≤ (n + 2) ^ ec := Nat.one_le_pow _ _ (by omega)
    omega
  have h2 : n * n ≤ (n + 2) ^ 2 := by nlinarith
  have h3 : 512 ≤ (n + 2) ^ 9 := by
    calc 512 = 2 ^ 9 := by norm_num
      _ ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega) 9
  calc 100 * (n * (N + 1) * n) = 100 * ((n * n) * (N + 1)) := by ring
    _ ≤ 100 * ((n + 2) ^ 2 * (2 * (n + 2) ^ ec)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
    _ = 200 * ((n + 2) ^ 2 * (n + 2) ^ ec) := by ring
    _ ≤ (n + 2) ^ 9 * ((n + 2) ^ 2 * (n + 2) ^ ec) := Nat.mul_le_mul_right _ (by omega)
    _ = (n + 2) ^ (ec + 11) := by ring
    _ ≤ fuel := hf
theorem err_real (X fuel : ℕ) (hX : 100 * X ≤ fuel) :
    (X : ℝ) / 2 ^ (Nat.log 2 fuel) ≤ 1 / 50 := by
  have hlt : fuel < 2 ^ (Nat.log 2 fuel + 1) := Nat.lt_pow_succ_log_self (by norm_num) fuel
  rw [pow_succ] at hlt
  have h : 50 * X ≤ 2 ^ Nat.log 2 fuel := by omega
  have hpos : (0 : ℝ) < 2 ^ (Nat.log 2 fuel) := by positivity
  rw [div_le_iff₀ hpos]
  have : (50 : ℝ) * X ≤ 2 ^ Nat.log 2 fuel := by exact_mod_cast h
  linarith
theorem lmOf_some (cand : ℕ × LInst → List (ℕ × ℕ))
    (f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ))) (fuel : ℕ) (L : LInst)
    (cs : List Bool) (sol : List (ℕ × ℕ)) (h : f (lpData L (cand (fuel, L))) = some sol) :
    lmOf cand f (fuel, L, cs) = post fuel L (cand (fuel, L)) sol cs := by
  simp only [lmOf, h, Option.elim]
theorem lm_correct (cand : ℕ × LInst → List (ℕ × ℕ))
    (f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ))) (hf : SolverSpec f)
    (hok : ∀ fuel L, CandOK L (cand (fuel, L))) (ec : ℕ)
    (hc : ∀ I : Instance, I.Valid → 120 ^ 3 ≤ OPT I → ∀ fuel, (I.n + 2) ^ ec ≤ fuel →
      (cand (fuel, ofInst I)).length ≤ (I.n + 2) ^ ec ∧
      ∃ S : List (ℕ × ℕ), (∀ x ∈ S, x ∈ cand (fuel, ofInst I)) ∧ (S.map Prod.fst).Nodup ∧
        (∀ t, ((S.filter fun x => decide (x.2 ≤ t ∧ t < x.2 + (job (ofInst I) x.1).1)).length) ≤ I.m) ∧
        (1 - 6 / (120 : ℝ)) * (OPT I : ℝ) ≤ S.length)
    (I : Instance) (hI : I.Valid) (hm : 20 ^ 3 ≤ I.m) (hO : 120 ^ 3 ≤ OPT I) (fuel R : ℕ)
    (hfuel : (I.n + 2) ^ (ec + 11) ≤ fuel) (hR : fuel ≤ R) :
    5 / 6 * (OPT I : ℝ) ≤
      avgC R (fun cs => ((clean (ofInst I) (lmOf cand f (fuel, ofInst I, cs))).length : ℝ)) := by
  set L := ofInst I with hL
  set E := cand (fuel, L) with hEdef
  have hn : L.2.length = I.n := by simp [hL, ofInst]
  have hmL : L.1 = I.m := rfl
  have hE := hok fuel L
  have hfuel0 : (I.n + 2) ^ ec ≤ fuel :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hfuel
  obtain ⟨hNlen, S, hSE, hSnd, hScov, hSopt⟩ := hc I hI hO fuel hfuel0
  have hdims := lpDims L E
  have hfeas0 := (xS_feas L E hE [] (by simp) (by simp) (by intro t; simp)).1
  obtain ⟨sol, hsol, hpos, hFsol, hopt⟩ := hf (lpData L E).1 (lpData L E).2.1 (lpData L E).2.2
    hdims.1 hdims.2 ⟨_, hfeas0⟩ ⟨L.2.length, fun x hx => obj_le_n L E hE x hx⟩
  have hsol' : f (lpData L E) = some sol := hsol
  have hlenQ : (toQ sol).length = E.length := (feas_rows L E hE.1 _ hFsol).1
  have hlen : sol.length = E.length := by simpa [toQ] using hlenQ
  set V := (E.map (wOf E (toQ sol))).sum with hV
  have hVS : (S.length : ℚ) ≤ V := by
    obtain ⟨hFS, hSval⟩ := xS_feas L E hE S (fun x hx => hSE x hx) hSnd (fun t => by
      have := hScov t; rw [← hmL] at this; simpa [covers] using this)
    have := hopt _ hFS
    rw [dot_obj L E hE.1 _ hlenQ] at this
    linarith
  set Q := Qof sol
  set a := aOf E sol
  have hQ : 0 < Q := Qof_pos sol hpos
  have hx := lpfeas_aOf L E sol hE hpos hFsol
  have hsumR : (E.map fun e => (a e : ℝ) / Q).sum = (V : ℝ) := by
    have h1 : (E.map fun e => (a e : ℚ) / Q) = E.map (wOf E (toQ sol)) := by
      apply List.map_congr_left; intro e he; exact aOf_div E sol hpos hlen he
    have h2 : ((E.map fun e => (a e : ℚ) / Q).sum : ℝ) = (E.map fun e => (a e : ℝ) / Q).sum := by
      rw [Rat.cast_list_sum, List.map_map]; congr 1; apply List.map_congr_left; intro e _
      simp
    rw [← h2, h1]
  have hround := lm_round L E hE Q 20 a hQ (by norm_num) hx (by rw [hmL]; exact hm)
  rw [hsumR] at hround
  set b := Nat.log 2 fuel
  set h : List ℕ → ℝ := fun picks => ((greedyAssign L (chosenLM L E picks)).length : ℝ)
  have hW := wt_ok L E hE Q 20 a hQ (by norm_num) hx
  have hM : ∀ l, |h l| ≤ (L.2.length : ℝ) := by
    intro l
    rw [abs_of_nonneg (by positivity)]
    show ((greedyAssign L (chosenLM L E l)).length : ℝ) ≤ _
    exact_mod_cast feasB_length L _ (greedy_feas L E hE l)
  have hcoins : L.2.length * b ≤ R := by
    rw [hn]
    refine le_trans (coins_le I.n fuel ?_ ?_) hR
    · exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hfuel
    · calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (I.n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ ≤ (I.n + 2) ^ (ec + 11) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ fuel := hfuel
  have hclose := runSeq_close (wtLM E Q 20 a) h (L.2.length : ℝ) (E.length + 1) b L.2.length R []
    hW hM hcoins
  have hout : ∀ cs, ((clean L (lmOf cand f (fuel, L, cs))).length : ℝ) =
      h (runSeq (wtLM E Q 20 a) b L.2.length [] cs) := by
    intro cs
    have : lmOf cand f (fuel, L, cs) = greedyAssign L (chosenLM L E
        (runSeq (wtLM E Q 20 a) b L.2.length [] cs)) := by
      rw [lmOf_some cand f fuel L cs sol hsol', post, wtL_eq E sol hE.1 hlen]
    rw [this, clean, if_pos (greedy_feas L E hE _)]
  simp only [hout]
  have herr : ((L.2.length : ℝ) * ((E.length + 1 : ℕ) : ℝ) * (L.2.length : ℝ)) / 2 ^ b ≤ 1 / 50 := by
    have := err_real (I.n * (E.length + 1) * I.n) fuel (err_nat I.n E.length ec fuel hNlen hfuel)
    rw [hn]; push_cast at this ⊢; exact this
  have hclose' := (abs_sub_le_iff.mp hclose).2
  have hO1 : (1 : ℝ) ≤ OPT I := by
    have : 1 ≤ OPT I := le_trans (by norm_num) hO
    exact_mod_cast this
  have hVS' : ((1 - 6 / (120 : ℝ)) * (OPT I : ℝ)) ≤ (V : ℝ) := by
    have : ((S.length : ℚ) : ℝ) ≤ (V : ℝ) := by exact_mod_cast hVS
    push_cast at this; linarith
  push_cast at hclose' herr hround
  have : (1 - 1 / (20 : ℝ)) ^ 2 * (V : ℝ) ≥ (1 - 1 / (20 : ℝ)) ^ 2 * ((1 - 6 / 120) * OPT I) :=
    mul_le_mul_of_nonneg_left hVS' (by positivity)
  norm_num at this hround ⊢
  linarith
end CoordBoundaries.Throughput.LM3
end


