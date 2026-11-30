-- Prove2me | Definitions.hex_64.hex_83.Def_CB_189
-- name    : CB_189
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:30:57.407132+00:00
-- url     : https://prove2.me/theorems/6483a4b2-e45c-4e04-a06d-bc393aaddad7
-- title:
--   Coordinating Boundaries library, part 189
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.GLOB.Corr` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_188`, `Definitions.Def_CB_23`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_69.hex_9d.Def_CB_188
import Definitions.hex_01.hex_3d.Def_CB_23

section
open Classical
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
theorem range_getD_sumN {α : Type*} (l : List α) (x : α) (f : α → ℕ) :
    ((List.range l.length).map fun i => f (l.getD i x)).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    simp only [Function.comp_def, List.getD_cons_succ, List.getD_cons_zero, ih, List.map_cons, List.sum_cons]
theorem cands_len (pl : PartL) (d : OutL) (L : LInst) (q j : ℕ) :
    (candsI (mkPre pl d L q) j).length ≤ szOut d := by
  have hp3 : (mkPre pl d L q).2.2.2 = idags d := rfl
  unfold candsI
  rw [hp3]
  split_ifs
  · rw [List.length_flatMap]
    have hlen : (idags d).length = d.2.2.1.length := by unfold idags; simp
    rw [hlen]
    calc _ ≤ ((List.range d.2.2.1.length).map fun B =>
          ((List.range (d.2.2.1.getD B []).length).map fun si => (stOf d B si).2.2.length).sum).sum := by
          apply List.sum_le_sum; intro B _
          rw [List.length_flatMap]
          have hlen2 : ((idags d).getD B []).length = (d.2.2.1.getD B []).length := by
            rw [idags_getB]; simp
          rw [hlen2]
          apply List.sum_le_sum; intro si _
          rw [idags_get]
          simp only
          split_ifs
          · rw [List.length_map]
            exact le_trans (List.length_filter_le _ _) (by simp)
          · simp
      _ = (d.2.2.1.map fun bl => (bl.map fun st => st.2.2.length).sum).sum := by
          rw [← range_getD_sumN d.2.2.1 [] (fun bl => (bl.map fun st => st.2.2.length).sum)]
          apply congrArg List.sum; apply List.map_congr_left; intro B _
          exact range_getD_sumN (d.2.2.1.getD B []) ([], (0, 0), []) (fun st => st.2.2.length)
      _ ≤ szOut d := by
          unfold szOut
          refine le_trans ?_ (Nat.le_add_left _ _)
          apply List.sum_le_sum; intro bl _
          apply List.sum_le_sum; intro st _
          omega
  · simp
theorem nz_len (w : List ℕ) (k : ℕ) (h : w.length ≤ k) (hk : 1 ≤ k) : (nz w).length ≤ k := by
  unfold nz; split_ifs <;> simp_all
theorem wtsS_len (pl : PartL) (d : OutL) (L : LInst) (q j : ℕ) (s : St) :
    (wtsS (mkPre pl d L q) j s).length ≤ szOut d + 1 := by
  unfold wtsS
  split_ifs
  · apply nz_len _ _ _ (by omega)
    unfold w0; simp only [List.length_cons, List.length_map]
    have := cands_len pl d L q j; omega
  · apply nz_len _ _ _ (by omega)
    unfold wsI inI; rw [List.length_map, dagI_eq]
    refine le_trans (List.length_filter_le _ _) ?_
    rw [List.length_map]; have := stOf_len_le d s.2.1 s.2.2.1; omega
  · apply nz_len _ _ _ (by omega)
    unfold wsI outI; rw [List.length_map, dagI_eq]
    refine le_trans (List.length_filter_le _ _) ?_
    rw [List.length_map]; have := stOf_len_le d s.2.1 s.2.2.1; omega
  · simp
theorem wtJ_ok (pl : PartL) (d : OutL) (L : LInst) (q : ℕ) (hist : List ℕ) :
    0 < (wtJ (D0 d) (Wj (mkPre pl d L q)) hist).sum ∧
      (wtJ (D0 d) (Wj (mkPre pl d L q)) hist).length ≤ szOut d + 1 :=
  ⟨wtsS_pos _ _ _, wtsS_len pl d L q _ _⟩
theorem extS_valid (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL) (L : LInst) (fuel j : ℕ)
    (s : St) (B i : ℕ) (h : extS wit pl L fuel j s = some (B, i)) : B < pl.2.length ∧ i < L.1 := by
  unfold extS at h
  split_ifs at h with hc
  · split at h
    · simp at h
    · split_ifs at h with hi
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]; exact ⟨hc.2, hi⟩
theorem codeOf_toO {I : Instance} {P : Partition I.T} (c : Option (ℕ × ℕ))
    (hc : ∀ B i, c = some (B, i) → B < P.len ∧ i < I.m) : codeOf (toO (I := I) (P := P) c) = c := by
  rcases c with _ | ⟨B, i⟩
  · rfl
  · have h := hc B i rfl
    simp [toO, dif_pos h, codeOf]
section Corr
variable {I : Instance} {P : Partition I.T} {pl : PartL}
theorem codesH_eq (hpl : PartOf pl P) (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (d : OutL)
    (q fuel : ℕ) (hist : List ℕ) :
    codesH wit pl d (ofInst I) q fuel hist =
      codesOf (fun k : Fin I.n => eJ I P wit pl fuel (mkPre pl d (ofInst I) q) k (segJ (D0 d) k hist)) := by
  unfold codesH codesOf
  apply List.ext_getElem (by simp [ofInst_len])
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  unfold eJ
  rw [codeOf_toO]
  intro B i h
  have := extS_valid _ _ _ _ _ _ B i h
  exact ⟨hpl.1 ▸ this.1, this.2⟩
theorem glAlg_spec (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) :
    ∀ q : ℕ, 100 ≤ q → ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL) (d : OutL)
      (s : ConfigSol I P K) (fuel : ℕ),
      PartOf pl P → BlkOK I P K d → s.x = xOf d → P.IsCopy K (yOf d) (xOf d) → StoreBy wit fuel s →
      (∀ α : Assign I P, s.asgLaw q α ≠ 0 → Feasible I (P.globSched q (fun j => (j : ℕ)) α)) →
      ∀ b R : ℕ, 4 * (I.n + 1) * (szOut d + 1) * b ≤ R →
        (∑ α : Assign I P, s.asgLaw q α * (P.Aglob q α : ℝ)) -
            4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 / 2 ^ b ≤
          avgC R (fun cs => ((clean (ofInst I) (glAlg wit ((pl, d), ofInst I, (q, fuel, b), cs))).length : ℝ)) := by
  intro q hq I _ P K pl d s fuel hpl hB hx _ hst hfeas b R hbR
  set pre := mkPre pl d (ofInst I) q with hpre
  set wt := wtJ (D0 d) (Wj pre) with hwt
  set h : List ℕ → ℝ := fun l => ((clean (ofInst I) (outS pl (ofInst I) q
    (codesH wit pl d (ofInst I) q fuel l))).length : ℝ) with hh
  set T := (ofInst I).2.length * D0 d with hT
  have hTn : T = I.n * D0 d := by rw [hT, ofInst_len]
  have hprod := iS_prod (D0 d) (Wj pre) (eJ I P wit pl fuel pre) (Nat.succ_pos _) I.n 0 []
    (fun α => ((clean (ofInst I) (outS pl (ofInst I) q (codesOf α))).length : ℝ)) h (by simp)
    (fun l _ => by
      simp only [hh, List.nil_append, zero_add]
      rw [codesH_eq hpl wit d q fuel l])
  have hideal : idealSeq wt h T [] = ∑ α : Assign I P, s.asgLaw q α * (P.Aglob q α : ℝ) := by
    rw [hTn, hwt, hprod]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hlaw : (∏ j : Fin I.n, nuJ (D0 d) (Wj pre) (eJ I P wit pl fuel pre) (0 + (j : ℕ)) (α j)) =
        s.asgLaw q α := by
      unfold ConfigSol.asgLaw
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [zero_add]; exact nu_eq hpl hB s hx wit fuel hst q hq j (α j)
    rw [hlaw]
    by_cases h0 : s.asgLaw q α = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [out_clean hpl q (by omega) α (hfeas α h0)]
  have hTb : T * b ≤ R := by
    rw [hTn]
    calc I.n * D0 d * b ≤ 4 * (I.n + 1) * (szOut d + 1) * b := by
          unfold D0; apply Nat.mul_le_mul_right; nlinarith
      _ ≤ R := hbR
  have hclose := runSeq_close' wt h (I.n : ℝ) (szOut d + 1) b T R []
    (fun hist => wtJ_ok pl d (ofInst I) q hist)
    (fun l => by
      rw [abs_of_nonneg (by positivity)]
      simp only [hh]; exact_mod_cast clean_len' I _)
    hTb
  have ha : (fun cs => ((clean (ofInst I) (glAlg wit ((pl, d), ofInst I, (q, fuel, b), cs))).length : ℝ)) =
      fun cs => h (runSeq wt b T [] cs) := by
    funext cs; rfl
  rw [ha, ← hideal]
  have habs := (abs_le.1 hclose).1
  have herr : ((T : ℕ) : ℝ) * ((szOut d + 1 : ℕ) : ℝ) * (I.n : ℝ) / 2 ^ b ≤
      4 * ((I.n : ℝ) + 1) ^ 2 * ((szOut d : ℝ) + 1) ^ 2 / 2 ^ b := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hTn]; unfold D0
    push_cast
    have hn : (0 : ℝ) ≤ I.n := Nat.cast_nonneg _
    have hs : (0 : ℝ) ≤ szOut d := Nat.cast_nonneg _
    have h1 : (I.n : ℝ) * I.n ≤ 4 * ((I.n : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (I.n : ℝ) * ((szOut d : ℝ) + 1) * ((szOut d : ℝ) + 1) * I.n =
        ((I.n : ℝ) * I.n) * ((szOut d : ℝ) + 1) ^ 2 := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith
end Corr
end CoordBoundaries.Throughput.GLOB
end


