-- Prove2me | Definitions.hex_7c.hex_21.Def_CB_187
-- name    : CB_187
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:20:16.208067+00:00
-- url     : https://prove2.me/theorems/7c2149b9-6412-5a5b-ab85-a5e7f5eb2d17
-- title:
--   Coordinating Boundaries library, part 187
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R4.Main`, `Solutions.R4.Poly`, `Stub:CoordBoundaries.Throughput.Alg.exists_main1` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_186`, `Definitions.Def_CB_22`, `Definitions.Def_CB_60`, `Definitions.Def_CB_66`, `Definitions.Def_CB_67`, `Definitions.Def_CB_68`, `Definitions.Def_CB_69`, `Definitions.Def_CB_70`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_a5.hex_01.Def_CB_186
import Definitions.hex_96.hex_96.Def_CB_22
import Definitions.hex_ab.hex_19.Def_CB_60
import Definitions.hex_b7.hex_08.Def_CB_66
import Definitions.hex_2a.hex_78.Def_CB_67
import Definitions.hex_3c.hex_48.Def_CB_68
import Definitions.hex_94.hex_b4.Def_CB_69
import Definitions.hex_65.hex_88.Def_CB_70

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.R4
open Alg Smp M1
noncomputable def CANDS := Classical.choose exists_cands1
noncomputable def CFG := Classical.choose exists_cfg
noncomputable def LP1 := Classical.choose exists_lp1
noncomputable def A1 := Classical.choose exists_alg1
noncomputable def run (x : ℕ × ℕ × LInst × List Bool) (cd : PartL × ℕ) : LSched :=
  (LP1 (cd.1, CFG (cd.2, x.2.1, cd.1, x.2.2.1), x.2.2.1)).elim []
    (fun d => A1 ((cd.1, CFG (cd.2, x.2.1, cd.1, x.2.2.1), d.1, d.2), x.2.2.1,
      Nat.log 2 x.2.1, x.2.2.2))
noncomputable def mn (x : ℕ × ℕ × LInst × List Bool) : LSched :=
  ((CANDS (x.1, 1, x.2.1, x.2.2.1)).map (run x)).foldl (better x.2.2.1) []
theorem fold_better (L : LInst) : ∀ (l : List LSched) (acc : LSched), feasB L acc = true →
    feasB L (l.foldl (better L) acc) = true ∧ acc.length ≤ (l.foldl (better L) acc).length ∧
      ∀ t ∈ l, (clean L t).length ≤ (l.foldl (better L) acc).length
  | [], acc, h => ⟨h, le_rfl, by simp⟩
  | t :: l, acc, h => by
    obtain ⟨h1, h2, h3⟩ := fold_better L l (better L acc t) (feasB_better L acc t)
    have hl := better_ge_left L acc t
    have hr := better_ge_right L acc t
    rw [show clean L acc = acc by simp [clean, h]] at hl
    refine ⟨h1, hl.trans h2, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hr.trans h2
    · exact h3 u hu
theorem mn_feas (x : ℕ × ℕ × LInst × List Bool) : feasB x.2.2.1 (mn x) = true :=
  (fold_better _ _ [] (feasB_nil _)).1
theorem mn_ge (x : ℕ × ℕ × LInst × List Bool) (cd : PartL × ℕ)
    (hcd : cd ∈ CANDS (x.1, 1, x.2.1, x.2.2.1)) :
    (clean x.2.2.1 (run x cd)).length ≤ (clean x.2.2.1 (mn x)).length := by
  rw [show clean x.2.2.1 (mn x) = mn x by simp [clean, mn_feas]]
  exact (fold_better _ _ [] (feasB_nil _)).2.2 _ (List.mem_map.mpr ⟨cd, hcd, rfl⟩)
theorem mn_spec : ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H e : ℕ, ∀ I : Instance, I.Valid → 1 ≤ I.m →
    I.m ≤ mb → H ≤ OPT I → ∀ fuel R : ℕ, (I.n + 2) ^ e ≤ fuel → fuel ≤ R →
    (13 / 17 - 100 / (q : ℝ)) * (OPT I : ℝ) ≤
      avgC R (fun cs => ((clean (ofInst I) (mn (q, fuel, ofInst I, cs))).length : ℝ)) := by
  intro q hq mb
  obtain ⟨H0, ec, Kc, hc⟩ := (Classical.choose_spec exists_cands1).2 q hq mb
  obtain ⟨ecfg, hcfg⟩ := (Classical.choose_spec exists_cfg).2
  have hlp := (Classical.choose_spec exists_lp1).2
  have ha1 := (Classical.choose_spec exists_alg1).2
  set E1 := ∑ K ∈ Finset.range (Kc + 1), ecfg K
  refine ⟨max H0 1, 3 * ec + E1 + (Kc + 3) + (2 * q + 2) + 8, ?_⟩
  intro I hI hm1 hmb hH fuel R hf hR
  have hn2 : 2 ≤ I.n + 2 := by omega
  have hfe : ∀ a, a ≤ 3 * ec + E1 + (Kc + 3) + (2 * q + 2) + 8 → (I.n + 2) ^ a ≤ fuel :=
    fun a ha => le_trans (Nat.pow_le_pow_right (by omega) ha) hf
  have hcf : ((I.n + 2) * (1 + 2)) ^ ec ≤ fuel := by
    refine le_trans ?_ (hfe (3 * ec) (by omega))
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ ec
    have h3 : 3 ≤ (I.n + 2) ^ 2 := by nlinarith
    calc (I.n + 2) * (1 + 2) ≤ (I.n + 2) * (I.n + 2) ^ 2 := Nat.mul_le_mul_left _ h3
      _ = (I.n + 2) ^ 3 := by ring
  obtain ⟨hKle, cd, hcd, P, hPO, hK1, O, hO⟩ :=
    hc 1 le_rfl I hI hm1 hmb (by rw [mul_one]; omega) fuel hcf
  set K := cd.2 with hKdef
  have hKc : K ≤ Kc := by have := hKle cd hcd; omega
  set L := ofInst I
  set cfg := CFG (K, fuel, cd.1, L) with hcfgdef
  have hcfgOK : CfgOK I P K cfg := hcfg I hI P K cd.1 hPO fuel (by
    refine hfe _ ?_
    have : ecfg K ≤ E1 := Finset.single_le_sum (f := ecfg) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
    omega)
  obtain ⟨xq, πq, hsome, s, π, hRep, hFC, hFO⟩ := hlp I hI P K cd.1 cfg hPO hcfgOK
  obtain ⟨X, side, μ, hX, hside, hlaw, hmarg, hsep, hbound⟩ :=
    ha1 I hI P K cd.1 cfg xq πq s π hPO hRep hFC
  have hF := hFO q 1 O hO
  have hD1 : s.DenseBlocks 1 q := le_trans hO.2.2.2.2.2.1 hF
  have hlen : P.len ≤ I.n := len_le_n hI hm1 (by omega) s hD1
  have hcoins : 2 * P.len * Nat.log 2 fuel ≤ R :=
    le_trans (coins_le I.n P.len fuel hlen (hfe 8 (by omega))) hR
  have hb := hbound (Nat.log 2 fuel) R hcoins
  have hcand := cand_bound hI hq hK1 O hO s π hFC hF X side μ hX hside hlaw hmarg hsep
  have h4q : 4 * q * (I.n + 2) ^ (K + 3) ≤ fuel := by
    have hq4 : 4 * q ≤ (I.n + 2) ^ (2 * q + 2) := by
      have h1 : q < 4 ^ q := Nat.lt_pow_self (by norm_num)
      calc 4 * q ≤ 4 * 4 ^ q := by omega
        _ = 2 ^ (2 * q + 2) := by rw [pow_add, pow_mul]; ring
        _ ≤ (I.n + 2) ^ (2 * q + 2) := Nat.pow_le_pow_left hn2 _
    calc 4 * q * (I.n + 2) ^ (K + 3) ≤ (I.n + 2) ^ (2 * q + 2) * (I.n + 2) ^ (Kc + 3) :=
          Nat.mul_le_mul hq4 (Nat.pow_le_pow_right (by omega) (by omega))
      _ = (I.n + 2) ^ ((2 * q + 2) + (Kc + 3)) := by rw [← pow_add]
      _ ≤ fuel := hfe _ (by omega)
  have herr := err_le I.n P.len ((cfg.map List.length).sum) K q fuel hlen
    (cfg_sum_le cfg hcfgOK) (by omega) h4q
  have hrun : ∀ cs, run (q, fuel, L, cs) cd =
      A1 ((cd.1, cfg, xq, πq), L, Nat.log 2 fuel, cs) := by
    intro cs
    show (LP1 (cd.1, cfg, L)).elim _ _ = _
    unfold LP1; rw [hsome]; rfl
  have havg : avgC R (fun cs => ((clean L (A1 ((cd.1, cfg, xq, πq), L, Nat.log 2 fuel, cs))).length : ℝ)) ≤
      avgC R (fun cs => ((clean L (mn (q, fuel, L, cs))).length : ℝ)) := by
    unfold avgC
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine Finset.sum_le_sum fun d _ => ?_
    have := mn_ge (q, fuel, L, List.ofFn d) cd hcd
    rw [hrun] at this
    show ((clean L (A1 ((cd.1, cfg, xq, πq), L, Nat.log 2 fuel, List.ofFn d))).length : ℝ) ≤
      ((clean L (mn (q, fuel, L, List.ofFn d))).length : ℝ)
    exact_mod_cast this
  simp only [A1] at havg
  have hOPT1 : (1 : ℝ) ≤ OPT I := by exact_mod_cast (show 1 ≤ OPT I by omega)
  have hqr : (100 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  set t := 1 / (q : ℝ) with ht
  have htpos : 0 < t := by positivity
  have ht100 : t ≤ 1 / 100 := by rw [ht]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqr
  have e8 : 8 / (q : ℝ) = 8 * t := by rw [ht]; ring
  have e2 : 2 / (q : ℝ) = 2 * t := by rw [ht]; ring
  have e100 : 100 / (q : ℝ) = 100 * t := by rw [ht]; ring
  rw [e8, e2] at hcand
  rw [e100]
  have hOPT0 : (0 : ℝ) ≤ OPT I := by positivity
  have key : (13 / 17 - 100 * t) * (OPT I : ℝ) ≤ (13 / 17 - 8 * t) * (1 - 2 * t) * OPT I - t := by
    nlinarith [mul_nonneg htpos.le hOPT0, mul_nonneg (mul_nonneg htpos.le htpos.le) hOPT0]
  linarith
end CoordBoundaries.Throughput.R4
end
section
open Classical Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace CoordBoundaries.Throughput.R4
open Alg Smp M1
abbrev encX : ℕ × ℕ × LInst × List Bool ↪ List Bool := encPair encNat (encPair encUnary (encPair encL encBits))
abbrev encCd : PartL × ℕ ↪ List Bool := encPair encPL encNat
theorem cands_pt : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × LInst × List Bool =>
    CANDS (x.1, 1, x.2.1, x.2.2.1)) encX (encList encCd) := by
  have hC := (Classical.choose_spec exists_cands1).1.tidy
  have h : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × LInst × List Bool => (x.1, 1, x.2.1, x.2.2.1))
      encX (encPair encNat (encPair encNat (encPair encUnary encL))) := by fun_prop
  exact hC.comp h
abbrev encP : (ℕ × ℕ × LInst × List Bool) × (PartL × ℕ) ↪ List Bool := encPair encX encCd
theorem cfg_pt : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × LInst × List Bool) × (PartL × ℕ) =>
    CFG (p.2.2, p.1.2.1, p.2.1, p.1.2.2.1)) encP encCfg := by
  have hC := (Classical.choose_spec exists_cfg).1.tidy
  have h : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × LInst × List Bool) × (PartL × ℕ) =>
      (p.2.2, p.1.2.1, p.2.1, p.1.2.2.1)) encP (encPair encNat (encPair encUnary (encPair encPL encL))) := by
    fun_prop
  exact hC.comp h
theorem lp_pt : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × LInst × List Bool) × (PartL × ℕ) =>
    LP1 (p.2.1, CFG (p.2.2, p.1.2.1, p.2.1, p.1.2.2.1), p.1.2.2.1)) encP
    (encOption (encPair encXQ encPiL)) := by
  have hL := (Classical.choose_spec exists_lp1).1.tidy
  have h1 : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × LInst × List Bool) × (PartL × ℕ) => p.2.1)
      encP encPL := by fun_prop
  have h3 : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × LInst × List Bool) × (PartL × ℕ) => p.1.2.2.1)
      encP encL := by fun_prop
  exact hL.comp (h1.prod (cfg_pt.prod h3))
theorem body_pt : ComputableTidilyInPolyTime
    (fun pd : ((ℕ × ℕ × LInst × List Bool) × (PartL × ℕ)) × (List (List (ℕ × ℕ)) × PiL) =>
      A1 ((pd.1.2.1, CFG (pd.1.2.2, pd.1.1.2.1, pd.1.2.1, pd.1.1.2.2.1), pd.2.1, pd.2.2),
        pd.1.1.2.2.1, Nat.log 2 pd.1.1.2.1, pd.1.1.2.2.2))
    (encPair encP (encPair encXQ encPiL)) encS := by
  have hA := (Classical.choose_spec exists_alg1).1.tidy
  have hcf : ComputableTidilyInPolyTime
      (fun pd : ((ℕ × ℕ × LInst × List Bool) × (PartL × ℕ)) × (List (List (ℕ × ℕ)) × PiL) =>
        CFG (pd.1.2.2, pd.1.1.2.1, pd.1.2.1, pd.1.1.2.2.1)) (encPair encP (encPair encXQ encPiL)) encCfg :=
    cfg_pt.comp (fst _ _)
  have hlog : ComputableTidilyInPolyTime
      (fun pd : ((ℕ × ℕ × LInst × List Bool) × (PartL × ℕ)) × (List (List (ℕ × ℕ)) × PiL) =>
        Nat.log 2 pd.1.1.2.1) (encPair encP (encPair encXQ encPiL)) encUnary := by
    have h : ComputableTidilyInPolyTime
        (fun pd : ((ℕ × ℕ × LInst × List Bool) × (PartL × ℕ)) × (List (List (ℕ × ℕ)) × PiL) =>
          pd.1.1.2.1) (encPair encP (encPair encXQ encPiL)) encUnary := by fun_prop
    exact unary_log_two.comp h
  have hpl : ComputableTidilyInPolyTime
      (fun pd : ((ℕ × ℕ × LInst × List Bool) × (PartL × ℕ)) × (List (List (ℕ × ℕ)) × PiL) =>
        pd.1.2.1) (encPair encP (encPair encXQ encPiL)) encPL := by fun_prop
  have hxq : ComputableTidilyInPolyTime
      (fun pd : ((ℕ × ℕ × LInst × List Bool) × (PartL × ℕ)) × (List (List (ℕ × ℕ)) × PiL) =>
        pd.2.1) (encPair encP (encPair encXQ encPiL)) encXQ := by fun_prop
  have hpi : ComputableTidilyInPolyTime
      (fun pd : ((ℕ × ℕ × LInst × List Bool) × (PartL × ℕ)) × (List (List (ℕ × ℕ)) × PiL) =>
        pd.2.2) (encPair encP (encPair encXQ encPiL)) encPiL := by fun_prop
  have hL : ComputableTidilyInPolyTime
      (fun pd : ((ℕ × ℕ × LInst × List Bool) × (PartL × ℕ)) × (List (List (ℕ × ℕ)) × PiL) =>
        pd.1.1.2.2.1) (encPair encP (encPair encXQ encPiL)) encL := by fun_prop
  have hcs : ComputableTidilyInPolyTime
      (fun pd : ((ℕ × ℕ × LInst × List Bool) × (PartL × ℕ)) × (List (List (ℕ × ℕ)) × PiL) =>
        pd.1.1.2.2.2) (encPair encP (encPair encXQ encPiL)) encBits := by fun_prop
  exact hA.comp ((hpl.prod (hcf.prod (hxq.prod hpi))).prod (hL.prod (hlog.prod hcs)))
theorem run_pt : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ × LInst × List Bool) × (PartL × ℕ) =>
    run p.1 p.2) encP encS := by
  have h := optionElimWithInput (body := fun (p : (ℕ × ℕ × LInst × List Bool) × (PartL × ℕ))
      (d : List (List (ℕ × ℕ)) × PiL) =>
      A1 ((p.2.1, CFG (p.2.2, p.1.2.1, p.2.1, p.1.2.2.1), d.1, d.2),
        p.1.2.2.1, Nat.log 2 p.1.2.1, p.1.2.2.2)) lp_pt (const ([] : LSched)) body_pt
  exact h
theorem outs_pt : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × LInst × List Bool =>
    (CANDS (x.1, 1, x.2.1, x.2.2.1)).map (run x)) encX (encList encS) :=
  mapWithInput cands_pt run_pt
theorem better_pt : ComputableTidilyInPolyTime
    (fun p : ((ℕ × ℕ × LInst × List Bool) × LSched) × LSched => better p.1.1.2.2.1 p.1.2 p.2)
    (encPair (encPair encX encS) encS) encS := by
  have hb := better_polytime.tidy
  have h : ComputableTidilyInPolyTime
      (fun p : ((ℕ × ℕ × LInst × List Bool) × LSched) × LSched => (p.1.1.2.2.1, p.1.2, p.2))
      (encPair (encPair encX encS) encS) (encPair encL (encPair encS encS)) := by fun_prop
  exact hb.comp h
theorem encS_clean_le (L : LInst) (s : LSched) : (encS (clean L s)).length ≤ (encS s).length := by
  unfold clean; split_ifs <;> simp
theorem mn_polytime : ComputableInPolyTime mn encX encS := by
  have hgrow : ∀ (x : ℕ × ℕ × LInst × List Bool) (st v : LSched),
      v ∈ (CANDS (x.1, 1, x.2.1, x.2.2.1)).map (run x) →
      (encS (better x.2.2.1 st v)).length ≤ (encS st).length +
        (encList encS ((CANDS (x.1, 1, x.2.1, x.2.2.1)).map (run x))).length := by
    intro x st v hv
    have hv' := SizedListEncoding.length_elem_le (encA := encS) (encL := encList encS) _ v hv
    unfold better
    split_ifs
    · have := encS_clean_le x.2.2.1 v; omega
    · have := encS_clean_le x.2.2.1 st; omega
  have h := foldlWithInput_of_bounded_growth (const ([] : LSched))
    ⟨outs_pt, better_pt, inferInstance, inferInstance⟩ ⟨outs_pt.polyBounded_length, hgrow⟩
  exact ComputableInPolyTime.of_tidy h
theorem exists_main1_proof : ∃ mn : ℕ × ℕ × LInst × List Bool → LSched,
    ComputableInPolyTime mn (encPair encNat (encPair encUnary (encPair encL encBits))) encS ∧
    ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H e : ℕ, ∀ I : Instance, I.Valid → 1 ≤ I.m → I.m ≤ mb →
      H ≤ OPT I → ∀ fuel R : ℕ, (I.n + 2) ^ e ≤ fuel → fuel ≤ R →
      (13 / 17 - 100 / (q : ℝ)) * (OPT I : ℝ) ≤
        avgC R (fun cs => ((clean (ofInst I) (mn (q, fuel, ofInst I, cs))).length : ℝ)) :=
  ⟨mn, mn_polytime, mn_spec⟩
end CoordBoundaries.Throughput.R4
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
open Smp
theorem exists_main1 : ∃ mn : ℕ × ℕ × LInst × List Bool → LSched,
    ComputableInPolyTime mn (encPair encNat (encPair encUnary (encPair encL encBits))) encS ∧
    ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H e : ℕ, ∀ I : Instance, I.Valid → 1 ≤ I.m → I.m ≤ mb →
      H ≤ OPT I → ∀ fuel R : ℕ, (I.n + 2) ^ e ≤ fuel → fuel ≤ R →
      (13 / 17 - 100 / (q : ℝ)) * (OPT I : ℝ) ≤
        avgC R (fun cs => ((clean (ofInst I) (mn (q, fuel, ofInst I, cs))).length : ℝ)) := by
  first
  | exact @CoordBoundaries.Throughput.R4.exists_main1_proof
  | exact CoordBoundaries.Throughput.R4.exists_main1_proof
  | (apply CoordBoundaries.Throughput.R4.exists_main1_proof <;> assumption)
end CoordBoundaries.Throughput.Alg
end


