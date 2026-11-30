-- Prove2me | Definitions.hex_ca.hex_06.Def_CB_199
-- name    : CB_199
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:24:32.8237+00:00
-- url     : https://prove2.me/theorems/ca067ce1-09e3-518c-a901-aca636d4077f
-- title:
--   Coordinating Boundaries library, part 199
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.ASM2.Poly`, `Stub:CoordBoundaries.Throughput.Alg.exists_main2` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_198`, `Definitions.Def_CB_147`, `Definitions.Def_CB_214`, `Definitions.Def_CB_22`, `Definitions.Def_CB_31`, `Definitions.Def_CB_60`, `Definitions.Def_CB_68`, `Definitions.Def_CB_83`, `Definitions.Def_CB_87`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_af.hex_6b.Def_CB_198
import Definitions.hex_90.hex_56.Def_CB_147
import Definitions.hex_b8.hex_44.Def_CB_214
import Definitions.hex_96.hex_96.Def_CB_22
import Definitions.hex_bf.hex_b2.Def_CB_31
import Definitions.hex_ab.hex_19.Def_CB_60
import Definitions.hex_3c.hex_48.Def_CB_68
import Definitions.hex_53.hex_25.Def_CB_83
import Definitions.hex_7d.hex_8a.Def_CB_87

section
open Classical Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace CoordBoundaries.Throughput.ASM2
open Alg Smp M1 M2
abbrev X := ℕ × ℕ × LInst × List Bool
abbrev encX : X ↪ List Bool := encPair encNat (encPair encUnary (encPair encL encBits))
abbrev encCd : PartL × ℕ ↪ List Bool := encPair encPL encNat
theorem delta_pt : ComputableTidilyInPolyTime (fun x : X => DeltaL x.1 x.2.2.1) encX encNat := by
  have hT : ComputableTidilyInPolyTime (fun x : X => MRG.tP x.2.2.1) encX encNat :=
    MRG.tP_pt.comp (by fun_prop)
  have hl : ComputableTidilyInPolyTime (fun x : X => Nat.log 2 (MRG.tP x.2.2.1)) encX encNat :=
    unary_to_binary.comp (binary_log_two.comp hT)
  have hq : ComputableTidilyInPolyTime (fun x : X => x.1) encX encNat := by fun_prop
  unfold DeltaL
  fun_prop
theorem cands_pt : ComputableTidilyInPolyTime (fun x : X => cands x) encX (encList encCd) := by
  have hC := (Classical.choose_spec exists_cands1).1.tidy
  have hd := delta_pt
  have h : ComputableTidilyInPolyTime (fun x : X => (x.1, DeltaL x.1 x.2.2.1, x.2.1, x.2.2.1))
      encX (encPair encNat (encPair encNat (encPair encUnary encL))) := by fun_prop
  exact hC.comp h
theorem kmaxL_pt : ComputableTidilyInPolyTime kmaxL (encList encCd) encNat := by
  unfold kmaxL
  fun_prop
theorem rhos_pt : ComputableTidilyInPolyTime (fun x : X => rhos x) encX encRho := by
  have hC := (Classical.choose_spec exists_col).1.tidy
  have hk : ComputableTidilyInPolyTime (fun x : X => kmaxL (cands x)) encX encNat := kmaxL_pt.comp cands_pt
  have hf : ComputableTidilyInPolyTime (fun x : X => x.2.1 / 2) encX encUnary :=
    (unary_div_const 2).comp (by fun_prop)
  have hn : ComputableTidilyInPolyTime (fun x : X => x.2.2.1.2.length) encX encNat :=
    unary_to_binary.comp ((length_list (encPair encNat (encPair encNat encNat))).comp (by fun_prop))
  have hq : ComputableTidilyInPolyTime (fun x : X => x.1) encX encNat := by fun_prop
  have hc : ComputableTidilyInPolyTime (fun x : X => x.2.2.2) encX encBits := by fun_prop
  exact hC.comp (hq.prod (hk.prod (hn.prod (hf.prod hc))))
abbrev encP : X × (PartL × ℕ) ↪ List Bool := encPair encX encCd
theorem stg_pt : ComputableTidilyInPolyTime (fun p : X × (PartL × ℕ) =>
    STG ((p.1.1, DeltaL p.1.1 p.1.2.2.1, p.2.2, p.1.2.1), p.2.1, rhos p.1, p.1.2.2.1)) encP
    (encOption encOut) := by
  have hS := (Classical.choose_spec exists_stage).1.tidy
  have hd : ComputableTidilyInPolyTime (fun p : X × (PartL × ℕ) => DeltaL p.1.1 p.1.2.2.1) encP encNat :=
    delta_pt.comp (fst _ _)
  have hr : ComputableTidilyInPolyTime (fun p : X × (PartL × ℕ) => rhos p.1) encP encRho :=
    rhos_pt.comp (fst _ _)
  have h : ComputableTidilyInPolyTime (fun p : X × (PartL × ℕ) =>
      ((p.1.1, DeltaL p.1.1 p.1.2.2.1, p.2.2, p.1.2.1), p.2.1, rhos p.1, p.1.2.2.1)) encP
      (encPair (encPair encNat (encPair encNat (encPair encNat encUnary))) (encPair encPL (encPair encRho encL))) := by
    fun_prop
  exact hS.comp h
abbrev encQ : (X × (PartL × ℕ)) × OutL ↪ List Bool := encPair encP encOut
theorem body_pt : ComputableTidilyInPolyTime (fun pd : (X × (PartL × ℕ)) × OutL =>
    body pd.1.1 pd.1.2 pd.2) encQ encS := by
  have hb := better_polytime'.tidy
  have hA := (Classical.choose_spec (exists_alg2 WIT WIT_pt)).1.tidy
  have hG := (Classical.choose_spec (exists_glob WIT WIT_pt)).1.tidy
  have hcs : ComputableTidilyInPolyTime (fun pd : (X × (PartL × ℕ)) × OutL =>
      pd.1.1.2.2.2.drop (pd.1.1.2.1 / 2)) encQ encBits :=
    bitsDropWithInput (by fun_prop) ((unary_div_const 2).comp (by fun_prop))
  have hlog : ComputableTidilyInPolyTime (fun pd : (X × (PartL × ℕ)) × OutL =>
      Nat.log 2 pd.1.1.2.1) encQ encUnary := unary_log_two.comp (by fun_prop)
  have h1 : ComputableTidilyInPolyTime (fun pd : (X × (PartL × ℕ)) × OutL =>
      ((pd.1.2.1, pd.2), pd.1.1.2.2.1, (pd.1.1.2.1, Nat.log 2 pd.1.1.2.1),
        pd.1.1.2.2.2.drop (pd.1.1.2.1 / 2))) encQ
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encUnary encUnary) encBits))) := by
    fun_prop
  have h2 : ComputableTidilyInPolyTime (fun pd : (X × (PartL × ℕ)) × OutL =>
      ((pd.1.2.1, pd.2), pd.1.1.2.2.1, (pd.1.1.1, pd.1.1.2.1, Nat.log 2 pd.1.1.2.1),
        pd.1.1.2.2.2.drop (pd.1.1.2.1 / 2))) encQ
      (encPair (encPair encPL encOut) (encPair encL (encPair (encPair encNat (encPair encUnary encUnary))
        encBits))) := by
    fun_prop
  have hA' := hA.comp h1
  have hG' := hG.comp h2
  have hL : ComputableTidilyInPolyTime (fun pd : (X × (PartL × ℕ)) × OutL => pd.1.1.2.2.1) encQ encL := by
    fun_prop
  have h3 := hb.comp (hL.prod (hA'.prod hG'))
  exact h3
theorem run_pt : ComputableTidilyInPolyTime (fun p : X × (PartL × ℕ) => run p.1 p.2) encP encS := by
  have h := optionElimWithInput (body := fun (p : X × (PartL × ℕ)) (d : OutL) => body p.1 p.2 d)
    stg_pt (const ([] : LSched)) body_pt
  exact h
theorem outs_pt : ComputableTidilyInPolyTime (fun x : X => (cands x).map (run x)) encX (encList encS) :=
  mapWithInput cands_pt run_pt
theorem cc_pt : ComputableTidilyInPolyTime (fun x : X => ccOut x) encX encS := by
  have hC := (Classical.choose_spec exists_cc).1.tidy
  have hk : ComputableTidilyInPolyTime (fun x : X => Nat.log 2 x.2.1 / 8) encX encNat :=
    unary_to_binary.comp ((unary_div_const 8).comp (unary_log_two.comp (by fun_prop)))
  have h : ComputableTidilyInPolyTime (fun x : X => (x.1, Nat.log 2 x.2.1 / 8, x.2.1, x.2.2.1, x.2.2.2))
      encX (encPair encNat (encPair encNat (encPair encUnary (encPair encL encBits)))) := by fun_prop
  exact hC.comp h
theorem better_pt : ComputableTidilyInPolyTime
    (fun p : (X × LSched) × LSched => better p.1.1.2.2.1 p.1.2 p.2)
    (encPair (encPair encX encS) encS) encS := by
  have hb := better_polytime'.tidy
  have h : ComputableTidilyInPolyTime
      (fun p : (X × LSched) × LSched => (p.1.1.2.2.1, p.1.2, p.2))
      (encPair (encPair encX encS) encS) (encPair encL (encPair encS encS)) := by fun_prop
  exact hb.comp h
theorem encS_clean_le (L : LInst) (s : LSched) : (encS (clean L s)).length ≤ (encS s).length := by
  unfold clean; split_ifs <;> simp
theorem mn_polytime : ComputableInPolyTime mn encX encS := by
  have hgrow : ∀ (x : X) (st v : LSched), v ∈ (cands x).map (run x) →
      (encS (better x.2.2.1 st v)).length ≤ (encS st).length +
        (encList encS ((cands x).map (run x))).length := by
    intro x st v hv
    have hv' := SizedListEncoding.length_elem_le (encA := encS) (encL := encList encS) _ v hv
    unfold better
    split_ifs
    · have := encS_clean_le x.2.2.1 v; omega
    · have := encS_clean_le x.2.2.1 st; omega
  have h := foldlWithInput_of_bounded_growth cc_pt
    ⟨outs_pt, better_pt, inferInstance, inferInstance⟩ ⟨outs_pt.polyBounded_length, hgrow⟩
  exact ComputableInPolyTime.of_tidy h
theorem exists_main2_proof : ∃ mn : ℕ × ℕ × LInst × List Bool → LSched,
    ComputableInPolyTime mn (encPair encNat (encPair encUnary (encPair encL encBits))) encS ∧
    ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H e : ℕ, ∀ I : Instance, I.Valid → 1 ≤ I.m → I.m ≤ mb →
      H ≤ OPT I → ∀ fuel R : ℕ, ((I.n + 2) * (I.T + 2)) ^ e ≤ fuel → fuel ≤ R →
      (17 / 21 - 100 / (q : ℝ)) * (OPT I : ℝ) ≤
        avgC R (fun cs => ((clean (ofInst I) (mn (q, fuel, ofInst I, cs))).length : ℝ)) :=
  ⟨mn, mn_polytime, mn_spec⟩
end CoordBoundaries.Throughput.ASM2
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
open Smp
theorem exists_main2 : ∃ mn : ℕ × ℕ × LInst × List Bool → LSched,
    ComputableInPolyTime mn (encPair encNat (encPair encUnary (encPair encL encBits))) encS ∧
    ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H e : ℕ, ∀ I : Instance, I.Valid → 1 ≤ I.m → I.m ≤ mb →
      H ≤ OPT I → ∀ fuel R : ℕ, ((I.n + 2) * (I.T + 2)) ^ e ≤ fuel → fuel ≤ R →
      (17 / 21 - 100 / (q : ℝ)) * (OPT I : ℝ) ≤
        avgC R (fun cs => ((clean (ofInst I) (mn (q, fuel, ofInst I, cs))).length : ℝ)) := by
  first
  | exact @CoordBoundaries.Throughput.ASM2.exists_main2_proof
  | exact CoordBoundaries.Throughput.ASM2.exists_main2_proof
  | (apply CoordBoundaries.Throughput.ASM2.exists_main2_proof <;> assumption)
end CoordBoundaries.Throughput.Alg
end


