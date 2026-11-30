-- Prove2me | Definitions.hex_5b.hex_ba.Def_CS494X_G3
-- name    : CS494X_G3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:12:49.215048+00:00
-- url     : https://prove2.me/theorems/5bbae28f-c538-5e50-a5d8-fb32824b46f0
-- title:
--   Catalytic sorting machine library, part G3
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_9e.hex_66.Def_CS494X_G2
import Definitions.hex_c0.hex_f0.Def_CS494X_C2

set_option maxHeartbeats 4000000


section
set_option autoImplicit false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.RCE CS494S.EVA
theorem ec_of_invC (n b : ℕ) (st : St) (hI : InvC n b st) : EC (prmOf n b) (Wof n b) st := by
  have hcap := RC.capC_lt' n b hI.n_pos hI.b_pos hI.creg
  set p := prmOf n b with hp
  have hok := hI.ok
  have hsz : p.sz = 2 ^ p.LS := p.sz_eq hok.c0_le
  have hcapE : capC n b = baseOf n b + (2 ^ (Nat.log 2 p.W + 1) *
      (16 * p.kap * 2 ^ p.LS * (p.depth + 1) + p.HP) + 8 * p.W) := rfl
  have hk2 : 2 ≤ p.kap := le_max_left _ _
  have hm2 : 2 ≤ 2 ^ (Nat.log 2 p.W + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (Nat.log 2 p.W + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hL1 : 1 ≤ 2 ^ p.LS := Nat.one_le_two_pow
  have hA : 64 * (p.depth + 1) ≤ 2 ^ (Nat.log 2 p.W + 1) * (16 * p.kap * 2 ^ p.LS * (p.depth + 1) + p.HP) := by
    have h1 : 32 * (p.depth + 1) ≤ 16 * p.kap * 2 ^ p.LS * (p.depth + 1) := by
      have : 32 ≤ 16 * p.kap * 2 ^ p.LS := by nlinarith
      exact Nat.mul_le_mul_right _ this
    nlinarith
  have hB : 2 ^ p.LS ≤ 2 ^ (Nat.log 2 p.W + 1) * (16 * p.kap * 2 ^ p.LS * (p.depth + 1) + p.HP) := by
    have h1 : 2 ^ p.LS ≤ 16 * p.kap * 2 ^ p.LS * (p.depth + 1) := by
      have : 1 ≤ 16 * p.kap * (p.depth + 1) := by nlinarith
      nlinarith
    nlinarith
  have hW : (prmOf n b).W = Wof n b := rfl
  have hszW : p.sz < 2 ^ Wof n b := by rw [hsz]; omega
  refine ⟨hok, rfl, hI.w5, hI.w7, hI.w8, hI.w9, hI.w10, hI.w11, hI.w12, hI.w13, hI.w16, hI.w34,
    hszW, ?_, by omega, ⟨?_, ?_⟩⟩
  · have : 2 ^ p.LS < 2 ^ Wof n b := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  · rw [hI.w20, hI.dlen, hcapE, hW]; omega
  · rw [hI.dlen]; exact hcap
theorem log_depth_le (K ℓ : ℕ) (h : ℓ ≤ 19 * 4 ^ K + 1) : Nat.log 2 ℓ ≤ 2 * K + 5 := by
  have h1 : ℓ ≤ 2 ^ (2 * K + 5) := by
    have : 2 ^ (2 * K + 5) = 32 * 4 ^ K := by
      rw [pow_add, pow_mul]; norm_num; ring
    have : 1 ≤ 4 ^ K := Nat.one_le_pow _ _ (by norm_num)
    omega
  calc Nat.log 2 ℓ ≤ Nat.log 2 (2 ^ (2 * K + 5)) := Nat.log_mono_right h1
    _ = 2 * K + 5 := Nat.log_pow (by norm_num) _
theorem tcost_le (n b ℓ : ℕ) (hℓ : ℓ ≤ (prmOf n b).depth) :
    TCost (prmOf n b).K ℓ (Wof n b) (Sof n) ≤ cDof n b := by
  have hL := log_depth_le (Kof n) ℓ hℓ
  have hco : ctlCost ≤ opCost (Wof n b) (Sof n) := RCE.ctl_le_op
  set o := opCost (Wof n b) (Sof n) with ho
  set K := Kof n with hK
  have hKK : (prmOf n b).K = K := rfl
  rw [hKK]
  unfold TCost KC cDof
  rw [← hK, ← ho]
  simp only [U]
  rw [← ho]
  have hq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  have hq2 : (K + 2) * (K + 2) ≤ 4 * (K + 1) ^ 2 := by nlinarith
  have hU : o + ctlCost ≤ 2 * o := by omega
  have t1 : 1000 * (Nat.log 2 ℓ + 2) * (o + ctlCost) ≤ 14000 * ((K + 1) ^ 2 * o) := by
    calc 1000 * (Nat.log 2 ℓ + 2) * (o + ctlCost) ≤ 1000 * (2 * K + 7) * (2 * o) :=
          Nat.mul_le_mul (by omega) hU
      _ = 2000 * ((2 * K + 7) * o) := by ring
      _ ≤ 2000 * (7 * ((K + 1) ^ 2 * o)) := by
          apply Nat.mul_le_mul_left
          have : 2 * K + 7 ≤ 7 * (K + 1) ^ 2 := by nlinarith
          calc (2 * K + 7) * o ≤ (7 * (K + 1) ^ 2) * o := Nat.mul_le_mul_right _ this
            _ = 7 * ((K + 1) ^ 2 * o) := by ring
      _ = 14000 * ((K + 1) ^ 2 * o) := by ring
  have t2 : (K + 2) * (K + 2) * (101 * (o + ctlCost)) ≤ 808 * ((K + 1) ^ 2 * o) := by
    calc (K + 2) * (K + 2) * (101 * (o + ctlCost)) ≤ (4 * (K + 1) ^ 2) * (101 * (2 * o)) :=
          Nat.mul_le_mul hq2 (by omega)
      _ = 808 * ((K + 1) ^ 2 * o) := by ring
  have t3 : o ≤ (K + 1) ^ 2 * o := Nat.le_mul_of_pos_left _ (by positivity)
  have t4 : 800000 * ((K + 1) ^ 2 * o) ≤
      10 ^ 5 * (K + 1) ^ 2 * (Nat.log 2 n + Nat.log 2 (Wof n b) + 8) * o := by
    calc 800000 * ((K + 1) ^ 2 * o) = 10 ^ 5 * (K + 1) ^ 2 * 8 * o := by ring
      _ ≤ 10 ^ 5 * (K + 1) ^ 2 * (Nat.log 2 n + Nat.log 2 (Wof n b) + 8) * o := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
  omega
theorem dEdgeP_ok (n b : ℕ) (x : List Bool) :
    let p := prmOf n b
    Desc x (Wof n b) (Sof n) (InvC n b) RCE.dEdgeProg
      (fun st => 1 ≤ st.w 40 ∧ st.w 40 ≤ p.vc.depth ∧ st.w 41 < p.vc.size (st.w 40) ∧
        st.w 42 < p.vc.fanin (st.w 40) (st.w 41))
      (fun st st' => st'.w 43 = p.vc.src (st.w 40) (st.w 41) (st.w 42) ∧
        st'.w 44 = selCode (p.vc.sel (st.w 40) (st.w 41) (st.w 42)) ∧
        st'.w 45 = selLane (p.vc.sel (st.w 40) (st.w 41) (st.w 42))) (cDof n b) := by
  intro p st ⟨hI, ⟨h1, hd, hi, hk⟩, hb⟩
  have ec := ec_of_invC n b st hI
  obtain ⟨s', c, hr, ⟨q43, q44, q45, qfr, qda, qdi, qst, qb⟩, hc⟩ :=
    dEdgeProg_fw (x := x) (S := Sof n) ec h1 hd hi hk hb
  exact ⟨s', c, hr, ⟨⟨q43, q44, q45⟩, qfr, qda, qdi, qst, qb⟩, le_trans hc (tcost_le n b _ hd)⟩
end RC
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort
theorem descs_ok' (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) (hn : 0 < n) (hb : 0 < b)
    (hreg : ¬ regL n (Wof n b)) :
    let p := prmOf n b
    EvalHyp (encodeKeys n b keys) (Wof n b) (Sof n) (InvC n b) p.vc (p.iv keys) p.om
      (sortedOutput b keys) p.heapPos p.LS p.HP p.kap (baseOf n b) (cDof n b)
      dSizeP dNodeP RCE.dEdgeProg dInP dOutP :=
  ⟨(prmOf n b).pure (prmOf_ok' n b hn hb hreg) keys hk (baseOf n b) le_rfl,
    fun st st' h hl hI => InvC.stable n b st st' h hl hI,
    dSizeP_ok _ n b, dNodeP_ok _ n b, dEdgeP_ok n b _, dInP_ok n b keys hk, dOutP_ok _ n b⟩
end RC
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting CS494S.Sort
def instSetup : Prog := RC.instSetupP
def dSizeC : Prog := RC.dSizeP
def dNodeC : Prog := RC.dNodeP
def dEdgeC : Prog := RCE.dEdgeProg
def dInC : Prog := RC.dInP
def dOutC : Prog := RC.dOutP
theorem prmOf_ok (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (hreg : ¬ regL n (Wof n b)) :
    (prmOf n b).Ok :=
  RC.prmOf_ok' n b hn hb hreg
theorem capC_lt (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (hreg : ¬ regL n (Wof n b)) :
    capC n b < 2 ^ Wof n b :=
  RC.capC_lt' n b hn hb hreg
theorem instSetup_spec (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) (hn : 0 < n)
    (hb : 0 < b) (hreg : ¬ regL n (Wof n b)) (z : List Bool) (hz : z.length = capC n b)
    (st : St) (h : SCtx n b (Lof n b) (Wof n b) z st) :
    let p := prmOf n b
    ∃ st' c, Run (encodeKeys n b keys) (Wof n b) (Sof n) instSetup st st' c ∧
      InvC n b st' ∧ (∀ i, st'.w i < 2 ^ Wof n b) ∧ st'.stk = [] ∧ st'.dirty = z ∧
      st'.w 16 = p.depth ∧ st'.w 17 = p.LS ∧ st'.w 18 = p.HP ∧ st'.w 19 = p.kap ∧
      st'.w 20 = baseOf n b ∧ c ≤ cSetupC n b :=
  RC.instSetup_spec' n b keys hn hb hreg z hz st h
theorem descs_ok (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) (hn : 0 < n) (hb : 0 < b)
    (hreg : ¬ regL n (Wof n b)) :
    let p := prmOf n b
    EvalHyp (encodeKeys n b keys) (Wof n b) (Sof n) (InvC n b) p.vc (p.iv keys) p.om
      (sortedOutput b keys) p.heapPos p.LS p.HP p.kap (baseOf n b) (cDof n b)
      dSizeC dNodeC dEdgeC dInC dOutC :=
  RC.descs_ok' n b keys hk hn hb hreg
end CS494S
end


