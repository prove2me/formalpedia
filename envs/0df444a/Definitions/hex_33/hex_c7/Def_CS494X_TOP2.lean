-- Prove2me | Definitions.hex_33.hex_c7.Def_CS494X_TOP2
-- name    : CS494X_TOP2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:22:06.044+00:00
-- url     : https://prove2.me/theorems/33c749e5-0a53-5b58-b70c-cb843442ba65
-- title:
--   Catalytic sorting machine library, part TOP2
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

import Definitions.hex_5b.hex_ba.Def_CS494X_G3
import Definitions.hex_d5.hex_35.Def_CS494X_P2b
import Definitions.hex_46.hex_ae.Def_CS494X_EVi

set_option maxHeartbeats 4000000


section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting CS494S.Sort Filter Topology
def progC : Prog := .seq instSetup (evalProg dSizeC dNodeC dEdgeC dInC dOutC)
def mainProg : Prog := .seq setup (.seq condL (.ite 4 progL progC))
def sortMachine : Machine := (CS494.Code.seq (initCode WC) (compile mainProg)).toMachine
theorem enc_unary_sort (n b : ℕ) (keys : List ℕ) (p : ℕ) (hp : p ≤ Lof n b) :
    (encodeKeys n b keys).getD p false = decide (p < Lof n b) := by
  have he : encodeKeys n b keys = List.replicate (Lof n b) true ++
      (false :: (natBits (Lof n b) n ++ natBits (Lof n b) b ++ keys.flatMap (natBits b))) := by
    simp [encodeKeys, Lof, List.append_assoc]
  rw [he]
  rcases Nat.lt_or_ge p (Lof n b) with hlt | hge
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hlt]
  · have hpe : p = Lof n b := by omega
    subst hpe
    simp [List.getD_eq_getElem?_getD]
theorem mainProg_correct (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) (hn : 0 < n)
    (hb : 0 < b) (z : List Bool) (hz : z.length = capAll n b) :
    ∃ st' c, Run (encodeKeys n b keys) (Wof n b) (Sof n) mainProg (St.init (Lof n b) z) st' c ∧
      st'.dirty = xorPrefix (sortedOutput b keys) z ∧
      initCost WC (Lof n b) + c ≤ costAll n b := by
  obtain ⟨st1, c1, hr1, hctx1, hc1⟩ := setup_spec n b keys hk hn hb (Sof n) z
  have hr1' : Run (encodeKeys n b keys) (Wof n b) (Sof n) setup (St.init (Lof n b) z) st1 c1 := hr1
  have hctx1' : SCtx n b (Lof n b) (Wof n b) z st1 := hctx1
  have hc1' : c1 ≤ 100 * opCost (Wof n b) (Sof n) * (Lof n b + 4) := hc1
  obtain ⟨st2, c2, hr2, hctx2, hw4, hc2⟩ :=
    condL_spec n b (Lof n b) (Wof n b) (Sof n) (encodeKeys n b keys) z st1 hctx1' rfl rfl
  by_cases hreg : regL n (Wof n b)
  · have hzl : n * b ≤ z.length := by rw [hz]; simp [capAll, hreg]
    obtain ⟨st3, c3, hr3, hd3, hc3⟩ := progL_spec n b keys hk hn hb (Sof n) z hzl st2 hctx2 hreg
    have hc3' : c3 ≤ costL n b := hc3
    have h4 : st2.w 4 % 2 = 1 := by rw [hw4, if_pos hreg]
    refine ⟨st3, c1 + (c2 + (c3 + ctlCost)), Run.seq hr1' (Run.seq hr2 (Run.iteT h4 hr3)), hd3, ?_⟩
    unfold costAll ctlCost
    rw [if_pos hreg]
    linarith
  · have hzc : z.length = capC n b := by rw [hz]; simp [capAll, hreg]
    obtain ⟨st3, c3, hr3, hinv, hbd, hstk, hdz, h16, h17, h18, h19, h20, hc3⟩ :=
      instSetup_spec n b keys hk hn hb hreg z hzc st2 hctx2
    have hok := prmOf_ok n b hn hb hreg
    have hE : ∀ ℓ, ℓ ≤ (prmOf n b).vc.depth → levelWork (prmOf n b).vc ℓ ≤ (prmOf n b).E :=
      fun ℓ hℓ => (prmOf n b).levelWork_le hok ℓ hℓ
    have hS : (prmOf n b).vc.depth + 8 ≤ Sof n := by
      show 19 * 4 ^ Kof n + 1 + 8 ≤ 19 * 4 ^ Kof n + 10
      omega
    have hlen : baseOf n b + evalSpace (Wof n b) (prmOf n b).vc.depth (prmOf n b).LS
        (prmOf n b).HP (prmOf n b).kap ≤ st3.dirty.length := by
      rw [hdz, hzc]; exact le_refl _
    have hdl : st3.dirty.length < 2 ^ Wof n b := by
      rw [hdz, hzc]; exact capC_lt n b hn hb hreg
    obtain ⟨st4, c4, hr4, hd4, -, -, -, hc4⟩ :=
      eval_correct (encodeKeys n b keys) (Wof n b) (Sof n) (InvC n b) (prmOf n b).vc
        ((prmOf n b).iv keys) (prmOf n b).om (sortedOutput b keys) (prmOf n b).heapPos
        (prmOf n b).LS (prmOf n b).HP (prmOf n b).kap (baseOf n b) (cDof n b) (prmOf n b).E
        dSizeC dNodeC dEdgeC dInC dOutC (descs_ok n b keys hk hn hb hreg) hE hS st3 hinv hbd hstk
        h16 h17 h18 h19 h20 hlen hdl
    have h4 : st2.w 4 % 2 = 0 := by rw [hw4, if_neg hreg]
    refine ⟨st4, c1 + (c2 + ((c3 + c4) + ctlCost)),
      Run.seq hr1' (Run.seq hr2 (Run.iteF h4 (Run.seq hr3 hr4))), ?_, ?_⟩
    · rw [hd4, hdz]
    · have hcC : costC n b = cSetupC n b + evalCost (Wof n b) (Sof n) (prmOf n b).vc.depth
          (prmOf n b).kap (prmOf n b).E (cDof n b) := rfl
      unfold costAll ctlCost
      rw [if_neg hreg, hcC]
      linarith
theorem fast_sort_main :
    ∃ (M : Machine) (c : ℕ → ℕ → ℕ) (A k : ℕ) (ε : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) ∧
      ∀ n b : ℕ, 0 < n → 0 < b →
        ((c n b : ℝ) ≤ A * b * (n : ℝ) ^ (1 + ε n) * (Nat.log 2 (n * b + 1) : ℝ) ^ k) ∧
        ∀ keys : List ℕ, IsKeyList n b keys →
          ∀ z : List Bool, z.length = c n b →
            ComputesWithin M (encodeKeys n b keys) z (sortedOutput b keys)
              (A * b * (n : ℝ) ^ (1 + ε n))
              (A * Nat.log 2 (n + b)) := by
  refine ⟨sortMachine, capAll, Anum, knum, epsOf, eps_tendsto, ?_⟩
  intro n b hn hb
  refine ⟨num_cap n b hn hb, ?_⟩
  intro keys hk z hz
  have hL : 1 ≤ Lof n b := by unfold Lof; omega
  have hLW : Lof n b < 2 ^ (WC * Lof n b) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by unfold WC; omega))
  obtain ⟨d0, t0, he0, hr0, ht0⟩ := init_correct WC (Lof n b) (Sof n) (by unfold WC; omega)
    hL (encodeKeys n b keys) z (enc_unary_sort n b keys) hLW
  have hr0' : Rel (Wof n b) (Sof n) (St.init (Lof n b) z) d0 := hr0
  obtain ⟨st', c, hrun, hdirty, hc⟩ := mainProg_correct n b keys hk hn hb z hz
  obtain ⟨d1, t1, he1, hr1, ht1⟩ := compile_correct hrun hr0'
  obtain ⟨cfg, hcfg, hstep, hdirt, hsp⟩ :=
    CS494.toMachine_run (CS494.Code.seq (initCode WC) (compile mainProg)) _ _ _ _
      (CS494.Exec.seq he0 he1)
  refine ⟨?_, t0 + t1, cfg, hcfg, hstep, ?_, ?_, ?_⟩
  · have hl : (sortedOutput b keys).length = n * b := (prmOf n b).sortedOutput_length keys hk
    rw [hl, hz]
    unfold capAll
    split_ifs
    · exact le_refl _
    · unfold capC baseOf; simp only; omega
  · have h1 : t0 + t1 ≤ costAll n b := by omega
    have h2 := num_time n b hn hb
    calc ((t0 + t1 : ℕ) : ℝ) ≤ (costAll n b : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2
  · have h1 := Rel.space_le hr1
    have h2 := num_space n b hn hb
    have h3 : Machine.cleanSpace cfg ≤ spaceAll n b := by rw [hsp]; unfold spaceAll; exact h1
    exact le_trans h3 h2
  · rw [hdirt, hr1.dirty, hdirty]
end CS494S
end


