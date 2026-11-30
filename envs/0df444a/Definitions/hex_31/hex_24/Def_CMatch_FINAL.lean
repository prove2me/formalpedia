-- Prove2me | Definitions.hex_31.hex_24.Def_CMatch_FINAL
-- name    : CMatch_FINAL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:45.759673+00:00
-- url     : https://prove2.me/theorems/3124af93-f991-5b14-8579-2ae4e687a141
-- title:
--   Catalytic matching: assembly
-- statement:
--   Assembles all layers into the final theorem. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_e8.hex_2b.Def_CMatch_TPA
import Definitions.hex_4d.hex_86.Def_CMatch_COMP
import Definitions.hex_2d.hex_cc.Def_CMatch_EN
import Definitions.hex_3d.hex_aa.Def_CMatch_OR
import Definitions.hex_0e.hex_5f.Def_CMatch_IMC
import Definitions.hex_28.hex_f3.Def_CMatch_LKR
import Definitions.hex_53.hex_8d.Def_CMatch_MATH
import Definitions.hex_a2.hex_72.Def_CMatch_P1B
import Definitions.hex_2e.hex_80.Def_CMatch_TPB

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def topProg (L : LibOps) (P1 : P1Ops) (P2 : P2Ops) : Prog NR :=
  .seq (cntP RN) (.ite (.zero RN) .skip (.seq (globP L) (mainP L P1 P2)))
theorem poly_eval (L : ℕ) : ((Polynomial.X + 2 : Polynomial ℕ) ^ 72).eval L = (L + 2) ^ 72 := by
  simp
theorem algorithm_exists (L : LibOps) (E : EngOps) (R : RankOps) (ent1 ent2 : EntCode) (I : ImpOps)
    (P1 : P1Ops) (P2 : P2Ops) (hL : LibOK L) (hE : EngOK E) (hR : RankOK E R)
    (hO : OracleOK ent1 ent2) (hI : ImpOK E I) (hP1 : P1OK P1) (hP2 : P2OK P2)
    (hTN : TwoNuLe) (hDH : DummyHasPM) (hDR : DummyRestrict) (hTE : TwoNuEqIffPM) :
    AlgorithmExists := by
  refine ⟨topProg L P1 P2, 593, 2000, 4000, (Polynomial.X + 2) ^ 72, by norm_num, ?_⟩
  rintro x ⟨n, G, hx⟩ τ hτ
  rw [poly_eval] at hτ
  set w := 593 * logBudget x.length with hwdef
  have hlenx : x.length = n + 1 + n * n := by rw [hx, graphBits_length]
  have hx2 : x[n]? = some false := by rw [hx]; exact graphBits_get_n G
  have hx1 : ∀ k, k < n → x[k]? = some true := fun k hk => by rw [hx]; exact graphBits_get_lt G k hk
  have hRN0 : (initSt x τ : St NR).reg RN = 0 := by simp [initSt, RN, rg]
  have hX1 : 1 ≤ (x.length + 2) ^ 4000 := Nat.one_le_pow _ _ (by omega)
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · 
    subst hn0
    have hc := cnt_exec (w := w) RN 0 hx1 hx2 (Nat.pos_of_ne_zero (by positivity)) (initSt x τ) rfl hRN0
    refine ⟨_, _, .seq hc (.iteT (by simp [Cond.eval]) (.skip _)), rfl, ?_, by omega⟩
    show maximumMatchingRelation x []
    rw [hx]; exact mmr_zero hTN G
  · obtain ⟨hU, hW, hpc⟩ := width_bounds n hn
    simp only [← hlenx] at hU hW hpc
    have hw' : 593 * (Nat.log 2 (x.length + 2) + 1) = w := rfl
    rw [hw', ← hτ] at hW hpc
    rw [← hτ] at hU
    have hb := gBounds_of n τ.length w hn hW hU
    have hA := hb.hA
    have hnB : n < 2 ^ w := hA _ (by have := hb.hV; omega)
    have hc := cnt_exec (w := w) RN n hx1 hx2 hnB (initSt x τ) rfl hRN0
    set sc : St NR := { setReg (initSt x τ) RN n with ih := n + 1 } with hsc
    have hregc : RegOK w sc := by
      intro q
      simp only [hsc, setReg, initSt]
      by_cases h : q = RN
      · subst h; simpa using hnB
      · rw [Function.update_of_ne h]
        split_ifs
        · apply hA
          have : x.length + 2 ≤ τ.length := by
            rw [hτ]; exact Nat.le_self_pow (by norm_num) _
          exact le_trans this (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _)
            (Nat.le_add_right _ _)))
        · exact Nat.pos_of_ne_zero (by positivity)
    have hhc : HeadsOK x sc :=
      ⟨show n + 1 ≤ x.length + 1 by rw [hlenx]; omega, show (0 : ℕ) ≤ τ.length from Nat.zero_le _⟩
    have hRNc : sc.reg RN = n := by simp [hsc]
    obtain ⟨s1, t1, he1, ⟨hg1, hc1, ho1, hr1, hh1⟩, ht1⟩ := glob_ok L hL hb sc hRNc hregc hhc
    have hc1' : s1.cat = τ := by rw [hc1, hsc]; rfl
    have ho1' : s1.out = [] := by rw [ho1, hsc]; rfl
    have hstd : StdPre x w n s1 := ⟨hn, hlenx, hg1, hr1, hh1, by rw [hc1']; exact hU, by rw [hc1']; exact hW⟩
    obtain ⟨s2, t2, he2, ⟨hc2, hm2⟩, ht2⟩ := main_ok L hL P1 P2 hP1 hP2 hDH hTE hDR G hx s1 hstd ho1'
    refine ⟨s2, _, .seq hc (.iteF (by simp [Cond.eval, hsc, hn.ne']) (.seq he1 he2)),
      by rw [hc2, hc1'], hm2, ?_⟩
    rw [hc1'] at ht2
    have hb1 := hpc 1
    have hb40 := hpc 40
    have hb50 := hpc 50
    set Y := (x.length + 2) ^ 80 with hY
    have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ (by omega)
    have e40 : (x.length + 2) ^ (80 * 40) = Y ^ 40 := by rw [hY, ← pow_mul]
    have e50 : (x.length + 2) ^ (80 * 50) = Y ^ 50 := by rw [hY, ← pow_mul]
    rw [e40] at hb40; rw [e50] at hb50
    have hYY : Y ≤ Y ^ 50 := Nat.le_self_pow (by norm_num) Y
    have hY40 : Y ^ 40 ≤ Y ^ 50 := Nat.pow_le_pow_right hY1 (by norm_num)
    have hk : (x.length + 2) ^ 4000 = Y ^ 50 := by rw [hY, ← pow_mul]
    rw [hk]
    replace hb1 : 2 ^ gB n + x.length + τ.length + gK n + w + 16 ≤ Y := by
      have := hb1; simp only [pc, pow_one, Nat.mul_one] at this; exact this
    have hlgb : gLg n ≤ gB n := by unfold gB; omega
    have hb2 : gB n < 2 ^ gB n := Nat.lt_two_pow_self
    unfold mainCost at ht2
    unfold globCost at ht1
    simp only [preA, saveR, preB, preP2, List.length_cons, List.length_nil] at ht2
    omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
abbrev zfL : LibOps := libOps
abbrev zfE : EngOps := mkEng zfL (mkK zfL)
abbrev zfR : RankOps := mkRank zfL zfE
abbrev zfI : ImpOps := mkImp zfL zfE zfR (ent1 zfL)
abbrev zfP1 : P1Ops := mkP1 zfL zfE zfR (ent1 zfL) zfI
theorem zfE_ok : EngOK zfE := mkEng_ok zfL (mkK zfL) libOK (mkK_ok zfL libOK)
theorem zfR_ok : RankOK zfE zfR := mkRank_ok zfL zfE libOK zfE_ok
theorem zfO_ok : OracleOK (ent1 zfL) (ent2 zfL) := oracleOK zfL libOK
theorem zfI_ok : ImpOK zfE zfI :=
  mkImp_ok zfL zfE zfR (ent1 zfL) (ent2 zfL) libOK zfE_ok zfR_ok zfO_ok bridge1 (geelenLocalOpt pfFacts)
    improvesPotential (rankLeTwoNu pfFacts) charpolyRevBound rankViaCharpolyRev
theorem zfP1_ok : P1OK zfP1 :=
  mkP1_ok zfL zfE zfR (ent1 zfL) (ent2 zfL) zfI libOK zfE_ok zfR_ok zfO_ok zfI_ok bridge1 rankJump defiPersist
    (geelenLocalOpt pfFacts)
theorem final_of (P2 : P2Ops) (hP2 : P2OK P2) : InCLP graphDomain maximumMatchingRelation :=
  main_of compileCorrect
    (algorithm_exists zfL zfE zfR (ent1 zfL) (ent2 zfL) zfI zfP1 P2 libOK zfE_ok zfR_ok zfO_ok zfI_ok zfP1_ok hP2
      twoNuLe dummyHasPM dummyRestrict twoNuEqIffPM)
end CatalyticMatching.Impl
end


