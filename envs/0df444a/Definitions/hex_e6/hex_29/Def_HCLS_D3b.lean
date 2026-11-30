-- Prove2me | Definitions.hex_e6.hex_29.Def_HCLS_D3b
-- name    : HCLS_D3b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:52:39.042227+00:00
-- url     : https://prove2.me/theorems/e6296b54-369d-5647-82e3-bd9f198c9f51
-- title:
--   HCLS factory library, part 3b
-- statement:
--   Part 3b of the factory-loop library for the hard-core local sampler: the end-of-scan step (restart or pop of the frame) and the fresh-frame step (computing the node's residual data with the NODE subroutine and drawing the leading Bernoulli coin), with the potential updates.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_8f.hex_68.Def_HCLS_D2

set_option maxHeartbeats 1000000

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

section SampEnd
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (hκ : ∀ f, 0 ≤ κ f) (lb j : ℕ) (c₀ : Config) (hcur0 : ∀ f < j, frCur Δ c₀ f ≤ Δ + 1)
  (hO : OracleOK I.oracle Δ lb) (hP0 : ParamsOK Δ lam c₀) (node : Stmt)

def seL0 : List Instr := [.n2a 899 812, .nload 843 899]
def seL1 : List Instr := [.nconst 400 0, .nconst 401 1]

set_option maxHeartbeats 1000000 in
include hs hI hκ hcur0 hO hP0 in
theorem step_samp_end (c : Config) (hinv : Inv Δ lam I lb j c₀ c) (hjt : j < c.N 810)
    (h3 : c.N 813 = 3) (hsi : frD Δ c (c.N 810 - 1) ≤ c.N 814) (V : ℕ)
    (hV : fsz Δ * (c.N 810 + 1) + Δ + 4 ≤ V) (hVQ : Qmax Δ lam ≤ V) (hVc : VC Δ lam ≤ V)
    (Qb : ℕ) (hQb : Qmax Δ lam ≤ Qb) (hQb2 : QS Δ lam ≤ Qb)
    (Kw Kb : ℕ → ℕ) (hKw : 100 * Ch V ≤ Kw (c.N 810))
    (hKb : 100 * (Ch V + lb) ≤ Kb (c.N 810)) :
    StepOK Δ lam I κ Ψ lb j c₀ node Qb Kw Kb c := by
  unfold StepOK
  obtain ⟨hout, h800, -, h811, -, h850, h851, hst, htop⟩ := hinv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hFS⟩ := par_of hout hP0
  have h14 : c.N 14 = 1 := (par_of hout hP0).2.1
  have hFS8 := fsz_ge Δ
  obtain ⟨-, hokT, -, h3T, hcurT⟩ := htop hjt
  have hok := hokT (by omega)
  have hcurt := hcurT (by omega)
  obtain ⟨h814le, h815le⟩ := h3T h3
  have hfacts := FrOK_facts Δ lam I hs hI c (c.N 810 - 1) hok
  have hg := hfacts.2.1
  have hdΔ := hfacts.1
  have h814 : c.N 814 = frD Δ c (c.N 810 - 1) := le_antisymm h814le hsi
  set t := c.N 810 with htdef
  have hVt : t ≤ V := by nlinarith
  have hFt2 : fsz Δ * (t - 1) + fsz Δ ≤ fsz Δ * (t + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hNmd : c.Nm (fsz Δ * (t - 1)) = frD Δ c (t - 1) := rfl
  obtain ⟨b840, b812, bN, bL, bA, bNm, bLm, bAm, bres, bC⟩ :=
    base_facts I.oracle c V lb h14 (by omega) hVt (by rw [hFS]; nlinarith) (by omega)
  rw [← htdef] at b812
  set cb := fcBase.foldl (exec I.oracle (fun _ => false) noExt) ((Cond.njlt 800 810).after c)
    with hcb
  have hcb813 : cb.N 813 = 3 := by rw [bN 813 (by decide) (by decide)]; exact h3
  have hcb850 : cb.N 850 = 2 := by rw [bN 850 (by decide) (by decide)]; exact h850
  have hcb851 : cb.N 851 = 3 := by rw [bN 851 (by decide) (by decide)]; exact h851
  have hpk : ∀ x : Config, (pk2 x).N = x.N ∧ (pk2 x).L = x.L ∧ (pk2 x).A = x.A ∧
      (pk2 x).Nm = x.Nm ∧ (pk2 x).Lm = x.Lm ∧ (pk2 x).Am = x.Am ∧ (pk2 x).result = x.result :=
    pk2_regs
  set y₀ := seL0.foldl (exec I.oracle (fun _ => false) noExt) (pk2 cb) with hy₀
  have y843 : y₀.N 843 = frD Δ c (t - 1) := by
    rw [← hNmd]
    simp [hy₀, seL0, exec, Config.next, Config.charge, (hpk cb).1, (hpk cb).2.2.1,
      (hpk cb).2.2.2.1, b812, bNm, hFS]
  have yN : ∀ r, r ≠ 843 → y₀.N r = cb.N r := by
    intro r hr
    simp [hy₀, seL0, exec, Config.next, Config.charge, (hpk cb).1, hr]
  have y814 : y₀.N 814 = frD Δ c (t - 1) := by
    rw [yN 814 (by norm_num), bN 814 (by decide) (by decide), h814]
  have ymem : y₀.Lm = c.Lm ∧ y₀.Nm = c.Nm ∧ y₀.Am = c.Am ∧ y₀.L = c.L ∧ y₀.result = c.result := by
    simp [hy₀, seL0, exec, Config.next, Config.charge, (hpk cb).2, bLm, bNm, bAm, bL, bres]
  have hyF : (Cond.njlt 814 843).holds y₀ = false := by
    show decide (y₀.N 814 < y₀.N 843) = false
    simp [y814, y843]
  set u₀ := (Cond.njlt 814 843).after y₀ with hu₀
  set y₁ := seL1.foldl (exec I.oracle (fun _ => false) noExt) u₀ with hy₁
  set c₁ := jmpC (jmpC (jmpC (jmpC y₁))) with hc₁
  have hd : ∀ S0, DExec I.oracle noExt (.seq (fSeq fcBase) (ch4 S0 fcStage2Pre fcFairPre fcSampPre))
      ((Cond.njlt 800 810).after c) c₁ := fun S0 =>
    DExec.seq _ _ _ _ _ (fSeq_dexec _ (by simp [fcBase]) _)
      (ch4_3 cb hcb813 hcb850 hcb851 (DExec.seq _ _ _ _ _ (fSeq_dexec seL0 (by simp [seL0]) _)
        (DExec.iteF _ _ _ _ _ hyF (fSeq_dexec seL1 (by simp [seL1]) _))))
  have hpre : DExec I.oracle noExt (fcPre node) ((Cond.njlt 800 810).after c) c₁ := by
    rw [fcPre_eq]; exact hd _
  have hrf1 : RegFrame bsFac [] c c₁ :=
    rf_trans (rf_charge bsFac c _ _) (rf_dexec bsFac (by decide) (hd .skip))
  have c1N : ∀ r, r ≠ 400 → r ≠ 401 → c₁.N r = y₀.N r := by
    intro r h1 h2
    simp [hc₁, hy₁, hu₀, seL1, jmpC, exec, Config.next, Config.charge, Cond.after, h1, h2]
  have c1400 : c₁.N 400 = 0 := by
    simp [hc₁, hy₁, hu₀, seL1, jmpC, exec, Config.next, Config.charge, Cond.after]
  have c1401 : c₁.N 401 = 1 := by
    simp [hc₁, hy₁, hu₀, seL1, jmpC, exec, Config.next, Config.charge, Cond.after]
  have c1mem : c₁.Lm = c.Lm ∧ c₁.Nm = c.Nm ∧ c₁.Am = c.Am ∧ c₁.L = c.L := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [hc₁, hy₁, hu₀, seL1, jmpC, exec, Config.next, Config.charge, Cond.after, ymem]
  have c1C : CLe 15 V lb c c₁ := by
    have e1 := CLe_pk2 V lb cb (by omega) (by omega) (by omega)
    have e2 := CLe_fold (O := I.oracle) V lb seL0 (pk2 cb) (by
      simp [OpsAll, OpsLe, seL0, exec, Config.next, Config.charge, (hpk cb).1, (hpk cb).2.2.1,
        (hpk cb).2.2.2.1, b812, bNm, hFS]
      omega)
    have e3 := CLe_njlt V lb 814 843 y₀ (by rw [y814]; omega) (by rw [y843]; omega)
    have e4 := CLe_fold (O := I.oracle) V lb seL1 u₀ (by simp [OpsAll, OpsLe, seL1]; omega)
    have e5 := CLe_jmp V lb y₁
    have e6 := CLe_jmp V lb (jmpC y₁)
    have e7 := CLe_jmp V lb (jmpC (jmpC y₁))
    have e8 := CLe_jmp V lb (jmpC (jmpC (jmpC y₁)))
    exact CLe_trans (CLe_trans (CLe_trans (CLe_trans (CLe_trans (CLe_trans (CLe_trans
      (CLe_trans bC e1) e2) e3) e4) e5) e6) e7) e8
  have hlab1 : LabOK lb c₁ := by
    unfold LabOK; rw [c1mem.1, c1mem.2.2.2]; exact hout.2.2.2.2
  have hc1 : ∀ r, r / 100 ≠ 4 → r ≠ 843 → r ≠ 840 → r ≠ 812 → c₁.N r = c.N r := by
    intro r h0 a b e
    rw [c1N r (by omega) (by omega), yN r a, bN r b e]
  have hQS : 0 < QS Δ lam := by
    unfold QS; exact Nat.mul_pos (etaND_pos Δ lam hs).2 (by positivity)
  have hcurtop : frCur Δ c (t - 1) ≤ Δ + 1 := Nat.le_succ_of_le hcurt
  have hcurB := pop_cur Δ lam I hs hI lb j c₀ hcur0 c hout hst hjt hcurtop
  rw [← htdef] at hcurB
  set x := xs Δ lam c (t - 1) with hx0
  set z := zs Δ lam I c (t - 1) with hz0
  set d := frD Δ c (t - 1) with hd0
  set P := ∏ f ∈ Ico j (t - 1), cN Δ lam I c f with hPdef
  set Sg := ∑ f ∈ Ico j (t - 1), φN Δ lam κ Ψ c f with hSgdef
  refine ⟨c₁, hpre, by omega, by omega, by omega, ?_, ?_, hlab1,
    (if c.N 815 = 0 then (1 + sgn (c.N 811) * (P * samp d x z 0 0)) / 2
      else (1 + sgn (c.N 811) * P) / 2),
    (if c.N 815 = 0 then (1 + sgn (c.N 811) * (P * samp d x z 0 0)) / 2
      else (1 + sgn (c.N 811) * P) / 2),
    (if c.N 815 = 0 then Sg + (κ (t - 1) * itt d x 0 0 + mm d x 0 0 * Ψ (t - 1 + 1)) else Sg),
    (if c.N 815 = 0 then Sg + (κ (t - 1) * itt d x 0 0 + mm d x 0 0 * Ψ (t - 1 + 1)) else Sg),
    (c.N 815 = 0 → 1 ≤ d), (c.N 815 = 0 → 1 ≤ d), ?_, ?_⟩
  · have := c1C.1; have := Nat.mul_le_mul_right (Ch V) (show 15 ≤ 100 by norm_num); omega
  · have := c1C.2; have := Nat.mul_le_mul_right (Ch V + lb) (show 15 ≤ 100 by norm_num); omega
  · intro c' hb hlab'
    obtain ⟨eN, eLA, eLm, eNm, eAm, eres, e402⟩ := bern_facts hb
    have q : ∀ r, r / 100 ≠ 4 → r ≠ 843 → r ≠ 840 → r ≠ 812 → c'.N r = c.N r :=
      fun r h0 a b e => by rw [eN r h0, hc1 r h0 a b e]
    have q813 : c'.N 813 = 3 :=
      (q 813 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h3
    have q850 : c'.N 850 = 2 :=
      (q 850 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h850
    have q851 : c'.N 851 = 3 :=
      (q 851 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h851
    have q14 : c'.N 14 = 1 :=
      (q 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h14
    have q9 : c'.N 9 = fsz Δ :=
      (q 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans hFS
    have q810 : c'.N 810 = t := q 810 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have q800 : c'.N 800 = j :=
      (q 800 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h800
    have q811 : c'.N 811 = c.N 811 := q 811 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have q815 : c'.N 815 = c.N 815 := q 815 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have q814 : c'.N 814 = d :=
      (q 814 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans h814
    have q843 : c'.N 843 = d := by
      rw [eN 843 (by norm_num), c1N 843 (by norm_num) (by norm_num), y843]
    have q812 : c'.N 812 = fsz Δ * (t - 1) := by
      rw [eN 812 (by norm_num), c1N 812 (by norm_num) (by norm_num), yN 812 (by norm_num), b812,
        hFS]
    have qNm : c'.Nm = c.Nm := by rw [eNm, c1mem.2.1]
    have qLm : c'.Lm = c.Lm := by rw [eLm, c1mem.1]
    have qAm : c'.Am = c.Am := by rw [eAm, c1mem.2.2.1]
    have hrf' : RegFrame bsFac [] c c' := rf_trans hrf1 (rf_mono hb.1 (by decide))
    set u := (Cond.njlt 814 843).after (pk2 c') with hu
    set w := (Cond.njz 815).after u with hw
    have hF1 : (Cond.njlt 814 843).holds (pk2 c') = false := by
      show decide ((pk2 c').N 814 < (pk2 c').N 843) = false
      simp [(hpk c').1, q814, q843]
    have uN : ∀ r, u.N r = c'.N r := by
      intro r; simp [hu, Cond.after, Config.charge, (hpk c').1]
    have wN : ∀ r, w.N r = c'.N r := by
      intro r; simp [hw, hu, Cond.after, Config.charge, (hpk c').1]
    have wmem : w.Nm = c'.Nm ∧ w.Lm = c'.Lm ∧ w.Am = c'.Am ∧ w.L = c'.L ∧ w.A = c'.A ∧
        w.result = c'.result := by
      simp [hw, hu, Cond.after, Config.charge, (hpk c').2]
    have cW1 : CLe 3 V lb c' (pk2 c') := CLe_pk2 V lb c' (by omega) (by omega) (by omega)
    have cW2 : CLe 1 V lb (pk2 c') u :=
      CLe_njlt V lb 814 843 (pk2 c') (by rw [(hpk c').1, q814]; omega)
        (by rw [(hpk c').1, q843]; omega)
    have cW3 : CLe 1 V lb u w := CLe_njz V lb 815 u (by rw [uN]; omega)
    have cW : CLe 5 V lb c' w := CLe_trans (CLe_trans cW1 cW2) cW3
    have hKw' : 20 * Ch V ≤ Kw t := by
      have := Nat.mul_le_mul_right (Ch V) (show 20 ≤ 100 by norm_num); omega
    have hKb' : 20 * (Ch V + lb) ≤ Kb t := by
      have := Nat.mul_le_mul_right (Ch V + lb) (show 20 ≤ 100 by norm_num); omega
    rcases (show c.N 815 = 0 ∨ c.N 815 = 1 by omega) with h0 | h1
    ·
      set c'' := jmpC (jmpC (jmpC (jmpC
        (exec I.oracle (fun _ => false) noExt w (.nconst 814 0))))) with hc''
      have hT : (Cond.njz 815).holds u = true := by
        show decide (u.N 815 = 0) = true
        simp [uN, q815, h0]
      have hdex : DExec I.oracle noExt fcPost c' c'' := by
        rw [fcPost_eq]
        exact ch4_3 c' q813 q850 q851 (DExec.iteF _ _ _ _ _ hF1
          (DExec.iteT _ _ _ _ _ hT (DExec.ins _ _ (by simp))))
      have cN'' : ∀ r, r ≠ 814 → c''.N r = c'.N r := by
        intro r hr
        simp [hc'', jmpC, exec, Config.next, Config.charge, Function.update_apply, hr, wN]
      have c814 : c''.N 814 = 0 := by simp [hc'', jmpC, exec, Config.next, Config.charge]
      have cmem : c''.Nm = c'.Nm ∧ c''.Lm = c'.Lm ∧ c''.Am = c'.Am := by
        simp [hc'', jmpC, exec, Config.next, Config.charge, wmem]
      have hrf'' : RegFrame bsFac [] c c'' := rf_trans hrf' (rf_dexec bsFac (by decide) hdex)
      have hlab'' : LabOK lb c'' := LabOK_DExec hO hdex hlab'
      have hL : c''.Lm = c.Lm := by rw [cmem.2.1, qLm]
      have hNN : c''.Nm = c.Nm := by rw [cmem.1, qNm]
      have hout'' : Out Δ lb j c₀ c'' := out_of hout hrf'' (by
        intro a _; exact ⟨by rw [hL], by rw [hNN], by rw [cmem.2.2, qAm]⟩) hlab''
      have hF : FEq Δ c c'' (t - 1) := memeq_FEq Δ hL hNN _
      have t810 : c''.N 810 = t := by rw [cN'' 810 (by norm_num), q810]
      have t813 : c''.N 813 = 3 := by rw [cN'' 813 (by norm_num), q813]
      have t815 : c''.N 815 = 0 := by rw [cN'' 815 (by norm_num), q815, h0]
      have t811 : c''.N 811 = c.N 811 := by rw [cN'' 811 (by norm_num), q811]
      obtain ⟨r1, r2, r3⟩ := regs_abs Δ lam I κ Ψ lb j c₀ c c'' hst hjt hout'' hL hNN
        (by rw [cN'' 800 (by norm_num), q800]) (by rw [cN'' 850 (by norm_num), q850])
        (by rw [cN'' 851 (by norm_num), q851]) t810 (by rw [t811]; exact h811) (by omega)
        (topok_of Δ lam I c c'' hF t810 hok hcurt (Or.inr t813) (fun _ => by
          rw [c814, t815]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩))
      have wC : CLe 10 V lb c' c'' := by
        have e := exec_cost (O := I.oracle) (ω := fun _ => false) (ξ := noExt) V lb w
          (.nconst 814 0) (by simp only [OpsLe]; omega)
        have e' : CLe 1 V lb w (exec I.oracle (fun _ => false) noExt w (.nconst 814 0)) := by
          unfold CLe; omega
        exact CLe_trans (CLe_trans (CLe_trans (CLe_trans (CLe_trans cW e') (CLe_jmp V lb _))
          (CLe_jmp V lb _)) (CLe_jmp V lb _)) (CLe_jmp V lb _)
      have hcT : cT Δ lam I c'' (t - 1) = samp d x z 0 0 := by
        unfold cT; rw [t813, c814, t815]
        simp only [show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
          show (3 : ℕ) ≠ 2 by norm_num, if_false]
        rw [hF.2.2.1, hF.xs_eq, hF.zs_eq]
      have hφT : φT Δ lam κ Ψ c'' (t - 1) =
          κ (t - 1) * itt d x 0 0 + mm d x 0 0 * Ψ (t - 1 + 1) := by
        unfold φT; rw [t813, c814, t815]
        simp only [show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
          show (3 : ℕ) ≠ 2 by norm_num, if_false]
        rw [hF.2.2.1, hF.xs_eq]
      refine ⟨c'', hdex, r1, ?_, ?_, ?_, ?_, ?_⟩
      · have := wC.1; omega
      · have := wC.2; omega
      · rw [ite_self, if_pos h0]; unfold Jv; rw [r2, hcT, t811]
      · rw [ite_self, if_pos h0]; rw [r3, hφT]
      · rw [ite_self]; unfold Valid; rw [t810, t813, t815, hF.2.2.1]
        exact ⟨fun h _ => h hjt rfl rfl, fun h _ _ _ => h h0⟩
    ·
      have hF2 : (Cond.njz 815).holds u = false := by
        show decide (u.N 815 = 0) = false
        simp [uN, q815, h1]
      have pop_all : ∀ (k : ℕ) (c'' : Config),
          c'' = Nat.iterate jmpC k (fcPop.foldl (exec I.oracle (fun _ => false) noExt) w) →
          Inv Δ lam I lb j c₀ c'' ∧ Valid Δ j c'' ∧ Pi Δ lam I j c'' = P ∧
            Phi Δ lam κ Ψ j c'' = Sg ∧ c''.N 811 = c.N 811 ∧ CLe (9 + k) V lb w c'' := by
        intro k c'' hc''
        have w810 : w.N 810 = t := by rw [wN, q810]
        have w14 : w.N 14 = 1 := by rw [wN, q14]
        have w812 : w.N 812 = fsz Δ * (t - 1) := by rw [wN, q812]
        have w9 : w.N 9 = fsz Δ := by rw [wN, q9]
        have wm : w.Nm (w.N 812 - w.N 9 + 1) ≤ V := by
          rw [w812, w9, wmem.1, qNm]; omega
        obtain ⟨z810, z813, z815, z814, zN, zNm, zLm, zAm, zL, zres, zC⟩ :=
          pop_post I.oracle w V lb (by omega) w14 (by rw [w812]; omega) (by rw [w9]; omega) wm
            (by omega)
        set zz := fcPop.foldl (exec I.oracle (fun _ => false) noExt) w with hzz
        have it : ∀ k : ℕ, (Nat.iterate jmpC k zz).N = zz.N ∧ (Nat.iterate jmpC k zz).L = zz.L ∧
            (Nat.iterate jmpC k zz).A = zz.A ∧ (Nat.iterate jmpC k zz).Nm = zz.Nm ∧
            (Nat.iterate jmpC k zz).Lm = zz.Lm ∧ (Nat.iterate jmpC k zz).Am = zz.Am ∧
            (Nat.iterate jmpC k zz).result = zz.result ∧
            CLe k V lb zz (Nat.iterate jmpC k zz) := by
          intro k
          induction k with
          | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, CLe_refl V lb zz⟩
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := ih
            exact ⟨i1, i2, i3, i4, i5, i6, i7, CLe_trans i8 (CLe_jmp V lb (Nat.iterate jmpC k zz))⟩
        obtain ⟨iN, iL, iA, iNm, iLm, iAm, ires, iC⟩ := it k
        rw [← hc''] at iN iL iA iNm iLm iAm ires iC
        have zrf : RegFrame bsFac [] w zz :=
          rf_dexec bsFac (by decide) (fSeq_dexec fcPop (by simp [fcPop]) w)
        have wrf : RegFrame bsFac [] c' w :=
          ⟨fun i _ _ => wN i, fun i _ => by rw [wmem.2.2.2.1, wmem.2.2.2.2.1]; exact ⟨rfl, rfl⟩,
            wmem.2.2.2.2.2⟩
        have hrf'' : RegFrame bsFac [] c c'' := by
          refine rf_trans (rf_trans hrf' wrf) (rf_trans zrf ?_)
          exact ⟨fun i _ _ => by rw [iN], fun i _ => by rw [iL, iA]; exact ⟨rfl, rfl⟩, ires⟩
        have hlab'' : LabOK lb c'' := by
          unfold LabOK; rw [iL, iLm, zL, zLm, wmem.2.2.2.1, wmem.2.1]; exact hlab'
        have hout'' : Out Δ lb j c₀ c'' := out_of hout hrf'' (by
          intro a _; rw [iLm, iNm, iAm, zLm, zNm, zAm, wmem.2.1, wmem.1, wmem.2.2.1, qLm, qNm, qAm]
          exact ⟨rfl, rfl, rfl⟩) hlab''
        have hzN : ∀ r, r ≠ 810 → r ≠ 813 → r ≠ 815 → r ≠ 859 → r ≠ 844 → r ≠ 860 → r ≠ 861 →
            r ≠ 814 → c''.N r = c'.N r := by
          intro r a1 a2 a3 a4 a5 a6 a7 a8
          rw [iN, zN r a1 a2 a3 a4 a5 a6 a7 a8, wN r]
        have z811 : c''.N 811 = c.N 811 := by
          rw [hzN 811 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num), q811]
        obtain ⟨i1, i2, i3, i4⟩ := pop_abs Δ lam I hs hI κ Ψ lb j c₀ c c'' hst hjt hout''
          (by rw [iLm, zLm, wmem.2.1, qLm]) (by rw [iNm, zNm, wmem.1, qNm])
          (by rw [hzN 800 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num), q800])
          (by rw [hzN 850 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num), q850])
          (by rw [hzN 851 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num), q851])
          (by rw [iN, z810, w810])
          (by rw [iN, z813]) (by rw [iN, z815])
          (by rw [iN, z814, w812, w9, wmem.1, qNm, addr_pop]; rfl)
          (by rw [z811]; exact h811)
        exact ⟨i1, i2, i3, i4, z811, CLe_trans zC iC⟩
      obtain ⟨i1, i2, i3, i4, i5, iC⟩ := pop_all 5 _ rfl
      refine ⟨_, ?_, i1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [fcPost_eq]
        exact ch4_3 c' q813 q850 q851 (DExec.iteF _ _ _ _ _ hF1
          (DExec.iteF _ _ _ _ _ hF2 (fSeq_dexec fcPop (by simp [fcPop]) _)))
      · have := (CLe_trans cW iC).1; omega
      · have := (CLe_trans cW iC).2; omega
      · rw [ite_self, if_neg (by omega)]; unfold Jv; rw [i3, i5]
      · rw [ite_self, if_neg (by omega)]; exact i4
      · rw [ite_self]; exact iff_of_true i2 (fun h => absurd h (by omega))
  · intro hval
    have hd1 : c.N 815 = 0 → 1 ≤ d := fun h0 => hval hjt h3 h0
    refine ⟨fun h => absurd h (by omega), fun _ => hd1, ?_, ?_⟩
    · have hcT : cT Δ lam I c (t - 1) = samp d x z d (c.N 815) := by
        unfold cT; rw [h3, h814]
        simp only [show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
          show (3 : ℕ) ≠ 2 by norm_num, if_false]
        rfl
      unfold Jv; rw [Pi_top Δ lam I j c hjt, hcT, c1400, c1401]
      rcases (show c.N 815 = 0 ∨ c.N 815 = 1 by omega) with h0 | h1
      · rw [if_pos h0, h0, samp_restart hg (hd1 h0)]; push_cast; ring
      · rw [if_neg (by omega), h1, samp_end (d := d) (x := x) (z := z) d 1 one_ne_zero le_rfl]
        push_cast; ring
    · have hφT : φT Δ lam κ Ψ c (t - 1) =
          κ (t - 1) * itt d x d (c.N 815) + mm d x d (c.N 815) * Ψ (t - 1 + 1) := by
        unfold φT; rw [h3, h814]
        simp only [show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
          show (3 : ℕ) ≠ 2 by norm_num, if_false]
        rfl
      rw [Phi_top Δ lam κ Ψ j c hjt, hφT, c1400, c1401]
      rcases (show c.N 815 = 0 ∨ c.N 815 = 1 by omega) with h0 | h1
      · rw [if_pos h0, h0, itt_end, mm_end, itt_restart hg (hd1 h0), mm_restart hg (hd1 h0)]
        simp only [if_true]; push_cast
        try rw [show (∑ f ∈ Ico j (c.N 810 - 1), φN Δ lam κ Ψ c f) = Sg from rfl]
        linarith
      · rw [if_neg (by omega), h1, itt_end, mm_end]
        simp only [one_ne_zero, if_false]; push_cast
        try rw [show (∑ f ∈ Ico j (c.N 810 - 1), φN Δ lam κ Ψ c f) = Sg from rfl]
        linarith

end SampEnd

end FAC
end HCLS

end

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

theorem FC_params {Δ : ℕ} {lam : ℚ} {c c' : Config} (h : ∀ r, r < 16 → c'.N r = c.N r)
    (hp : ParamsOK Δ lam c) : ParamsOK Δ lam c' := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h _ (by decide)]; exact p0
  · rw [h _ (by decide)]; exact p1
  · rw [h _ (by decide)]; exact p2
  · rw [h _ (by decide)]; exact p3
  · rw [h _ (by decide)]; exact p4
  · rw [h _ (by decide)]; exact p5
  · rw [h _ (by decide)]; exact p6
  · rw [h _ (by decide)]; exact p7
  · rw [h _ (by decide)]; exact p8
  · rw [h _ (by decide)]; exact p9
  · rw [h _ (by decide)]; exact p10
  · rw [h _ (by decide)]; exact p11

theorem FC_hab (T1 T2 Q : ℕ) (h12 : T1 ≤ T2) (h2Q : T2 ≤ Q) (hQ : 0 < Q) :
    (1 - (T1 : ℝ) / Q) * (((T2 - T1 : ℕ) : ℝ) / ((Q - T1 : ℕ) : ℝ)) = ((T2 - T1 : ℕ) : ℝ) / Q := by
  rcases Nat.eq_or_lt_of_le (h12.trans h2Q) with h | h
  · have : T2 - T1 = 0 := by omega
    rw [this]; simp
  · have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hlt : (T1 : ℝ) < Q := by exact_mod_cast h
    have hd : ((Q - T1 : ℕ) : ℝ) = (Q : ℝ) - T1 := by
      rw [Nat.cast_sub (by omega : T1 ≤ Q)]
    have hd0 : (Q : ℝ) - T1 ≠ 0 := by linarith
    rw [hd, one_sub_div hQ'.ne']
    field_simp

section Pre
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (lb j : ℕ) (c₀ : Config) (hcur0 : ∀ f < j, frCur Δ c₀ f ≤ Δ + 1)
  (hO : OracleOK I.oracle Δ lb) (hP0 : ParamsOK Δ lam c₀) (node : Stmt)

include hs hI hcur0 hO hP0 in
theorem FC_pre (hn : NodeSpec node) (c : Config) (hinv : Inv Δ lam I lb j c₀ c)
    (hjt : j < c.N 810) (h0 : c.N 813 = 0) (V : ℕ) (hV : fsz Δ * (c.N 810 + 1) + Δ + 4 ≤ V)
    (hVQ : Qmax Δ lam ≤ V) :
    ∃ c₁ : Config, DExec I.oracle noExt (fcPre node) ((Cond.njlt 800 810).after c) c₁ ∧
      LabOK lb c₁ ∧ Out Δ lb j c₀ c₁ ∧
      (∀ r, (r / 100 = 8 ∨ r < 16) → r ≠ 830 → r ≠ 831 → r ≠ 832 → r ≠ 833 → r ≠ 840 →
        r ≠ 812 → c₁.N r = c.N r) ∧
      c₁.N 812 = fsz Δ * (c.N 810 - 1) ∧
      (c₁.N 830, c₁.N 831, c₁.N 832, c₁.N 833) = locO Δ lam I (ctxOf Δ c (c.N 810 - 1))
        (frV Δ c (c.N 810 - 1)) (frOwn Δ c (c.N 810 - 1)) ∧
      c₁.N 400 = c₁.N 831 ∧ c₁.N 401 = c₁.N 833 ∧ frCur Δ c₁ (c.N 810 - 1) = 0 ∧
      frV Δ c₁ (c.N 810 - 1) = frV Δ c (c.N 810 - 1) ∧
      frOwn Δ c₁ (c.N 810 - 1) = frOwn Δ c (c.N 810 - 1) ∧
      (∀ f, j ≤ f → f < c.N 810 - 1 → FEq Δ c c₁ f) ∧
      ctxOf Δ c₁ (c.N 810 - 1) = ctxOf Δ c (c.N 810 - 1) ∧
      FrOK Δ lam I c₁ (c.N 810 - 1) ∧ StackOK Δ lam I j c₁ ∧
      frD Δ c₁ (c.N 810 - 1) =
        (usO Δ I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))).length ∧
      xs Δ lam c₁ (c.N 810 - 1) =
        xC Δ lam (rsO Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))) ∧
      zs Δ lam I c₁ (c.N 810 - 1) = zC Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))
        (usO Δ I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1)))
        (rsO Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))) ∧
      c₁.word ≤ c.word + (11 * Ch V + nodeK node Δ lam * c.N 810 ^ 2) ∧
      c₁.bit ≤ c.bit + (11 * (Ch V + lb) + nodeK node Δ lam * (lb + 1) * c.N 810 ^ 2) := by
  have hinv0 := hinv
  obtain ⟨hout, h800, -, h811, -, h850, h851, hst, htop⟩ := hinv
  have hpar := par_of hout hP0
  have h14 : c.N 14 = 1 := hpar.2.1
  have hFS : c.N 9 = fsz Δ := hpar.2.2.2.2.2.2.2.2.2.2.2
  have hFS8 := fsz_ge Δ
  have hfresh := (htop hjt).1 h0
  obtain ⟨-, -, hownR, -, -, -, hQ0, h12, h2Q, hsg, hQm, -⟩ :=
    node_facts Δ lam I hs hI _ _ _ hfresh.1
  have hVt : c.N 810 ≤ V := by nlinarith
  have hFt : fsz Δ * (c.N 810 - 1) + fsz Δ ≤ fsz Δ * (c.N 810 + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨b840, b812, bN, bL, bA, bNm, bLm, bAm, bres, bC⟩ :=
    base_facts I.oracle c V lb h14 (by omega) hVt (by rw [hFS]; nlinarith) (by omega)
  set cb := fcBase.foldl (exec I.oracle (fun _ => false) noExt) ((Cond.njlt 800 810).after c)
    with hcb
  have hcb813 : cb.N 813 = 0 := by rw [bN 813 (by decide) (by decide)]; exact h0
  set cn := exec I.oracle (fun _ => false) noExt ((Cond.njz 813).after cb) (.ncopy 500 840)
    with hcn
  have cnN : ∀ r, r ≠ 500 → r ≠ 840 → r ≠ 812 → cn.N r = c.N r := by
    intro r a b d
    rw [← bN r b d]
    simp [hcn, exec, Config.next, Config.charge, Cond.after, Function.update_apply, a]
  have cn500 : cn.N (blk bNode 0) = c.N 810 - 1 := by
    show cn.N 500 = c.N 810 - 1
    simp [hcn, exec, Config.next, Config.charge, Cond.after, b840]
  have cn812 : cn.N 812 = fsz Δ * (c.N 810 - 1) := by
    simp [hcn, exec, Config.next, Config.charge, Cond.after, b812, hFS]
  have cnmem : cn.Lm = c.Lm ∧ cn.Nm = c.Nm ∧ cn.Am = c.Am ∧ cn.L = c.L := by
    simp [hcn, exec, Config.next, Config.charge, Cond.after, bLm, bNm, bAm, bL]
  have cnC : CLe 5 V lb c cn := by
    have e := exec_cost (O := I.oracle) (ω := fun _ => false) (ξ := noExt) V lb
      ((Cond.njz 813).after cb) (.ncopy 500 840)
      (by simp only [OpsLe, Cond.after, Config.charge]; omega)
    have e' : CLe 1 V lb ((Cond.njz 813).after cb) cn := by unfold CLe; rw [hcn]; omega
    exact CLe_trans (CLe_trans bC (CLe_pk0 V lb cb (by omega))) e'
  have hlabn : LabOK lb cn := by
    unfold LabOK; rw [cnmem.2.2.2, cnmem.1]; exact hout.2.2.2.2
  have hparn : ParamsOK Δ lam cn := FC_params (fun r hr => cnN r (by omega) (by omega) (by omega)) hpar
  have hFn : FEq Δ c cn (c.N 810 - 1) := memeq_FEq Δ cnmem.1 cnmem.2.1 _

  have hK := Classical.choose_spec (hn.2 Δ lam hs)
  rw [← nodeK_spec node Δ lam hn hs] at hK
  have hK' := hK I.oracle lb cn hO hlabn hparn
  rw [cn500] at hK'
  dsimp only at hK'
  rw [hFn.1, hFn.2.1, hFn.2.2.2.2.1, hFn.2.2.2.2.2.1] at hK'
  obtain ⟨c₂, hd2, hrf2, hmb2, hv2, hus2, hrs2, hss2, hcur2, hoff2, -, hloc2, hcost2⟩ :=
    hK' (fun j' hj' => by
      unfold frCur; rw [cnmem.2.1]
      exact curB Δ lam I hs hI lb j c₀ hcur0 c hout hst j' (by omega)) hownR hfresh.2
  obtain ⟨hcw, hcbt⟩ := hcost2
  have ht1 : c.N 810 - 1 + 1 = c.N 810 := by omega
  rw [ht1] at hcw hcbt
  have hloc : (c₂.N 501, c₂.N 502, c₂.N 503, c₂.N 504) = locO Δ lam I (ctxOf Δ c (c.N 810 - 1))
      (frV Δ c (c.N 810 - 1)) (frOwn Δ c (c.N 810 - 1)) := by
    rw [hfresh.2] at hloc2; exact hloc2
  obtain ⟨e0, e1, e2, e3⟩ : c₂.N 501 = (locO Δ lam I (ctxOf Δ c (c.N 810 - 1))
      (frV Δ c (c.N 810 - 1)) (frOwn Δ c (c.N 810 - 1))).1 ∧
      c₂.N 502 = (locO Δ lam I (ctxOf Δ c (c.N 810 - 1))
      (frV Δ c (c.N 810 - 1)) (frOwn Δ c (c.N 810 - 1))).2.1 ∧
      c₂.N 503 = (locO Δ lam I (ctxOf Δ c (c.N 810 - 1))
      (frV Δ c (c.N 810 - 1)) (frOwn Δ c (c.N 810 - 1))).2.2.1 ∧
      c₂.N 504 = (locO Δ lam I (ctxOf Δ c (c.N 810 - 1))
      (frV Δ c (c.N 810 - 1)) (frOwn Δ c (c.N 810 - 1))).2.2.2 := by
    rw [← hloc]; exact ⟨rfl, rfl, rfl, rfl⟩

  set c₁ := fcNodeOut.foldl (exec I.oracle (fun _ => false) noExt) c₂ with hc₁
  have c1N : ∀ r, r ≠ 830 → r ≠ 831 → r ≠ 832 → r ≠ 833 → r ≠ 400 → r ≠ 401 →
      c₁.N r = c₂.N r := by
    intro r a1 a2 a3 a4 a5 a6
    simp [hc₁, fcNodeOut, exec, Config.next, Config.charge, Function.update_apply, a1, a2, a3, a4,
      a5, a6]
  have c1o : c₁.N 830 = c₂.N 501 ∧ c₁.N 831 = c₂.N 502 ∧ c₁.N 832 = c₂.N 503 ∧
      c₁.N 833 = c₂.N 504 ∧ c₁.N 400 = c₂.N 502 ∧ c₁.N 401 = c₂.N 504 := by
    simp [hc₁, fcNodeOut, exec, Config.next, Config.charge, Function.update_apply]
  have c1mem : c₁.Lm = c₂.Lm ∧ c₁.Nm = c₂.Nm ∧ c₁.Am = c₂.Am ∧ c₁.L = c₂.L := by
    simp [hc₁, fcNodeOut, exec, Config.next, Config.charge]
  have c1C : CLe 6 V lb c₂ c₁ := CLe_fold V lb fcNodeOut c₂ (by
    simp [OpsAll, OpsLe, fcNodeOut, exec, Config.next, Config.charge, Function.update_apply]
    omega)
  have hpre : DExec I.oracle noExt (fcPre node) ((Cond.njlt 800 810).after c) c₁ := by
    rw [fcPre_eq]
    exact DExec.seq _ _ _ _ _ (fSeq_dexec _ (by simp [fcBase]) _)
      (ch4_0 cb hcb813 (DExec.seq _ _ _ _ _ (DExec.ins _ _ (by simp))
        (DExec.seq _ _ _ _ _ hd2 (fSeq_dexec fcNodeOut (by simp [fcNodeOut]) _))))
  have hrf1 : RegFrame bsFac [] c c₁ := by
    have r1 : RegFrame bsFac [] c cb :=
      rf_trans (rf_charge bsFac c _ _) (rf_dexec bsFac (by decide)
        (fSeq_dexec (O := I.oracle) (ξ := noExt) fcBase (by simp [fcBase]) _))
    have r2 : RegFrame bsFac [] cb cn :=
      rf_trans (rf_charge bsFac cb _ _) (rf_exec bsFac (.ncopy 500 840) (by decide) _)
    have r3 : RegFrame bsFac [] cn c₂ := rf_mono hrf2 (by decide)
    have r4 : RegFrame bsFac [] c₂ c₁ := rf_dexec bsFac (by decide)
      (fSeq_dexec (O := I.oracle) (ξ := noExt) fcNodeOut (by simp [fcNodeOut]) _)
    exact rf_trans (rf_trans (rf_trans r1 r2) r3) r4
  have hmb1 : MemBelow (fb Δ (c.N 810 - 1)) c c₁ := by
    intro a ha
    obtain ⟨x1, x2, x3⟩ := hmb2 a ha
    rw [c1mem.1, c1mem.2.1, c1mem.2.2.1, x1, x2, x3, cnmem.1, cnmem.2.1, cnmem.2.2.1]
    exact ⟨rfl, rfl, rfl⟩
  have hlab1 : LabOK lb c₁ := by
    have hlab2 := LabOK_DExec hO hd2 hlabn
    unfold LabOK at hlab2 ⊢; rw [c1mem.2.2.2, c1mem.1]; exact hlab2
  have hout1 : Out Δ lb j c₀ c₁ :=
    out_of hout hrf1 (memBelow_mono hmb1 (fb_mono (by omega))) hlab1
  have hcq : ∀ r, (r / 100 = 8 ∨ r < 16) → r ≠ 830 → r ≠ 831 → r ≠ 832 → r ≠ 833 → r ≠ 840 →
      r ≠ 812 → c₁.N r = c.N r := by
    intro r hr a1 a2 a3 a4 a5 a6
    rw [c1N r a1 a2 a3 a4 (by omega) (by omega),
      hrf2.1 r (by simp [bsNode, bNode, bUnf, bResid, bMemb, bSqrt]; omega) (by simp),
      cnN r (by omega) a5 a6]
  have c1812 : c₁.N 812 = fsz Δ * (c.N 810 - 1) := by
    rw [c1N 812 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hrf2.1 812 (by simp [bsNode, bNode, bUnf, bResid, bMemb, bSqrt]) (by simp),
      cn812]
  have hF21 : FEq Δ c₂ c₁ (c.N 810 - 1) := memeq_FEq Δ c1mem.1 c1mem.2.1 _
  have h810 : c₁.N 810 = c.N 810 :=
    hcq 810 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hV1 : frV Δ c₁ (c.N 810 - 1) = frV Δ c (c.N 810 - 1) := by rw [hF21.2.1, hv2]
  have hOwn1 : frOwn Δ c₁ (c.N 810 - 1) = frOwn Δ c (c.N 810 - 1) := by
    rw [hF21.2.2.2.2.1]
    show c₂.Nm (fb Δ (c.N 810 - 1) + 4) = c.Nm (fb Δ (c.N 810 - 1) + 4)
    rw [hoff2 4 (by norm_num) (by norm_num), cnmem.2.1]
  have hUs : frUs Δ c₁ (c.N 810 - 1) =
      usO Δ I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1)) := by
    rw [hF21.2.2.2.2.2.2.1, hus2]; try rfl
  have hRs : frRs Δ c₁ (c.N 810 - 1) =
      rsO Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1)) := by
    rw [hF21.2.2.2.2.2.2.2.1, hrs2]; try rfl
  have hSs : frSs Δ c₁ (c.N 810 - 1) =
      (rsO Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))).map (scaleS (kP Δ lam)) := by
    rw [hF21.2.2.2.2.2.2.2.2, hss2]; try rfl
  obtain ⟨na1, na2, na3, na4, na5, na6, na7⟩ := node_abs Δ lam I hs hI lb j c₀ hcur0 c c₁ hinv0
    hjt hmb1 h810 hV1 hOwn1 hUs hRs hSs hfresh
  refine ⟨c₁, hpre, hlab1, hout1, hcq, c1812, ?_, ?_, ?_, ?_, hV1, hOwn1, na1, na2, na3, na4, na5,
    na6, na7, ?_, ?_⟩
  · rw [c1o.1, c1o.2.1, c1o.2.2.1, c1o.2.2.2.1]; exact hloc
  · rw [c1o.2.2.2.2.1, c1o.2.1]
  · rw [c1o.2.2.2.2.2, c1o.2.2.2.1]
  · rw [hF21.2.2.2.1, hcur2]
  · have := cnC.1; have := c1C.1; omega
  · have := cnC.2; have := c1C.2; omega

end Pre

section Post
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (lb j : ℕ) (c₀ : Config) (hcur0 : ∀ f < j, frCur Δ c₀ f ≤ Δ + 1)
  (hO : OracleOK I.oracle Δ lb)

include hs hI hcur0 in

theorem FC_popw (x w : Config) (t : ℕ) (ht : x.N 810 = t) (hst : StackOK Δ lam I j x)
    (hout : Out Δ lb j c₀ x) (hjt : j < t) (h800 : x.N 800 = j) (h850 : x.N 850 = 2)
    (h851 : x.N 851 = 3) (h14 : x.N 14 = 1) (h9 : x.N 9 = fsz Δ)
    (h812 : x.N 812 = fsz Δ * (t - 1)) (hcur : frCur Δ x (t - 1) = 0)
    (V : ℕ) (hV : fsz Δ * (t + 1) + Δ + 4 ≤ V)
    (wN : ∀ r, r / 100 ≠ 4 → r ≠ 811 → w.N r = x.N r) (wNm : w.Nm = x.Nm) (wLm : w.Lm = x.Lm)
    (wAm : w.Am = x.Am) (w811 : w.N 811 ≤ 1) (wrf : RegFrame bsFac [] x w) (wlab : LabOK lb w)
    (c'' : Config) (hc'' : c'' = jmpC (fcPop.foldl (exec I.oracle (fun _ => false) noExt) w)) :
    Inv Δ lam I lb j c₀ c'' ∧ Valid Δ j c'' ∧
      Pi Δ lam I j c'' = ∏ f ∈ Ico j (t - 1), cN Δ lam I x f ∧
      Phi Δ lam κ Ψ j c'' = ∑ f ∈ Ico j (t - 1), φN Δ lam κ Ψ x f ∧ c''.N 811 = w.N 811 ∧
      CLe 10 V lb w c'' := by
  have hFS8 := fsz_ge Δ
  have w810 : w.N 810 = t := by rw [wN 810 (by norm_num) (by norm_num), ht]
  have w14 : w.N 14 = 1 := by rw [wN 14 (by norm_num) (by norm_num), h14]
  have w812 : w.N 812 = fsz Δ * (t - 1) := by rw [wN 812 (by norm_num) (by norm_num), h812]
  have w9 : w.N 9 = fsz Δ := by rw [wN 9 (by norm_num) (by norm_num), h9]
  have hcB := pop_cur Δ lam I hs hI lb j c₀ hcur0 x hout hst (by omega) (by rw [ht, hcur]; omega)
  rw [ht] at hcB
  have hFt : fsz Δ * (t - 1) + fsz Δ ≤ fsz Δ * (t + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hVt : t ≤ V := by nlinarith
  have wm : w.Nm (w.N 812 - w.N 9 + 1) ≤ V := by
    rw [w812, w9, wNm]; omega
  obtain ⟨z810, z813, z815, z814, zN, zNm, zLm, zAm, zL, zres, zC⟩ :=
    pop_post I.oracle w V lb (by omega) w14 (by rw [w812]; omega) (by rw [w9]; omega) wm (by omega)
  set z := fcPop.foldl (exec I.oracle (fun _ => false) noExt) w with hz
  subst hc''
  have zrf : RegFrame bsFac [] w z :=
    rf_dexec bsFac (by decide) (fSeq_dexec (O := I.oracle) (ξ := noExt) fcPop (by simp [fcPop]) w)
  have hrf'' : RegFrame bsFac [] x (jmpC z) := rf_trans wrf (rf_trans zrf (rf_charge bsFac z 1 1))
  have hlab'' : LabOK lb (jmpC z) := by
    show (∀ i, Nat.size (z.L i) ≤ lb) ∧ ∀ a, Nat.size (z.Lm a) ≤ lb
    rw [zL, zLm]; exact wlab
  have hout'' : Out Δ lb j c₀ (jmpC z) := out_of hout hrf'' (by
    intro a _
    show z.Lm a = x.Lm a ∧ z.Nm a = x.Nm a ∧ z.Am a = x.Am a
    rw [zLm, zNm, zAm, wLm, wNm, wAm]; exact ⟨rfl, rfl, rfl⟩) hlab''
  have hzq : ∀ r, (r = 800 ∨ r = 850 ∨ r = 851) → (jmpC z).N r = x.N r := by
    intro r hr
    show z.N r = x.N r
    rw [zN r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), wN r (by omega) (by omega)]
  have z811 : (jmpC z).N 811 = w.N 811 := by
    show z.N 811 = w.N 811
    rw [zN 811 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨i1, i2, i3, i4⟩ := pop_abs Δ lam I hs hI κ Ψ lb j c₀ x (jmpC z) hst (by omega) hout''
    (show z.Lm = x.Lm by rw [zLm, wLm]) (show z.Nm = x.Nm by rw [zNm, wNm])
    (by rw [hzq 800 (by norm_num)]; exact h800) (by rw [hzq 850 (by norm_num)]; exact h850)
    (by rw [hzq 851 (by norm_num)]; exact h851) (by show z.N 810 = _; rw [z810, w810, ht])
    z813 z815
    (by
      show z.N 814 = _
      rw [z814, w812, w9, wNm, ht, addr_pop]
      try rfl)
    (by rw [z811]; exact w811)
  rw [ht] at i3 i4
  exact ⟨i1, i2, i3, i4, z811, CLe_trans zC (CLe_jmp V lb z)⟩

include hs hI hcur0 in

theorem FC_post1 (x c' : Config) (t : ℕ) (ht : x.N 810 = t) (hst : StackOK Δ lam I j x)
    (hout : Out Δ lb j c₀ x) (hjt : j < t) (h800 : x.N 800 = j) (h850 : x.N 850 = 2)
    (h851 : x.N 851 = 3) (h14 : x.N 14 = 1) (h9 : x.N 9 = fsz Δ)
    (h812 : x.N 812 = fsz Δ * (t - 1)) (hcur : frCur Δ x (t - 1) = 0) (h811 : x.N 811 ≤ 1)
    (h813 : x.N 813 = 0) (hsg : x.N 830 ≤ 1)
    (V : ℕ) (hV : fsz Δ * (t + 1) + Δ + 4 ≤ V)
    (hb : BernP x c') (hlab : LabOK lb c') (h402 : c'.N 402 = 1) :
    ∃ c'', DExec I.oracle noExt fcPost c' c'' ∧ Inv Δ lam I lb j c₀ c'' ∧ Valid Δ j c'' ∧
      Pi Δ lam I j c'' = ∏ f ∈ Ico j (t - 1), cN Δ lam I x f ∧
      Phi Δ lam κ Ψ j c'' = ∑ f ∈ Ico j (t - 1), φN Δ lam κ Ψ x f ∧
      sgn (c''.N 811) = sgn (x.N 811) * (if x.N 830 = 1 then 1 else -1) ∧ CLe 14 V lb c' c'' := by
  obtain ⟨eN, eLA, eLm, eNm, eAm, eres, e402⟩ := bern_facts hb
  have hrfb : RegFrame bsFac [] x c' := rf_mono hb.1 (by decide)
  have c813 : c'.N 813 = 0 := by rw [eN 813 (by norm_num)]; exact h813
  have c830 : c'.N 830 = x.N 830 := eN 830 (by norm_num)
  have c811 : c'.N 811 = x.N 811 := eN 811 (by norm_num)
  have c14 : c'.N 14 = 1 := by rw [eN 14 (by norm_num)]; exact h14
  have hFS8 := fsz_ge Δ
  have hVt : t ≤ V := by nlinarith
  set y0 := (Cond.njz 402).after ((Cond.njz 813).after c') with hy0
  set y1 := (Cond.njz 830).after y0 with hy1
  have y1N : y1.N = c'.N := rfl
  have y1m : y1.Nm = c'.Nm ∧ y1.Lm = c'.Lm ∧ y1.Am = c'.Am ∧ y1.L = c'.L ∧ y1.A = c'.A ∧
      y1.result = c'.result := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have cP : CLe 3 V lb c' y1 :=
    CLe_trans (CLe_trans (CLe_njz V lb 813 c' (by omega))
      (CLe_njz V lb 402 _ (by show c'.N 402 ≤ V; omega)))
      (CLe_njz V lb 830 _ (by show c'.N 830 ≤ V; omega))

  have tail : ∀ w : Config, (∀ r, r ≠ 811 → w.N r = c'.N r) → w.Nm = c'.Nm → w.Lm = c'.Lm →
      w.Am = c'.Am → w.L = c'.L → w.A = c'.A → w.result = c'.result → w.N 811 ≤ 1 →
      ∀ c'', c'' = jmpC (fcPop.foldl (exec I.oracle (fun _ => false) noExt) w) →
      Inv Δ lam I lb j c₀ c'' ∧ Valid Δ j c'' ∧
        Pi Δ lam I j c'' = ∏ f ∈ Ico j (t - 1), cN Δ lam I x f ∧
        Phi Δ lam κ Ψ j c'' = ∑ f ∈ Ico j (t - 1), φN Δ lam κ Ψ x f ∧ c''.N 811 = w.N 811 ∧
        CLe 10 V lb w c'' := by
    intro w wN wNm wLm wAm wL wA wres w811 c'' hc''
    have wrf : RegFrame bsFac [] c' w :=
      ⟨fun i hi _ => wN i (by rintro rfl; exact hi (by decide)),
        fun i _ => by rw [wL, wA]; exact ⟨rfl, rfl⟩, wres⟩
    have wlab : LabOK lb w := by unfold LabOK; rw [wL, wLm]; exact hlab
    exact FC_popw Δ lam I hs hI κ Ψ lb j c₀ hcur0 x w t ht hst hout hjt h800 h850 h851 h14 h9 h812
      hcur V hV (fun r a b => by rw [wN r b, eN r a]) (by rw [wNm, eNm]) (by rw [wLm, eLm])
      (by rw [wAm, eAm]) w811 (rf_trans hrfb wrf) wlab c'' hc''
  rcases (show x.N 830 = 0 ∨ x.N 830 = 1 by omega) with hs0 | hs1
  · set w := exec I.oracle (fun _ => false) noExt y1 (.sub 811 14 811) with hw
    have wN : ∀ r, r ≠ 811 → w.N r = c'.N r := by
      intro r hr
      simp [hw, exec, Config.next, Config.charge, Function.update_apply, hr, y1N]
    have w811 : w.N 811 = 1 - x.N 811 := by
      simp [hw, exec, Config.next, Config.charge, y1N, c14, c811]
    have wm : w.Nm = c'.Nm ∧ w.Lm = c'.Lm ∧ w.Am = c'.Am ∧ w.L = c'.L ∧ w.A = c'.A ∧
        w.result = c'.result := by
      simp [hw, exec, Config.next, Config.charge, y1m]
    obtain ⟨i1, i2, i3, i4, i5, iC⟩ := tail w wN wm.1 wm.2.1 wm.2.2.1 wm.2.2.2.1 wm.2.2.2.2.1
      wm.2.2.2.2.2 (by rw [w811]; omega) _ rfl
    have wC : CLe 1 V lb y1 w := by
      have e := exec_cost (O := I.oracle) (ω := fun _ => false) (ξ := noExt) V lb y1
        (.sub 811 14 811) (by simp only [OpsLe, y1N, c811, c14]; omega)
      unfold CLe; rw [hw]; omega
    refine ⟨_, ?_, i1, i2, i3, i4, ?_, ?_⟩
    · rw [fcPost_eq]
      exact ch4_0 c' c813 (DExec.iteF _ _ _ _ _
        (by simp [Cond.holds, Cond.after, Config.charge, h402])
        (DExec.seq _ _ _ _ _ (DExec.iteT _ _ _ _ _
          (by simp [hy0, Cond.holds, Cond.after, Config.charge, c830, hs0])
          (DExec.ins _ _ (by simp)))
          (fSeq_dexec fcPop (by simp [fcPop]) _)))
    · rw [i5, w811, sgn_flip _ h811, if_neg (by omega)]; ring
    · exact CLe_trans (CLe_trans cP wC) iC
  · set w := jmpC y1 with hw
    have wN : w.N = c'.N := by simp [hw, jmpC, Config.charge, y1N]
    have wm : w.Nm = c'.Nm ∧ w.Lm = c'.Lm ∧ w.Am = c'.Am ∧ w.L = c'.L ∧ w.A = c'.A ∧
        w.result = c'.result := by
      simp [hw, jmpC, Config.charge, y1m]
    obtain ⟨i1, i2, i3, i4, i5, iC⟩ := tail w (fun r _ => by rw [wN]) wm.1 wm.2.1 wm.2.2.1
      wm.2.2.2.1 wm.2.2.2.2.1 wm.2.2.2.2.2 (by rw [wN]; omega) _ rfl
    refine ⟨_, ?_, i1, i2, i3, i4, ?_, ?_⟩
    · rw [fcPost_eq]
      exact ch4_0 c' c813 (DExec.iteF _ _ _ _ _
        (by simp [Cond.holds, Cond.after, Config.charge, h402])
        (DExec.seq _ _ _ _ _ (DExec.iteF _ _ _ _ _
          (by simp [hy0, Cond.holds, Cond.after, Config.charge, c830, hs1])
          (DExec.skip _))
          (fSeq_dexec fcPop (by simp [fcPop]) _)))
    · rw [i5, wN, c811, if_pos hs1]; ring
    · exact CLe_trans (CLe_trans cP (CLe_jmp V lb y1)) iC

include hO in

theorem FC_post0 (x c' : Config) (t : ℕ) (ht : x.N 810 = t) (hst : StackOK Δ lam I j x)
    (hout : Out Δ lb j c₀ x) (hjt : j < t) (h800 : x.N 800 = j) (h850 : x.N 850 = 2)
    (h851 : x.N 851 = 3) (h811 : x.N 811 ≤ 1) (h813 : x.N 813 = 0)
    (hok : FrOK Δ lam I x (t - 1)) (hcur : frCur Δ x (t - 1) = 0)
    (hloc : (x.N 830, x.N 831, x.N 832, x.N 833) =
      locO Δ lam I (ctxOf Δ x (t - 1)) (frV Δ x (t - 1)) (frOwn Δ x (t - 1)))
    (V : ℕ) (hV : 1 ≤ V) (hb : BernP x c') (hlab : LabOK lb c') (h402 : c'.N 402 = 0) :
    ∃ c'', DExec I.oracle noExt fcPost c' c'' ∧ Inv Δ lam I lb j c₀ c'' ∧ Valid Δ j c'' ∧
      c''.N 811 = x.N 811 ∧
      Pi Δ lam I j c'' = (∏ f ∈ Ico j (t - 1), cN Δ lam I x f) *
        (wT x * samp (frD Δ x (t - 1)) (xs Δ lam x (t - 1)) (zs Δ lam I x (t - 1)) 0 0) ∧
      Phi Δ lam κ Ψ j c'' = ∑ f ∈ Ico j (t - 1), φN Δ lam κ Ψ x f +
        (2 * κ (t - 1) + wT x * (κ (t - 1) * it00 (frD Δ x (t - 1)) (xs Δ lam x (t - 1)) +
          m00 (frD Δ x (t - 1)) (xs Δ lam x (t - 1)) * Ψ (t - 1 + 1))) ∧
      CLe 3 V lb c' c'' := by
  obtain ⟨eN, eLA, eLm, eNm, eAm, eres, e402⟩ := bern_facts hb
  have c813 : c'.N 813 = 0 := by rw [eN 813 (by norm_num)]; exact h813
  set y0 := (Cond.njz 402).after ((Cond.njz 813).after c') with hy0
  set c'' := exec I.oracle (fun _ => false) noExt y0 (.nconst 813 1) with hc''
  have hdex : DExec I.oracle noExt fcPost c' c'' := by
    rw [fcPost_eq]
    exact ch4_0 c' c813 (DExec.iteT _ _ _ _ _
      (by simp [Cond.holds, Cond.after, Config.charge, h402]) (DExec.ins _ _ (by simp)))
  have y0N : y0.N = c'.N := rfl
  have cN'' : ∀ r, r ≠ 813 → c''.N r = c'.N r := by
    intro r hr
    simp [hc'', exec, Config.next, Config.charge, Function.update_apply, hr, y0N]
  have c813' : c''.N 813 = 1 := by simp [hc'', exec, Config.next, Config.charge]
  have cmem : c''.Nm = c'.Nm ∧ c''.Lm = c'.Lm ∧ c''.Am = c'.Am := by
    simp [hc'', hy0, exec, Config.next, Config.charge, Cond.after]
  have q : ∀ r, r / 100 ≠ 4 → r ≠ 813 → c''.N r = x.N r := fun r a b => by rw [cN'' r b, eN r a]
  have hL : c''.Lm = x.Lm := by rw [cmem.2.1, eLm]
  have hN : c''.Nm = x.Nm := by rw [cmem.1, eNm]
  have hrf'' : RegFrame bsFac [] x c'' :=
    rf_trans (rf_mono hb.1 (by decide)) (rf_dexec bsFac (by decide) hdex)
  have hlab'' : LabOK lb c'' := LabOK_DExec hO hdex hlab
  have hout'' : Out Δ lb j c₀ c'' := out_of hout hrf'' (by
    intro a _; rw [hL, hN, cmem.2.2, eAm]; exact ⟨rfl, rfl, rfl⟩) hlab''
  have t810 : c''.N 810 = t := by rw [q 810 (by norm_num) (by norm_num), ht]
  have hF : FEq Δ x c'' (t - 1) := memeq_FEq Δ hL hN (t - 1)
  have htop : TopOK Δ lam I c'' := by
    unfold TopOK; rw [t810]
    refine ⟨fun h => by omega, fun _ => (FEq.frok lam I hF).mpr hok, fun _ => ?_,
      fun h => by omega, fun _ => by rw [hF.2.2.2.1, hcur]; omega⟩
    rw [hF.1, hF.2.1, hF.2.2.2.2.1, q 830 (by norm_num) (by norm_num),
      q 831 (by norm_num) (by norm_num), q 832 (by norm_num) (by norm_num),
      q 833 (by norm_num) (by norm_num)]
    exact hloc
  obtain ⟨r1, r2, r3⟩ := regs_abs Δ lam I κ Ψ lb j c₀ x c'' hst (by omega) hout'' hL hN
    (by rw [q 800 (by norm_num) (by norm_num)]; exact h800)
    (by rw [q 850 (by norm_num) (by norm_num)]; exact h850)
    (by rw [q 851 (by norm_num) (by norm_num)]; exact h851) (by rw [t810, ht])
    (by rw [q 811 (by norm_num) (by norm_num)]; exact h811) (by omega) htop
  rw [ht] at r2 r3
  have hwT : wT c'' = wT x := by
    unfold wT
    rw [q 831 (by norm_num) (by norm_num), q 832 (by norm_num) (by norm_num),
      q 833 (by norm_num) (by norm_num)]
  have hcT : cT Δ lam I c'' (t - 1) =
      wT x * samp (frD Δ x (t - 1)) (xs Δ lam x (t - 1)) (zs Δ lam I x (t - 1)) 0 0 := by
    unfold cT
    rw [c813', if_neg (by norm_num), if_pos rfl, hwT, hF.2.2.1, FEq.xs_eq lam hF,
      FEq.zs_eq lam I hF]
  have hφT : φT Δ lam κ Ψ c'' (t - 1) =
      2 * κ (t - 1) + wT x * (κ (t - 1) * it00 (frD Δ x (t - 1)) (xs Δ lam x (t - 1)) +
        m00 (frD Δ x (t - 1)) (xs Δ lam x (t - 1)) * Ψ (t - 1 + 1)) := by
    unfold φT
    rw [c813', if_neg (by norm_num), if_pos rfl, hwT, hF.2.2.1, FEq.xs_eq lam hF]
  refine ⟨c'', hdex, r1, fun _ _ h => by omega, q 811 (by norm_num) (by norm_num),
    by rw [r2, hcT], by rw [r3, hφT], ?_⟩
  have e1 := CLe_trans (CLe_njz V lb 813 c' (by omega))
    (CLe_njz V lb 402 _ (by show c'.N 402 ≤ V; omega))
  have e2 := exec_cost (O := I.oracle) (ω := fun _ => false) (ξ := noExt) V lb y0
    (.nconst 813 1) (by simp only [OpsLe]; omega)
  rw [← hy0] at e1
  unfold CLe at e1 ⊢; rw [hc'']; omega

end Post

section Fresh
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (hκ : ∀ f, 0 ≤ κ f) (lb j : ℕ) (c₀ : Config)
  (hcur0 : ∀ f < j, frCur Δ c₀ f ≤ Δ + 1)
  (hO : OracleOK I.oracle Δ lb) (hP0 : ParamsOK Δ lam c₀) (node : Stmt)

include hs hI hκ hcur0 hO hP0 in
theorem step_fresh (hn : NodeSpec node) (hΨ0 : ∀ f, 0 ≤ Ψ f)
    (hΨ : ∀ f, κ f * (3 + ItQ Δ lam) + (1 - (gQ Δ lam : ℝ) / 2) * Ψ (f + 1) ≤ Ψ f) :
    ∀ (c : Config), Inv Δ lam I lb j c₀ c → j < c.N 810 → c.N 813 = 0 →
      ∀ (V : ℕ), fsz Δ * (c.N 810 + 1) + Δ + 4 ≤ V → Qmax Δ lam ≤ V →
      ∀ (Qb : ℕ), Qmax Δ lam ≤ Qb → ∀ (Kw Kb : ℕ → ℕ),
      100 * Ch V + nodeK node Δ lam * c.N 810 ^ 2 ≤ Kw (c.N 810) →
      100 * (Ch V + lb) + nodeK node Δ lam * (lb + 1) * c.N 810 ^ 2 ≤ Kb (c.N 810) →
      StepOK Δ lam I κ Ψ lb j c₀ node Qb Kw Kb c := by
  intro c hinv hjt h0 V hV hVQ Qb hQb Kw Kb hKw hKb
  unfold StepOK
  obtain ⟨c₁, hpre, hlab1, hout1, hcq, c1812, hloc1, c1400, c1401, hcur1, hV1, hOwn1, hFlow, hctx,
    hok1, hst1, hD1, hxs1, hzs1, cW, cB⟩ :=
    FC_pre Δ lam I hs hI lb j c₀ hcur0 hO hP0 node hn c hinv hjt h0 V hV hVQ
  obtain ⟨hout, h800, -, h811, -, h850, h851, hst, htop⟩ := hinv
  have hpar := par_of hout hP0
  have h14 : c.N 14 = 1 := hpar.2.1
  have hFS : c.N 9 = fsz Δ := hpar.2.2.2.2.2.2.2.2.2.2.2
  have hfresh := (htop hjt).1 h0
  obtain ⟨-, -, -, -, -, -, hQ0, h12, h2Q, hsg, hQm, hid, -, hm00, hit00, -⟩ :=
    node_facts Δ lam I hs hI _ _ _ hfresh.1
  have hloc' : (c₁.N 830, c₁.N 831, c₁.N 832, c₁.N 833) = locO Δ lam I
      (ctxOf Δ c₁ (c.N 810 - 1)) (frV Δ c₁ (c.N 810 - 1)) (frOwn Δ c₁ (c.N 810 - 1)) := by
    rw [hctx, hV1, hOwn1]; exact hloc1
  rw [← hD1, ← hxs1, ← hzs1] at hid
  rw [← hD1, ← hxs1] at hm00 hit00
  generalize hLc : locO Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))
    (frOwn Δ c (c.N 810 - 1)) = Lc at hloc1 hQ0 h12 h2Q hsg hQm hid hm00 hit00
  obtain ⟨e0, e1, e2, e3⟩ : c₁.N 830 = Lc.1 ∧ c₁.N 831 = Lc.2.1 ∧ c₁.N 832 = Lc.2.2.1 ∧
      c₁.N 833 = Lc.2.2.2 := by
    rw [← hloc1]; exact ⟨rfl, rfl, rfl, rfl⟩
  generalize hZ : zF Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))
    (frOwn Δ c (c.N 810 - 1)) = Z at hid
  obtain ⟨P, hP⟩ : ∃ P, ∏ f ∈ Ico j (c.N 810 - 1), cN Δ lam I c f = P := ⟨_, rfl⟩
  obtain ⟨Sg, hSg⟩ : ∃ Sg, ∑ f ∈ Ico j (c.N 810 - 1), φN Δ lam κ Ψ c f = Sg := ⟨_, rfl⟩
  have hprod : ∏ f ∈ Ico j (c.N 810 - 1), cN Δ lam I c₁ f = P :=
    (prod_FEq Δ lam I j c c₁ _ hFlow).trans hP
  have hsum : ∑ f ∈ Ico j (c.N 810 - 1), φN Δ lam κ Ψ c₁ f = Sg :=
    (sum_FEq Δ lam κ Ψ j c c₁ _ hFlow).trans hSg
  have hwT : wT c₁ = ((Lc.2.2.1 - Lc.2.1 : ℕ) : ℝ) / ((Lc.2.2.2 - Lc.2.1 : ℕ) : ℝ) := by
    unfold wT; rw [e1, e2, e3]
  have hab : (1 - (Lc.2.1 : ℝ) / Lc.2.2.2) * wT c₁ = ((Lc.2.2.1 - Lc.2.1 : ℕ) : ℝ) / Lc.2.2.2 := by
    rw [hwT]; exact FC_hab _ _ _ h12 h2Q hQ0
  have h810 : c₁.N 810 = c.N 810 :=
    hcq 810 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have q811 : c₁.N 811 = c.N 811 :=
    hcq 811 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have q800 : c₁.N 800 = j := (hcq 800 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).trans h800
  have q850 : c₁.N 850 = 2 := (hcq 850 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).trans h850
  have q851 : c₁.N 851 = 3 := (hcq 851 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).trans h851
  have q813 : c₁.N 813 = 0 := (hcq 813 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).trans h0
  have q14 : c₁.N 14 = 1 := (hcq 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).trans h14
  have q9 : c₁.N 9 = fsz Δ := (hcq 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).trans hFS
  refine ⟨c₁, hpre, ?_, ?_, ?_, ?_, ?_, hlab1,
    (1 + sgn (c.N 811) * (if Lc.1 = 1 then 1 else -1) * P) / 2,
    (1 + sgn (c.N 811) * P * (wT c₁ * samp (frD Δ c₁ (c.N 810 - 1)) (xs Δ lam c₁ (c.N 810 - 1))
      (zs Δ lam I c₁ (c.N 810 - 1)) 0 0)) / 2,
    Sg, Sg + (2 * κ (c.N 810 - 1) + wT c₁ * (κ (c.N 810 - 1) *
      it00 (frD Δ c₁ (c.N 810 - 1)) (xs Δ lam c₁ (c.N 810 - 1)) +
      m00 (frD Δ c₁ (c.N 810 - 1)) (xs Δ lam c₁ (c.N 810 - 1)) * Ψ (c.N 810 - 1 + 1))),
    True, True, ?_, ?_⟩
  · rw [c1400, c1401, e1, e3]; exact h12.trans h2Q
  · rw [c1401, e3]; exact hQ0
  · rw [c1401, e3]; omega
  · omega
  · omega
  · intro c' hb hlab'
    have e402 := (bern_facts hb).2.2.2.2.2.2
    rcases (show c'.N 402 = 0 ∨ c'.N 402 = 1 by omega) with h402 | h402
    · obtain ⟨c'', hdex, i1, i2, i3, i4, i5, iC⟩ := FC_post0 Δ lam I κ Ψ lb j c₀ hO c₁ c'
        (c.N 810) h810 hst1 hout1 hjt q800 q850 q851 (by rw [q811]; exact h811) q813 hok1 hcur1
        hloc' V (by omega) hb hlab' h402
      refine ⟨c'', hdex, i1, by have := iC.1; omega, by have := iC.2; omega, ?_, ?_, ?_⟩
      · rw [if_neg (by omega)]; unfold Jv; rw [i4, i3, q811, hprod]; ring
      · rw [if_neg (by omega), i5, hsum]
      · rw [if_neg (by omega)]; exact iff_of_true i2 trivial
    · obtain ⟨c'', hdex, i1, i2, i3, i4, i5, iC⟩ := FC_post1 Δ lam I hs hI κ Ψ lb j c₀ hcur0 c₁ c'
        (c.N 810) h810 hst1 hout1 hjt q800 q850 q851 q14 q9 c1812 hcur1
        (by rw [q811]; exact h811) q813 (by rw [e0]; exact hsg) V hV hb hlab' h402
      refine ⟨c'', hdex, i1, by have := iC.1; omega, by have := iC.2; omega, ?_, ?_, ?_⟩
      · rw [if_pos h402]; unfold Jv; rw [i5, i3, q811, hprod, e0]
      · rw [if_pos h402, i4, hsum]
      · rw [if_pos h402]; exact iff_of_true i2 trivial
  · intro _
    have ha : (c₁.N 400 : ℝ) / c₁.N 401 = (Lc.2.1 : ℝ) / Lc.2.2.2 := by
      rw [c1400, c1401, e1, e3]
    refine ⟨fun _ => trivial, fun _ => trivial, ?_, ?_⟩
    · have hJc : Jv Δ lam I j c = (1 + sgn (c.N 811) * P * Z) / 2 := by
        unfold Jv; rw [Pi_top Δ lam I j c hjt, hP]; unfold cT; rw [if_pos h0, hZ]; ring
      rw [ha, hJc]
      exact fresh_J _ _ _ _ _ _ _ _ hab hid
    · have hPc : Phi Δ lam κ Ψ j c = Sg + Ψ (c.N 810 - 1) := by
        rw [Phi_top Δ lam κ Ψ j c hjt, hSg]; unfold φT; rw [if_pos h0]
      have hQr : (0 : ℝ) < Lc.2.2.2 := by exact_mod_cast hQ0
      rw [ha, hPc]
      exact fresh_Phi Sg (κ (c.N 810 - 1)) (Ψ (c.N 810 - 1)) (Ψ (c.N 810 - 1 + 1)) _ _ _ _ _
        (ItQ Δ lam) (gQ Δ lam : ℝ) (hκ _) (hΨ0 _) (by positivity)
        (by rw [div_le_one hQr]; exact_mod_cast h12.trans h2Q) hab hit00 hm00 (hΨ _)

end Fresh

end FAC
end HCLS

end


