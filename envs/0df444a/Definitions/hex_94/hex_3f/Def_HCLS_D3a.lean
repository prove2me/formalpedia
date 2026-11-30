-- Prove2me | Definitions.hex_94.hex_3f.Def_HCLS_D3a
-- name    : HCLS_D3a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:54:57.68463+00:00
-- url     : https://prove2.me/theorems/943fcc90-3058-498d-9fd9-4b5b3c7c32e9
-- title:
--   HCLS factory library, part 3a
-- statement:
--   Part 3a of the factory-loop library for the hard-core local sampler: one step of the factory scan while the scan index is below the degree (sampling the next child with probability x_i, pushing a child frame on success), with the exact update of the potentials J and Phi.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_8f.hex_68.Def_HCLS_D2

set_option maxHeartbeats 1000000

section
namespace HCLS
namespace FAC
open HardCoreLocalSampling.Local Finset

theorem FA_load (O : Oracle) (y : Config) (V lb : ℕ)
    (hA : y.N 812 + 8 + (y.N 1 + y.N 1) + y.N 814 ≤ V)
    (h7 : y.N 7 ≤ V) (h8 : y.N 8 ≤ V)
    (hS : y.Nm (y.N 812 + 8 + (y.N 1 + y.N 1) + y.N 814) ≤ V)
    (hr : y.N 5 + y.Nm (y.N 812 + 8 + y.N 814) ≤ V) :
    let z := fcSampLoad.foldl (exec O (fun _ => false) noExt) y
    z.N 848 = y.Nm (y.N 812 + 8 + (y.N 1 + y.N 1) + y.N 814) ∧
    z.N 852 = y.Nm (y.N 812 + 8 + y.N 814) ∧
    z.N 400 = y.N 7 * y.Nm (y.N 812 + 8 + (y.N 1 + y.N 1) + y.N 814) ∧
    z.N 401 = y.N 8 * (y.N 5 + y.Nm (y.N 812 + 8 + y.N 814)) ∧
    (∀ r, r ≠ 844 → r ≠ 845 → r ≠ 847 → r ≠ 848 → r ≠ 400 → r ≠ 849 → r ≠ 852 → r ≠ 853 →
      r ≠ 401 → z.N r = y.N r) ∧
    z.Nm = y.Nm ∧ z.Lm = y.Lm ∧ z.Am = y.Am ∧ z.L = y.L ∧ z.result = y.result ∧
    CLe 14 V lb y z := by
  intro z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [z, fcSampLoad, exec, Config.next, Config.charge, Function.update_apply]; done)
  · intro r h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp [z, fcSampLoad, exec, Config.next, Config.charge, Function.update_apply, h1, h2, h3, h4,
      h5, h6, h7, h8, h9]
  · apply CLe_fold
    simp [OpsAll, OpsLe, fcSampLoad, exec, Config.next, Config.charge, Function.update_apply]
    omega

theorem FA_push (O : Oracle) (y : Config) (V lb : ℕ) (h14 : y.N 14 = 1)
    (hA : y.N 812 + y.N 9 + 5 ≤ V) (hA2 : y.N 812 + 1 + y.N 814 ≤ V) (h814 : y.N 814 + 1 ≤ V)
    (h810 : y.N 810 + 1 ≤ V) (h852 : y.N 852 ≤ V) (h848 : y.N 848 ≤ V) (hlab : LabOK lb y) :
    let z := fcPush.foldl (exec O (fun _ => false) noExt) y
    z.N 810 = y.N 810 + 1 ∧ z.N 813 = 0 ∧ z.N 815 = 1 ∧
    (∀ r, r ≠ 815 → r ≠ 854 → r ≠ 844 → r ≠ 855 → r ≠ 856 → r ≠ 857 → r ≠ 858 → r ≠ 810 →
      r ≠ 813 → z.N r = y.N r) ∧
    z.Nm = Function.update (Function.update (Function.update y.Nm (y.N 812 + 1) (y.N 814 + 1))
      (y.N 812 + y.N 9 + 4) (y.N 852)) (y.N 812 + y.N 9 + 5) (y.N 848) ∧
    z.Lm = Function.update y.Lm (y.N 812 + y.N 9) (y.Lm (y.N 812 + 1 + y.N 814)) ∧
    z.Am = y.Am ∧ z.result = y.result ∧ CLe 22 V lb y z := by
  intro z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [z, fcPush, exec, Config.next, Config.charge, Function.update_apply, h14]; done)
  · intro r h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp [z, fcPush, exec, Config.next, Config.charge, Function.update_apply, h1, h2, h3, h4,
      h5, h6, h7, h8, h9]
  · apply CLe_fold
    simp [OpsAll, OpsLe, fcPush, exec, Config.next, Config.charge, Function.update_apply, h14,
      hlab.2]
    omega

theorem FA_getD_Rs (Δ : ℕ) (c : Config) (f i : ℕ) (hi : i < frD Δ c f) :
    (frRs Δ c f).getD i 0 = c.Nm (fb Δ f + oR i) := by
  simp [frRs, List.getD_eq_getElem?_getD, hi]

theorem FA_getD_Ss (Δ : ℕ) (c : Config) (f i : ℕ) (hi : i < frD Δ c f) :
    (frSs Δ c f).getD i 0 = c.Nm (fb Δ f + oS Δ i) := by
  simp [frSs, List.getD_eq_getElem?_getD, hi]

theorem FA_getD_Us (Δ : ℕ) (c : Config) (f i : ℕ) (hi : i < frD Δ c f) :
    (frUs Δ c f).getD i 0 = c.Lm (fb Δ f + 1 + i) := by
  simp [frUs, List.getD_eq_getElem?_getD, hi]

theorem FA_getD_map (l : List ℕ) (g : ℕ → ℕ) (i : ℕ) (hi : i < l.length) :
    (l.map g).getD i 0 = g (l.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem FA_scaleS_mono (k r M : ℕ) (h : r ≤ M) : scaleS k r ≤ scaleS k M := by
  unfold scaleS
  apply Nat.sqrt_le_sqrt
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.add_le_add_left h _)

section SampLt
variable (Δ : ℕ) (lam : ℚ) (I : LocalInstance) (hs : Standing Δ lam) (hI : ValidInput I Δ)
  (κ Ψ : ℕ → ℝ) (hκ : ∀ f, 0 ≤ κ f) (lb j : ℕ) (c₀ : Config) (hcur0 : ∀ f < j, frCur Δ c₀ f ≤ Δ + 1)
  (hO : OracleOK I.oracle Δ lb) (hP0 : ParamsOK Δ lam c₀) (node : Stmt)

set_option maxHeartbeats 800000 in
include hs hI hκ hcur0 hO hP0 in
theorem step_samp_lt (c : Config) (hinv : Inv Δ lam I lb j c₀ c) (hjt : j < c.N 810)
    (h3 : c.N 813 = 3) (hsi : c.N 814 < frD Δ c (c.N 810 - 1)) (V : ℕ)
    (hV : fsz Δ * (c.N 810 + 1) + Δ + 4 ≤ V) (hVQ : Qmax Δ lam ≤ V) (hVc : VC Δ lam ≤ V)
    (Qb : ℕ) (hQb : Qmax Δ lam ≤ Qb) (hQb2 : QS Δ lam ≤ Qb)
    (Kw Kb : ℕ → ℕ) (hKw : 100 * Ch V ≤ Kw (c.N 810))
    (hKb : 100 * (Ch V + lb) ≤ Kb (c.N 810)) :
    StepOK Δ lam I κ Ψ lb j c₀ node Qb Kw Kb c := by
  unfold StepOK
  have hinv0 := hinv
  obtain ⟨hout, h800, -, h811, -, h850, h851, hst, htop⟩ := hinv
  obtain ⟨-, h14, hD1, -, -, -, hK2, -, -, hEN, hED, hFS⟩ := par_of hout hP0
  have hFS8 := fsz_ge Δ
  have hfs : fsz Δ = 4 * Δ + 8 := rfl
  obtain ⟨-, hokT, -, h3T, hcurT⟩ := htop hjt
  have hok := hokT (by omega)
  have hcurt := hcurT (by omega)
  obtain ⟨-, h815⟩ := h3T h3
  have hdΔ := dB Δ lam I hs hI c _ hok
  have hok0 := hok
  obtain ⟨hNOK, hUs, hRs, hSs⟩ := hok
  have nf := node_facts Δ lam I hs hI _ _ _ hNOK
  have hdU : frD Δ c (c.N 810 - 1) =
      (usO Δ I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))).length := by
    rw [← frUs_length, hUs]
  obtain ⟨-, hCR, hRM⟩ := nf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (c.N 814) (by rw [← hdU]; exact hsi)
  have hRlen : c.N 814 < (frRs Δ c (c.N 810 - 1)).length := by rw [frRs_length]; exact hsi

  have hRR : (frRs Δ c (c.N 810 - 1)).getD (c.N 814) 0 =
      (rsO Δ lam I (ctxOf Δ c (c.N 810 - 1)) (frV Δ c (c.N 810 - 1))).getD (c.N 814) 0 := by
    rw [hRs]
  have hSR : (frSs Δ c (c.N 810 - 1)).getD (c.N 814) 0 =
      scaleS (kP Δ lam) ((frRs Δ c (c.N 810 - 1)).getD (c.N 814) 0) := by
    rw [hSs, FA_getD_map _ _ _ hRlen]
  have hCR' : CRange Δ lam ((frRs Δ c (c.N 810 - 1)).getD (c.N 814) 0) := by rw [hRR]; exact hCR
  have hRM' : (frRs Δ c (c.N 810 - 1)).getD (c.N 814) 0 ≤ maxR Δ lam := by rw [hRR]; exact hRM
  have hSM : (frSs Δ c (c.N 810 - 1)).getD (c.N 814) 0 ≤ scaleS (kP Δ lam) (maxR Δ lam) := by
    rw [hSR]; exact FA_scaleS_mono _ _ _ hRM'
  have hVC' : etaN Δ lam.num.toNat lam.den + etaD Δ lam.num.toNat lam.den + 2 ^ kP Δ lam +
      maxR Δ lam + scaleS (kP Δ lam) (maxR Δ lam) ≤ V := hVc
  have haS : c.N 9 * (c.N 810 - 1) + 8 + (c.N 1 + c.N 1) + c.N 814 =
      fb Δ (c.N 810 - 1) + oS Δ (c.N 814) := by
    rw [hFS, hD1]; unfold fb oS; ring
  have haR : c.N 9 * (c.N 810 - 1) + 8 + c.N 814 = fb Δ (c.N 810 - 1) + oR (c.N 814) := by
    rw [hFS]; unfold fb oR; ring
  have hNmS : c.Nm (c.N 9 * (c.N 810 - 1) + 8 + (c.N 1 + c.N 1) + c.N 814) =
      (frSs Δ c (c.N 810 - 1)).getD (c.N 814) 0 := by rw [haS, FA_getD_Ss _ _ _ _ hsi]
  have hNmR : c.Nm (c.N 9 * (c.N 810 - 1) + 8 + c.N 814) =
      (frRs Δ c (c.N 810 - 1)).getD (c.N 814) 0 := by rw [haR, FA_getD_Rs _ _ _ _ hsi]
  have hFt2 : fsz Δ * (c.N 810 - 1) + fsz Δ ≤ fsz Δ * (c.N 810 + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hfbT : fsz Δ * (c.N 810 - 1) + fsz Δ = fb Δ (c.N 810) := by
    obtain ⟨f, hf⟩ : ∃ f, c.N 810 = f + 1 := ⟨c.N 810 - 1, by omega⟩
    rw [hf, Nat.add_sub_cancel]; unfold fb; ring
  have hfb0 : fb Δ (c.N 810 - 1) = fsz Δ * (c.N 810 - 1) := rfl
  have hA9 : c.N 9 * (c.N 810 - 1) + c.N 9 ≤ V := by rw [hFS]; omega
  have hVt1 : c.N 810 + 1 ≤ fsz Δ * (c.N 810 + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hVt2 : fsz Δ ≤ fsz Δ * (c.N 810 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hVt : c.N 810 ≤ V := by omega
  obtain ⟨b840, b812, bN, bL, bA, bNm, bLm, bAm, bres, bC⟩ :=
    base_facts I.oracle c V lb h14 (by omega) hVt (by rw [hFS]; omega) (by omega)
  set cb := fcBase.foldl (exec I.oracle (fun _ => false) noExt) ((Cond.njlt 800 810).after c)
    with hcb
  have hcb813 : cb.N 813 = 3 := by rw [bN 813 (by decide) (by decide)]; exact h3
  have hcb850 : cb.N 850 = 2 := by rw [bN 850 (by decide) (by decide)]; exact h850
  have hcb851 : cb.N 851 = 3 := by rw [bN 851 (by decide) (by decide)]; exact h851
  have hpk : ∀ x : Config, (pk2 x).N = x.N ∧ (pk2 x).L = x.L ∧ (pk2 x).A = x.A ∧
      (pk2 x).Nm = x.Nm ∧ (pk2 x).Lm = x.Lm ∧ (pk2 x).Am = x.Am ∧ (pk2 x).result = x.result :=
    pk2_regs

  set y₁ := [Instr.n2a 899 812, .nload 843 899].foldl (exec I.oracle (fun _ => false) noExt)
    (pk2 cb) with hy₁
  have y843 : y₁.N 843 = frD Δ c (c.N 810 - 1) := by
    simp [hy₁, exec, Config.next, Config.charge, (hpk cb).1, (hpk cb).2, b812, bNm]
    unfold frD fb; rw [hFS]
  have y1N : ∀ r, r ≠ 843 → y₁.N r = cb.N r := by
    intro r hr; simp [hy₁, exec, Config.next, Config.charge, (hpk cb).1, Function.update_apply, hr]
  have y1mem : y₁.Lm = c.Lm ∧ y₁.Nm = c.Nm ∧ y₁.Am = c.Am ∧ y₁.L = c.L ∧ y₁.result = c.result := by
    simp [hy₁, exec, Config.next, Config.charge, (hpk cb).2, bLm, bNm, bAm, bL, bres]
  have y1C : CLe 2 V lb (pk2 cb) y₁ := by
    apply CLe_fold
    have hNd : c.Nm (c.N 9 * (c.N 810 - 1)) = frD Δ c (c.N 810 - 1) := by unfold frD fb; rw [hFS]
    simp [OpsAll, OpsLe, exec, Config.next, Config.charge, (hpk cb).1, (hpk cb).2, b812, bNm, hNd]
    omega
  have hcond : (Cond.njlt 814 843).holds y₁ = true := by
    simp [Cond.holds, y843, y1N 814 (by decide), bN 814 (by decide) (by decide), hsi]
  set y₂ := (Cond.njlt 814 843).after y₁ with hy₂
  have y2N : y₂.N = y₁.N := by simp [hy₂, Cond.after, Config.charge]
  have y2mem : y₂.Lm = c.Lm ∧ y₂.Nm = c.Nm ∧ y₂.Am = c.Am ∧ y₂.L = c.L ∧ y₂.result = c.result := by
    simp [hy₂, Cond.after, Config.charge, y1mem]
  have y2C : CLe 1 V lb y₁ y₂ := CLe_njlt V lb 814 843 y₁
    (by rw [y1N 814 (by decide), bN 814 (by decide) (by decide)]; omega) (by rw [y843]; omega)
  have v812 : y₂.N 812 = c.N 9 * (c.N 810 - 1) := by
    rw [y2N, y1N 812 (by decide), b812]
  have vreg : ∀ r, r ≠ 843 → r ≠ 840 → r ≠ 812 → y₂.N r = c.N r := by
    intro r a b e; rw [y2N, y1N r a, bN r b e]
  have v1 := vreg 1 (by decide) (by decide) (by decide)
  have v5 := vreg 5 (by decide) (by decide) (by decide)
  have v7 := vreg 7 (by decide) (by decide) (by decide)
  have v8 := vreg 8 (by decide) (by decide) (by decide)
  have v814 := vreg 814 (by decide) (by decide) (by decide)
  obtain ⟨z848, z852, z400, z401, zN, zNm, zLm, zAm, zL, zres, zC⟩ :=
    FA_load I.oracle y₂ V lb
      (by rw [v812, v1, v814, hFS, hD1]; omega) (by rw [v7, hEN]; omega) (by rw [v8, hED]; omega)
      (by rw [y2mem.2.1, v812, v1, v814, hNmS]; omega)
      (by rw [y2mem.2.1, v812, v5, v814, hNmR, hK2]; omega)
  rw [y2mem.2.1, v812, v1, v814, hNmS] at z848 z400
  rw [y2mem.2.1, v812, v814, hNmR] at z852
  rw [y2mem.2.1, v812, v814, hNmR, v5, hK2] at z401
  rw [v7, hEN] at z400
  rw [v8, hED] at z401
  set y₃ := fcSampLoad.foldl (exec I.oracle (fun _ => false) noExt) y₂ with hy₃
  set c₁ := jmpC (jmpC (jmpC y₃)) with hc₁
  have hd : ∀ S0, DExec I.oracle noExt (.seq (fSeq fcBase) (ch4 S0 fcStage2Pre fcFairPre fcSampPre))
      ((Cond.njlt 800 810).after c) c₁ := fun S0 =>
    DExec.seq _ _ _ _ _ (fSeq_dexec _ (by simp [fcBase]) _)
      (ch4_3 cb hcb813 hcb850 hcb851 (DExec.seq _ _ _ _ _ (fSeq_dexec _ (by simp) _)
        (DExec.iteT _ _ _ _ _ hcond (fSeq_dexec fcSampLoad (by simp [fcSampLoad]) _))))
  have hpre : DExec I.oracle noExt (fcPre node) ((Cond.njlt 800 810).after c) c₁ := by
    rw [fcPre_eq]; exact hd _
  have hrf1 : RegFrame bsFac [] c c₁ :=
    rf_trans (rf_charge bsFac c _ _) (rf_dexec bsFac (by decide) (hd .skip))
  have c1N : c₁.N = y₃.N := by simp [hc₁, jmpC, Config.charge]
  have c1mem : c₁.Lm = c.Lm ∧ c₁.Nm = c.Nm ∧ c₁.Am = c.Am ∧ c₁.L = c.L ∧ c₁.result = c.result := by
    simp [hc₁, jmpC, Config.charge, zLm, zNm, zAm, zL, zres, y2mem]
  have c1C : CLe 26 V lb c c₁ := by
    have e1 := CLe_pk2 V lb cb (by omega) (by omega) (by omega)
    have e5 := CLe_jmp V lb y₃
    have e6 := CLe_jmp V lb (jmpC y₃)
    have e7 := CLe_jmp V lb (jmpC (jmpC y₃))
    exact CLe_trans (CLe_trans (CLe_trans (CLe_trans (CLe_trans (CLe_trans (CLe_trans bC e1) y1C)
      y2C) zC) e5) e6) e7
  have hlab1 : LabOK lb c₁ := by
    unfold LabOK; rw [c1mem.1, c1mem.2.2.2.1]; exact hout.2.2.2.2

  obtain ⟨hSp, hrp, -, h2pq, hxq, -⟩ := center_nums Δ lam hs _ hCR'
  obtain ⟨hENp, hEDp⟩ := etaND_pos Δ lam hs
  have c1400 : c₁.N 400 = etaN Δ lam.num.toNat lam.den *
      scaleS (kP Δ lam) ((frRs Δ c (c.N 810 - 1)).getD (c.N 814) 0) := by
    rw [c1N, z400, hSR]
  have c1401 : c₁.N 401 = etaD Δ lam.num.toNat lam.den *
      (2 ^ kP Δ lam + (frRs Δ c (c.N 810 - 1)).getD (c.N 814) 0) := by
    rw [c1N, z401]
  have hc1 : ∀ r, r ≠ 844 → r ≠ 845 → r ≠ 847 → r ≠ 848 → r ≠ 400 → r ≠ 849 → r ≠ 852 →
      r ≠ 853 → r ≠ 401 → r ≠ 843 → r ≠ 840 → r ≠ 812 → c₁.N r = c.N r := by
    intro r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    rw [c1N, zN r a1 a2 a3 a4 a5 a6 a7 a8 a9, vreg r a10 a11 a12]
  have c1843 : c₁.N 843 = frD Δ c (c.N 810 - 1) := by
    rw [c1N, zN 843 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), y2N, y843]
  have c1812 : c₁.N 812 = c.N 9 * (c.N 810 - 1) := by
    rw [c1N, zN 812 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), v812]
  have c1848 : c₁.N 848 = (frSs Δ c (c.N 810 - 1)).getD (c.N 814) 0 := by rw [c1N, z848]
  have c1852 : c₁.N 852 = (frRs Δ c (c.N 810 - 1)).getD (c.N 814) 0 := by rw [c1N, z852]
  have hpq : c₁.N 400 ≤ c₁.N 401 := by rw [c1400, c1401]; omega
  have hq0 : 0 < c₁.N 401 := by rw [c1401]; positivity
  have hqQ : c₁.N 401 ≤ Qb := by
    rw [c1401]
    have : etaD Δ lam.num.toNat lam.den *
        (2 ^ kP Δ lam + (frRs Δ c (c.N 810 - 1)).getD (c.N 814) 0) ≤ QS Δ lam := by
      unfold QS; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hxv : (c₁.N 400 : ℝ) / c₁.N 401 = xs Δ lam c (c.N 810 - 1) (c.N 814) := by
    rw [c1400, c1401]
    unfold xs xC
    rw [← hxq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

  have hA9' : c.N 9 * (c.N 810 - 1) = fb Δ (c.N 810 - 1) := by rw [hFS]; rfl
  have hA9'' : c.N 9 * (c.N 810 - 1) + c.N 9 = fb Δ (c.N 810) := by rw [hFS]; exact hfbT
  have hj0 : fb Δ j ≤ fb Δ (c.N 810 - 1) := fb_mono (by omega)
  have hfbt : fb Δ (c.N 810) = fb Δ (c.N 810 - 1) + fsz Δ := by rw [← hfbT]; rfl
  set f0 := c.N 810 - 1 with hf0
  set d := frD Δ c f0 with hd0
  set x := xs Δ lam c f0 with hx0
  set z := zs Δ lam I c f0 with hz0
  set P := ∏ f ∈ Ico j f0, cN Δ lam I c f with hPdef
  set Sg := ∑ f ∈ Ico j f0, φN Δ lam κ Ψ c f with hSgdef
  have hg := (FrOK_facts Δ lam I hs hI c f0 hok0).2.1
  refine ⟨c₁, hpre, hpq, hq0, hqQ, ?_, ?_, hlab1,
    (1 + sgn (1 - c.N 811) * (P * (samp d x z (c.N 814) 1 * z (c.N 814)))) / 2,
    (1 + sgn (c.N 811) * (P * samp d x z (c.N 814 + 1) (c.N 815))) / 2,
    Sg + ((κ f0 * itt d x (c.N 814) 1 + mm d x (c.N 814) 1 * Ψ (c.N 810)) + Ψ (c.N 810)),
    Sg + (κ f0 * itt d x (c.N 814 + 1) (c.N 815) + mm d x (c.N 814 + 1) (c.N 815) * Ψ (f0 + 1)),
    True, True, ?_, ?_⟩
  · have := c1C.1; have := Nat.mul_le_mul_right (Ch V) (show 26 ≤ 100 by norm_num); omega
  · have := c1C.2; have := Nat.mul_le_mul_right (Ch V + lb) (show 26 ≤ 100 by norm_num); omega
  · intro c' hb hlab'
    obtain ⟨eN, eLA, eLm, eNm, eAm, eres, e402⟩ := bern_facts hb
    have q : ∀ r, r / 100 ≠ 4 →
        r ∉ ([844, 845, 847, 848, 849, 852, 853, 843, 840, 812] : List ℕ) → c'.N r = c.N r := by
      intro r h0 hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a1, a2, a3, a4, a6, a7, a8, a10, a11, a12⟩ := hr
      have a5 : r ≠ 400 := by rintro rfl; exact h0 (by norm_num)
      have a9 : r ≠ 401 := by rintro rfl; exact h0 (by norm_num)
      rw [eN r h0, hc1 r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12]
    have q813 : c'.N 813 = 3 := (q 813 (by decide) (by decide)).trans h3
    have q850 : c'.N 850 = 2 := (q 850 (by decide) (by decide)).trans h850
    have q851 : c'.N 851 = 3 := (q 851 (by decide) (by decide)).trans h851
    have q14 : c'.N 14 = 1 := (q 14 (by decide) (by decide)).trans h14
    have q9 : c'.N 9 = c.N 9 := q 9 (by decide) (by decide)
    have q810 : c'.N 810 = c.N 810 := q 810 (by decide) (by decide)
    have q800 : c'.N 800 = j := (q 800 (by decide) (by decide)).trans h800
    have q811 : c'.N 811 = c.N 811 := q 811 (by decide) (by decide)
    have q814 : c'.N 814 = c.N 814 := q 814 (by decide) (by decide)
    have q815 : c'.N 815 = c.N 815 := q 815 (by decide) (by decide)
    have q843 : c'.N 843 = d := by rw [eN 843 (by decide), c1843]
    have q812 : c'.N 812 = c.N 9 * f0 := by rw [eN 812 (by decide), c1812]
    have q848 : c'.N 848 = (frSs Δ c f0).getD (c.N 814) 0 := by rw [eN 848 (by decide), c1848]
    have q852 : c'.N 852 = (frRs Δ c f0).getD (c.N 814) 0 := by rw [eN 852 (by decide), c1852]
    have qNm : c'.Nm = c.Nm := by rw [eNm, c1mem.2.1]
    have qLm : c'.Lm = c.Lm := by rw [eLm, c1mem.1]
    have qAm : c'.Am = c.Am := by rw [eAm, c1mem.2.2.1]
    have hrf' : RegFrame bsFac [] c c' := rf_trans hrf1 (rf_mono hb.1 (by decide))
    have hKw' : 40 * Ch V ≤ Kw (c.N 810) := by
      have := Nat.mul_le_mul_right (Ch V) (show 40 ≤ 100 by norm_num); omega
    have hKb' : 40 * (Ch V + lb) ≤ Kb (c.N 810) := by
      have := Nat.mul_le_mul_right (Ch V + lb) (show 40 ≤ 100 by norm_num); omega
    have hcond' : (Cond.njlt 814 843).holds (pk2 c') = true := by
      simp [Cond.holds, (hpk c').1, q814, q843, hsi]
    set u := (Cond.njz 402).after ((Cond.njlt 814 843).after (pk2 c')) with hu
    have uN : u.N = c'.N ∧ u.L = c'.L ∧ u.A = c'.A ∧ u.Nm = c'.Nm ∧ u.Lm = c'.Lm ∧
        u.Am = c'.Am ∧ u.result = c'.result := by
      simp [hu, Cond.after, Config.charge, (hpk c').1, (hpk c').2]
    have cP : CLe 5 V lb c' u :=
      CLe_trans (CLe_trans (CLe_pk2 V lb c' (by rw [q813]; omega) (by rw [q850]; omega)
        (by rw [q851]; omega))
        (CLe_njlt V lb 814 843 _ (by rw [(hpk c').1, q814]; omega)
          (by rw [(hpk c').1, q843]; omega)))
        (CLe_njz V lb 402 _ (by simp [Cond.after, Config.charge, (hpk c').1]; omega))
    rcases (show c'.N 402 = 0 ∨ c'.N 402 = 1 by omega) with h0 | h1
    ·
      set w := exec I.oracle (fun _ => false) noExt u (.add 814 814 14) with hw
      have hdex : DExec I.oracle noExt fcPost c' (jmpC (jmpC (jmpC w))) := by
        rw [fcPost_eq]
        exact ch4_3 c' q813 q850 q851 (DExec.iteT _ _ _ _ _ hcond'
          (DExec.iteT _ _ _ _ _ (by simp [Cond.holds, Cond.after, Config.charge, (hpk c').1, h0])
            (DExec.ins _ _ (by simp))))
      have wN : ∀ r, r ≠ 814 → (jmpC (jmpC (jmpC w))).N r = c'.N r := by
        intro r hr
        simp [hw, jmpC, exec, Config.next, Config.charge, Function.update_apply, hr, uN.1]
      have w814 : (jmpC (jmpC (jmpC w))).N 814 = c.N 814 + 1 := by
        simp [hw, jmpC, exec, Config.next, Config.charge, uN.1, q814, q14]
      have wmem : (jmpC (jmpC (jmpC w))).Nm = c'.Nm ∧ (jmpC (jmpC (jmpC w))).Lm = c'.Lm ∧
          (jmpC (jmpC (jmpC w))).Am = c'.Am := by
        simp [hw, jmpC, exec, Config.next, Config.charge, uN]
      have wC : CLe 9 V lb c' (jmpC (jmpC (jmpC w))) := by
        have e := exec_cost (O := I.oracle) (ω := fun _ => false) (ξ := noExt) V lb u
          (.add 814 814 14) (by simp only [OpsLe, uN.1, q814, q14]; omega)
        have e' : CLe 1 V lb u w := by unfold CLe; rw [hw]; omega
        exact CLe_trans (CLe_trans (CLe_trans (CLe_trans cP e') (CLe_jmp V lb w))
          (CLe_jmp V lb _)) (CLe_jmp V lb _)
      set c'' := jmpC (jmpC (jmpC w)) with hc''
      have hrf'' : RegFrame bsFac [] c c'' := rf_trans hrf' (rf_dexec bsFac (by decide) hdex)
      have hlab'' : LabOK lb c'' := LabOK_DExec hO hdex hlab'
      have hL : c''.Lm = c.Lm := by rw [wmem.2.1, qLm]
      have hNN : c''.Nm = c.Nm := by rw [wmem.1, qNm]
      have hout'' : Out Δ lb j c₀ c'' := out_of hout hrf'' (by
        intro a _
        exact ⟨by rw [hL], by rw [hNN], by rw [wmem.2.2, qAm]⟩) hlab''
      have hF : FEq Δ c c'' f0 := memeq_FEq Δ hL hNN f0
      have t810 : c''.N 810 = c.N 810 := by rw [wN 810 (by decide), q810]
      have t813 : c''.N 813 = 3 := by rw [wN 813 (by decide), q813]
      have t815 : c''.N 815 = c.N 815 := by rw [wN 815 (by decide), q815]
      have t811 : c''.N 811 = c.N 811 := by rw [wN 811 (by decide), q811]
      obtain ⟨r1, r2, r3⟩ := regs_abs Δ lam I κ Ψ lb j c₀ c c'' hst hjt hout'' hL hNN
        (by rw [wN 800 (by decide), q800]) (by rw [wN 850 (by decide), q850])
        (by rw [wN 851 (by decide), q851]) t810 (by rw [t811]; exact h811) (by omega)
        (topok_of Δ lam I c c'' hF t810 hok0 hcurt (Or.inr t813)
          (fun _ => ⟨by rw [w814]; exact hsi, by rw [t815]; exact h815⟩))
      have hcT : cT Δ lam I c'' f0 = samp d x z (c.N 814 + 1) (c.N 815) := by
        unfold cT; rw [t813]; simp only [show (3 : ℕ) ≠ 0 by norm_num,
          show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num, if_false]
        rw [hF.2.2.1, hF.xs_eq, hF.zs_eq, w814, t815]
      have hφT : φT Δ lam κ Ψ c'' f0 =
          κ f0 * itt d x (c.N 814 + 1) (c.N 815) + mm d x (c.N 814 + 1) (c.N 815) * Ψ (f0 + 1) := by
        unfold φT; rw [t813]; simp only [show (3 : ℕ) ≠ 0 by norm_num,
          show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num, if_false]
        rw [hF.2.2.1, hF.xs_eq, w814, t815]
      refine ⟨c'', hdex, r1, ?_, ?_, ?_, ?_, ?_⟩
      · have := wC.1; omega
      · have := wC.2; omega
      · rw [if_neg (by omega)]; unfold Jv; rw [r2, hcT, t811]
      · rw [if_neg (by omega)]; rw [r3, hφT]
      · rw [if_neg (by omega)]
        exact iff_of_true (fun _ _ _ => by rw [t810, ← hf0, hF.2.2.1]; omega) trivial
    ·
      obtain ⟨w, hw⟩ : ∃ w, w = exec I.oracle (fun _ => false) noExt u (.sub 811 14 811) :=
        ⟨_, rfl⟩
      have wN : ∀ r, r ≠ 811 → w.N r = c'.N r := by
        intro r hr
        simp [hw, exec, Config.next, Config.charge, Function.update_apply, hr, uN.1]
      have w811 : w.N 811 = 1 - c.N 811 := by
        simp [hw, exec, Config.next, Config.charge, uN.1, q14, q811]
      have wmem : w.Nm = c'.Nm ∧ w.Lm = c'.Lm ∧ w.Am = c'.Am ∧ w.L = c'.L ∧
          w.result = c'.result := by
        simp [hw, exec, Config.next, Config.charge, uN]
      have wC : CLe 6 V lb c' w := CLe_trans cP (show CLe 1 V lb u w by
        have := exec_cost (O := I.oracle) (ω := fun _ => false) (ξ := noExt) V lb u
          (.sub 811 14 811) (by simp only [OpsLe, uN.1, q14, q811]; omega)
        unfold CLe; rw [hw]; omega)
      have wlab : LabOK lb w := by unfold LabOK; rw [wmem.2.2.2.1, wmem.2.1]; exact hlab'
      have w812 : w.N 812 = fb Δ f0 := by rw [wN 812 (by decide), q812, hA9']
      have w9 : w.N 812 + w.N 9 = fb Δ (c.N 810) := by
        rw [wN 812 (by decide), wN 9 (by decide), q812, q9, hA9'']
      have w814 : w.N 814 = c.N 814 := by rw [wN 814 (by decide), q814]
      have w852 : w.N 852 = (frRs Δ c f0).getD (c.N 814) 0 := by rw [wN 852 (by decide), q852]
      have w848 : w.N 848 = (frSs Δ c f0).getD (c.N 814) 0 := by rw [wN 848 (by decide), q848]
      obtain ⟨p810, p813, -, pN, pNm, pLm, pAm, pres, pC⟩ := FA_push I.oracle w V lb
        (by rw [wN 14 (by decide), q14]) (by rw [w9, hfbt]; omega) (by rw [w812, w814]; omega)
        (by rw [w814]; omega) (by rw [wN 810 (by decide), q810]; omega)
        (by rw [w852, hNmR.symm]; omega) (by rw [w848, hNmS.symm]; omega) wlab
      generalize hzz : fcPush.foldl (exec I.oracle (fun _ => false) noExt) w = zz at p810 p813 pN pNm pLm pAm pres pC
      have hdex : DExec I.oracle noExt fcPost c' (jmpC (jmpC (jmpC (jmpC zz)))) := by
        rw [← hzz, hw, fcPost_eq]
        exact ch4_3 c' q813 q850 q851 (DExec.iteT _ _ _ _ _ hcond'
          (DExec.iteF _ _ _ _ _ (by simp [Cond.holds, Cond.after, Config.charge, (hpk c').1, h1])
            (DExec.seq _ _ _ _ _ (DExec.ins _ _ (by simp))
              (fSeq_dexec fcPush (by simp [fcPush]) _))))
      have cN'' : (jmpC (jmpC (jmpC (jmpC zz)))).N = zz.N := by simp [jmpC, Config.charge]
      have cm'' : (jmpC (jmpC (jmpC (jmpC zz)))).Nm = zz.Nm ∧
          (jmpC (jmpC (jmpC (jmpC zz)))).Lm = zz.Lm ∧ (jmpC (jmpC (jmpC (jmpC zz)))).Am = zz.Am := by
        simp [jmpC, Config.charge]
      have cC : CLe 32 V lb c' (jmpC (jmpC (jmpC (jmpC zz)))) := by
        have e1 := CLe_jmp V lb zz
        have e2 := CLe_jmp V lb (jmpC zz)
        have e3 := CLe_jmp V lb (jmpC (jmpC zz))
        have e4 := CLe_jmp V lb (jmpC (jmpC (jmpC zz)))
        exact CLe_mono (CLe_trans (CLe_trans (CLe_trans (CLe_trans (CLe_trans wC pC) e1) e2) e3) e4)
          (by norm_num)
      generalize hc'' : jmpC (jmpC (jmpC (jmpC zz))) = c'' at hdex cN'' cm'' cC
      have hrf'' : RegFrame bsFac [] c c'' := rf_trans hrf' (rf_dexec bsFac (by decide) hdex)
      have hlab'' : LabOK lb c'' := LabOK_DExec hO hdex hlab'
      have hL : c''.Lm = Function.update c.Lm (fb Δ (c.N 810))
          ((frUs Δ c (c.N 810 - 1)).getD (c.N 814) 0) := by
        have hU : (frUs Δ c f0).getD (c.N 814) 0 = c.Lm (fb Δ f0 + 1 + c.N 814) :=
          FA_getD_Us Δ c f0 (c.N 814) hsi
        rw [cm''.2.1, pLm]
        rw [w9]
        rw [wmem.2.1, qLm]
        rw [w812, w814]
        rw [hU]
      have hN : c''.Nm = Function.update (Function.update (Function.update c.Nm
          (fb Δ (c.N 810 - 1) + 1) (c.N 814 + 1)) (fb Δ (c.N 810) + 4)
            ((frRs Δ c (c.N 810 - 1)).getD (c.N 814) 0)) (fb Δ (c.N 810) + 5)
            ((frSs Δ c (c.N 810 - 1)).getD (c.N 814) 0) := by
        rw [cm''.1, pNm]
        rw [w9]
        rw [wmem.1, qNm]
        rw [w812, w814, w852, w848]
      have hAm'' : c''.Am = c.Am := by rw [cm''.2.2, pAm, wmem.2.2.1, qAm]
      have hj0' : fb Δ j ≤ fb Δ (c.N 810 - 1) := hj0
      have hfbt' : fb Δ (c.N 810) = fb Δ (c.N 810 - 1) + fsz Δ := hfbt
      have hout'' : Out Δ lb j c₀ c'' := out_of hout hrf'' (by
        intro a ha
        refine ⟨?_, ?_, by rw [hAm'']⟩
        · rw [hL, Function.update_of_ne (by omega)]
        · rw [hN, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]) hlab''
      have pR : ∀ r, r ≠ 815 → r ≠ 854 → r ≠ 844 → r ≠ 855 → r ≠ 856 → r ≠ 857 → r ≠ 858 →
          r ≠ 810 → r ≠ 813 → r ≠ 811 → c''.N r = c'.N r := by
        intro r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
        rw [cN'', pN r a1 a2 a3 a4 a5 a6 a7 a8 a9, wN r a10]
      have t811 : c''.N 811 = 1 - c.N 811 := by
        rw [cN'', pN 811 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), w811]
      obtain ⟨i1, i2, i3, i4⟩ := push_abs Δ lam I hs hI κ Ψ lb j c₀ hcur0 c c'' hinv0 hjt h3 hsi
        hout'' hL hN hAm''
        (by rw [pR 800 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), q800])
        (by rw [pR 850 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), q850])
        (by rw [pR 851 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), q851])
        (by rw [cN'', p810, wN 810 (by decide), q810]) (by rw [cN'', p813])
        (by rw [t811]; omega)
      refine ⟨c'', hdex, i1, ?_, ?_, ?_, ?_, ?_⟩
      · have := cC.1; omega
      · have := cC.2; omega
      · rw [if_pos h1]; unfold Jv; rw [i3, t811]
      · rw [if_pos h1]; exact i4
      · rw [if_pos h1]; exact iff_of_true i2 trivial
  · intro _
    refine ⟨fun _ => trivial, fun _ => trivial, ?_, ?_⟩
    · have hcT : cT Δ lam I c f0 = samp d x z (c.N 814) (c.N 815) := by
        unfold cT; rw [h3]; simp only [show (3 : ℕ) ≠ 0 by norm_num,
          show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num, if_false]
        rfl
      have hstep := samp_step hg (c.N 814) (c.N 815) hsi
      unfold Jv; rw [hxv, Pi_top Δ lam I j c hjt, ← hf0, hcT, sgn_flip _ h811]
      linear_combination (sgn (c.N 811) * P / 2) * hstep
    · have hφT : φT Δ lam κ Ψ c f0 =
          κ f0 * itt d x (c.N 814) (c.N 815) + mm d x (c.N 814) (c.N 815) * Ψ (f0 + 1) := by
        unfold φT; rw [h3]; simp only [show (3 : ℕ) ≠ 0 by norm_num,
          show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num, if_false]
        rfl
      have h1' := itt_step hg (c.N 814) (c.N 815) hsi
      have h2' := mm_step hg (c.N 814) (c.N 815) hsi
      have hΨ : Ψ (c.N 810) = Ψ (f0 + 1) := by rw [hf0]; congr 1; omega
      rw [hxv, Phi_top Δ lam κ Ψ j c hjt, ← hf0, hφT, hΨ]
      apply le_of_eq
      linear_combination κ f0 * h1' + Ψ (f0 + 1) * h2'

end SampLt

end FAC
end HCLS

end


