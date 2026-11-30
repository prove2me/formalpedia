-- Prove2me | Definitions.hex_a2.hex_72.Def_CMatch_P1B
-- name    : CMatch_P1B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:16:31.771052+00:00
-- url     : https://prove2.me/theorems/a27244be-869e-5bf2-88d9-8e97e8ca83fe
-- title:
--   Catalytic matching: Phase 1 (part 2: forward pass and restoration)
-- statement:
--   Phase 1: scans catalyst blocks as candidate Tutte evaluations; a block without improvement has rank $2\nu$ (Geelen); a block with an improvement is compressed using the unique-exception Lemmas 3.5/3.6; if all blocks compress, Geelen local search runs in the freed space. Includes the exact restoration of the region. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_18.hex_79.Def_CMatch_P1A

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def fwdBody (L : LibOps) (I : ImpOps) (tb : ℕ) : Prog NR :=
  .seq (blkAddr L tb) (.seq (opsP (setOps Rsb RB RB true))
    (.seq (I.findImp (rg tb) (rg (tb + 1)) (rg (tb + 2)) (rg (tb + 3)) (rg (tb + 4)) (tbc tb))
      (.ite (.zero (rg tb)) (.op (.mov Rstar Rr)) (compressP L tb))))
structure Ctx (x : List Bool) (w n : ℕ) (G : SimpleGraph (Fin n)) (d b0 : ℕ) (s0 : St NR) : Prop where
  hx : x = graphBits G
  std : StdPre x w n s0
  hd : d ≤ n
  hfit : b0 + p1Size n ≤ gEB n
structure FInv (x : List Bool) (w n tb d b0 : ℕ) (s0 s : St NR) : Prop where
  base : Base x w n tb d b0 s0 s
  le : s.reg Rr ≤ gS n
  st : s.reg Rstar = gS n ∨
    (s.reg Rstar = s.reg Rr ∧ s.reg Rr < gS n ∧ NoImp x s.cat n (blkP n d b0 (s.reg Rr)))
  comp : ∀ r, r < s.reg Rr → CompOK x n d b0 s0.cat s.cat r
  rest : ∀ i, ¬ (b0 ≤ i ∧ i < b0 + s.reg Rr * gBS n) → s.cat.getD i false = s0.cat.getD i false
def compCost (C w : ℕ) : ℕ :=
  3 + (libC C w + (libC C w + (1 + (libC C w + (libC C w + (2 + (libC C w + (1 + (libC C w + 1)))))))))
theorem cost_fwdBody (n L C w : ℕ) (hn : 1 ≤ n) :
    (libC C w + 1) + (12 + (pc n L C w 26 + (compCost C w + 1))) ≤ pc n L C w 27 := by
  have h1 := libC_le n L C w hn
  have h2 := pc_mono n L C w (show 2 ≤ 26 by norm_num)
  have h3 : 30 * pc n L C w 26 ≤ pc n L C w 27 := pc_absorb n L C w hn 26 30 (by norm_num)
  have h4 := pc_pos n L C w 26
  unfold compCost; omega
theorem compOK_compC_other {x : List Bool} {n d b0 : ℕ} {c0 c : List Bool} {r r' e k u : ℕ}
    (he : e < gS n) (hr' : r' < r) (hc : CompOK x n d b0 c0 c r') :
    CompOK x n d b0 c0 (compC n c (bbase n b0 r) e k u) r' := by
  apply CompOK_congr _ hc
  intro i _ hi2 _
  apply compC_out n c _ e k u i he
  left
  have : (r' + 1) * gBS n ≤ r * gBS n := Nat.mul_le_mul_right _ hr'
  unfold bbase at *; rw [add_mul] at this; omega
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {I : ImpOps}
  (H : Hyp L E R ent1 ent2 I) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include H htb htb2
theorem fwd_step {n : ℕ} {G : SimpleGraph (Fin n)} {d b0 : ℕ} {s0 : St NR} (hC : Ctx x w n G d b0 s0)
    (s : St NR) (hI : FInv x w n tb d b0 s0 s) (hc : (Cond.lt Rr Rstar).eval x s = true) :
    Terminates x w (fwdBody L I tb) s
      (fun s' => FInv x w n tb d b0 s0 s' ∧ s'.reg Rstar - s'.reg Rr < s.reg Rstar - s.reg Rr)
      (pc n x.length s0.cat.length w 27) := by
  have hn : 1 ≤ n := hC.std.1
  set C := s0.cat.length with hCdef
  have hlen : s.cat.length = C := hI.base.len
  simp only [Cond.eval, decide_eq_true_eq] at hc
  have hstar : s.reg Rstar = gS n := by
    rcases hI.st with h | ⟨h, _, _⟩
    · exact h
    · omega
  obtain ⟨r, hr⟩ : ∃ r, s.reg Rr = r := ⟨_, rfl⟩
  have hrS : r < gS n := by omega
  have hIrest : ∀ i, ¬ (b0 ≤ i ∧ i < b0 + r * gBS n) → s.cat.getD i false = s0.cat.getD i false := by
    rw [← hr]; exact hI.rest
  have hIcomp : ∀ r', r' < r → CompOK x n d b0 s0.cat s.cat r' := by rw [← hr]; exact hI.comp
  have hstd := hI.base.std
  have hEB := EB_le hstd
  have hfitr := blk_fit (b0 := b0) hrS
  have hfitC : bbase n b0 r + gBS n ≤ C := by have := hC.hfit; unfold p1Size at *; omega
  refine Terminates.mono ?_ (fun _ h => h) (cost_fwdBody n x.length C w hn)
  refine Terminates.seq ((blkAddr_spec H.hL htb htb2 hI.base hr hrS hC.hfit).mono (fun _ h => h)
    (le_of_eq (by rw [hlen]))) (fun s1 h1 => ?_)
  obtain ⟨k1sb, h1c, h1s⟩ := h1
  have hb1 := hI.base.stp h1s (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have k1B : s1.reg RB = gB n := hb1.std.2.2.1.2.2.2.2.1
  refine Terminates.seq (setOps_spec htb hC.hd hb1 Rsb RB RB true (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])))
    (fun s2 h2 => ?_)
  obtain ⟨hBM, h2c, h2s⟩ := h2
  rw [k1sb, k1B] at hBM
  have hBM' : BMode s2 (bP n d b0 r 0 (s1.reg RPi) 0 0 (s1.reg RZu)) := hBM
  have hb2 := hb1.stp h2s setL_okw
  have hwb := wide_b hb2.std.2.2.2.2.2.2
  have hpar : OParOK n w (opar s2) :=
    oparOK_of hBM' (bP_ok hC.hd hwb hrS hC.hfit (by norm_num) (by norm_num) (by positivity))
  have hnrm : nrm (opar s2) = nrm (blkP n d b0 r) := (nrm_opar hBM').trans (nrm_bP0 _ _ _ _ _ _ _)
  have hpe : (opar s2).pe = 0 := hBM'.2.2.2.2.2.2.1
  have hz : (opar s2).zf = 0 := hBM'.2.2.2.2.2.2.2.2.2.1
  refine Terminates.seq ((w_findImp H htb htb2 hb2.std hpar hpe hz).mono (fun _ h => h)
    (le_of_eq (by rw [h2c, h1c, hlen]))) (fun s3 h3 => ?_)
  obtain ⟨hImp, h3c, h3s⟩ := h3
  have hb3 := hb2.stp h3s (by simp)
  have hc3 : s3.cat = s.cat := by rw [h3c, h2c, h1c]
  have a13 := (h1s.trans h2s).trans h3s
  have k3r : s3.reg Rr = r := by rw [a13.get Rr (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hr]
  have k3st : s3.reg Rstar = gS n := by rw [a13.get Rstar (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hstar]
  have k3sb : s3.reg Rsb = bbase n b0 r := by
    rw [(h2s.trans h3s).get Rsb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1sb]
  have hag : ∀ i, bbase n b0 r ≤ i → i < bbase n b0 r + gBS n → s2.cat.getD i false = s0.cat.getD i false := by
    intro i hi1 _
    rw [h2c, h1c]; apply hIrest; unfold bbase at hi1; omega
  refine Terminates.ite (fun hz0 => ?_) (fun hz1 => ?_)
  · 
    simp only [Cond.eval, beq_iff_eq] at hz0
    have hno : NoImp x s.cat n (blkP n d b0 r) := by
      rcases hImp with ⟨_, hno⟩ | ⟨hf1, _⟩
      · have := (noImp_iff x _ n _ _ hnrm).1 hno; rw [h2c, h1c] at this; exact this
      · rw [hz0] at hf1; exact absurd hf1 (by norm_num)
    refine Terminates.op ?_ (by unfold compCost; omega)
    have hop := stp_op (L := [Rstar]) htb (.mov Rstar Rr) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h3s.rok h3s.hok
    have hb4 := hb3.stp hop.1 (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    have k4r : (Op.sem x w (.mov Rstar Rr) s3).reg Rr = r := by
      rw [hop.1.get Rr (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k3r]
    have k4s : (Op.sem x w (.mov Rstar Rr) s3).reg Rstar = r := by
      simp only [Op.sem, setReg_reg, if_true, k3r]
    have hc4 : (Op.sem x w (.mov Rstar Rr) s3).cat = s.cat := by rw [hop.2, hc3]
    refine ⟨⟨hb4, by rw [k4r]; omega, Or.inr ⟨by rw [k4s, k4r], by rw [k4r]; exact hrS, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [k4r, hc4]; exact hno
    · rw [k4r, hc4]; exact hIcomp
    · rw [k4r, hc4]; exact hIrest
    · rw [k4s, k4r, hstar, hr]; omega
  · 
    simp only [Cond.eval, beq_eq_false_iff_ne, ne_eq] at hz1
    obtain ⟨hcf, he1, he2, hk1⟩ := fwd_xfer H.hB G hC.hx hC.hd hag hnrm hz hImp hz1
    refine (compress_spec H.hL htb htb2 hb3 k3sb rfl rfl rfl he2 k3r hrS
      (by rw [h3c, h2c, h1c, hlen]; exact hfitC)).mono ?_ (le_of_eq (by rw [h3c, h2c, h1c, hlen]; rfl))
    rintro s4 ⟨h4c, k4r, h4s⟩
    have hb4 := hb3.stp h4s (by simp only [compL, List.mem_cons, List.not_mem_nil, or_false]
                                rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    have k4s : s4.reg Rstar = gS n := by rw [h4s.get Rstar (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k3st]
    rw [hc3] at h4c
    refine ⟨⟨hb4, by rw [k4r]; omega, Or.inl k4s, ?_, ?_⟩, by rw [k4s, k4r, hstar, hr]; omega⟩
    · intro r' hr'
      rw [k4r] at hr'
      rw [h4c]
      rcases Nat.lt_or_ge r' r with h | h
      · exact compOK_compC_other he2 h (hIcomp r' h)
      · have : r' = r := by omega
        subst this
        refine compC_ok (by rw [hlen]; exact hfitC) ?_ hcf he1 he2 hk1
        intro i hi1 _
        apply hIrest; unfold bbase at hi1; omega
    · intro i hi
      rw [k4r, add_mul, one_mul] at hi
      rw [h4c, compC_out n _ _ _ _ _ i he2 (by unfold bbase; omega)]
      apply hIrest; omega
end
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
structure FOut (x : List Bool) (n d b0 : ℕ) (s0 s1 : St NR) : Prop where
  rstar : s1.reg Rstar ≤ gS n
  rd : s1.reg Rd = d
  comp : ∀ r, r < s1.reg Rstar → CompOK x n d b0 s0.cat s1.cat r
  rest : ∀ i, b0 + s1.reg Rstar * gBS n ≤ i → i < b0 + p1Size n → s1.cat.getD i false = s0.cat.getD i false
def goodFin (L : LibOps) (R : RankOps) (ent1 : EntCode) (tb : ℕ) : Prog NR :=
  .seq (blkAddr L tb) (.seq (opsP (setOps Rsb RB RB true)) (.seq (R.rank ent1 oScr (rg tb) (tbc tb))
    (opsP [.mov P1Rank (rg tb), .mov P1Sb Rsb, .mov P1St RB, .mov P1Sw RB, .clr P1Sp, .inc P1Sp])))
def p1L : List Reg := [P1Rank, P1Sb, P1St, P1Sw, P1Sp]
theorem p1L_okw : ∀ q ∈ p1L, OkW q := by
  simp only [p1L, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl) <;> (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
theorem cost_good (n L C w : ℕ) (hn : 1 ≤ n) :
    (libC C w + 1) + (12 + (pc n L C w 12 + 6)) ≤ pc n L C w 13 := by
  have h1 := libC_le n L C w hn
  have h2 := pc_mono n L C w (show 2 ≤ 12 by norm_num)
  have h3 : 30 * pc n L C w 12 ≤ pc n L C w 13 := pc_absorb n L C w hn 12 30 (by norm_num)
  have h4 := pc_pos n L C w 12
  omega
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {I : ImpOps}
  (H : Hyp L E R ent1 ent2 I) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include H htb htb2
theorem goodFin_spec {n : ℕ} {G : SimpleGraph (Fin n)} {d b0 : ℕ} {s0 : St NR} (hC : Ctx x w n G d b0 s0)
    (hD : s0.reg RDd = d) (hN : s0.reg RDim = n + d)
    (s : St NR) (hI : FInv x w n tb d b0 s0 s) {r : ℕ} (hr : s.reg Rr = r) (hrs : s.reg Rstar = r)
    (hrS : r < gS n) (hno : NoImp x s.cat n (blkP n d b0 r)) :
    Terminates x w (goodFin L R ent1 tb) s
      (fun s' => P1Post G x w d b0 tb s0 s' ∧ FOut x n d b0 s0 s')
      (pc n x.length s0.cat.length w 13) := by
  have hn : 1 ≤ n := hC.std.1
  set C := s0.cat.length with hCdef
  have hlen : s.cat.length = C := hI.base.len
  have hIrest : ∀ i, ¬ (b0 ≤ i ∧ i < b0 + r * gBS n) → s.cat.getD i false = s0.cat.getD i false := by
    rw [← hr]; exact hI.rest
  have hIcomp : ∀ r', r' < r → CompOK x n d b0 s0.cat s.cat r' := by rw [← hr]; exact hI.comp
  have hfitr := blk_fit (b0 := b0) hrS
  refine Terminates.mono ?_ (fun _ h => h) (cost_good n x.length C w hn)
  refine Terminates.seq ((blkAddr_spec H.hL htb htb2 hI.base hr hrS hC.hfit).mono (fun _ h => h)
    (le_of_eq (by rw [hlen]))) (fun s1 h1 => ?_)
  obtain ⟨k1sb, h1c, h1s⟩ := h1
  have hb1 := hI.base.stp h1s (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have k1B : s1.reg RB = gB n := hb1.std.2.2.1.2.2.2.2.1
  refine Terminates.seq (setOps_spec htb hC.hd hb1 Rsb RB RB true (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])))
    (fun s2 h2 => ?_)
  obtain ⟨hBM, h2c, h2s⟩ := h2
  rw [k1sb, k1B] at hBM
  have hBM' : BMode s2 (bP n d b0 r 0 (s1.reg RPi) 0 0 (s1.reg RZu)) := hBM
  have hb2 := hb1.stp h2s setL_okw
  have hwb := wide_b hb2.std.2.2.2.2.2.2
  have hpar : OParOK n w (opar s2) :=
    oparOK_of hBM' (bP_ok hC.hd hwb hrS hC.hfit (by norm_num) (by norm_num) (by positivity))
  have hnrm : nrm (opar s2) = nrm (blkP n d b0 r) := (nrm_opar hBM').trans (nrm_bP0 _ _ _ _ _ _ _)
  refine Terminates.seq ((w_rank H htb htb2 hb2.std hpar).mono (fun _ h => h)
    (le_of_eq (by rw [h2c, h1c, hlen]))) (fun s3 h3 => ?_)
  obtain ⟨h3v, h3c, h3s⟩ := h3
  have hb3 := hb2.stp h3s (by simp)
  have hc3 : s3.cat = s.cat := by rw [h3c, h2c, h1c]
  have hg : (M1 x s.cat n (blkP n d b0 r)).rank = 2 * matchingNumber (dummyG G d) :=
    good_rank H.hB H.hGL G x s.cat (blkP n d b0 r) (cP_std _ _ _ _ _ _ hC.hd)
      (by simp only [blkP, cP, gN2]; have := hC.hd; omega)
      (by simp only [blkP, cP, gY, gN2]; have := hC.hd; omega) hC.hx hno
  rw [h2c, h1c, rank_of_nrm x _ n _ _ hnrm, hg] at h3v
  have a13 := (h1s.trans h2s).trans h3s
  have k3sb : s3.reg Rsb = bbase n b0 r := by
    rw [(h2s.trans h3s).get Rsb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1sb]
  have k3B : s3.reg RB = gB n := hb3.std.2.2.1.2.2.2.2.1
  have k3r : s3.reg Rstar = r := by rw [a13.get Rstar (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hrs]
  refine stp_opsP (L := p1L) htb _ s3 (by simp only [p1L]; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hb3.std.2.2.2.1 hb3.std.2.2.2.2.1 ?_
  intro h4s h4c
  set s4 := runOps x w [.mov P1Rank (rg tb), .mov P1Sb Rsb, .mov P1St RB, .mov P1Sw RB, .clr P1Sp,
    .inc P1Sp] s3 with hs4
  have hb4 := hb3.stp h4s p1L_okw
  have hc4 : s4.cat = s.cat := by rw [h4c, hc3]
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hne : rg tb ≠ P1Rank ∧ rg tb ≠ P1Sb ∧ rg tb ≠ P1St ∧ rg tb ≠ P1Sw := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (by simpa using tb_ne htb htb2 0 (by norm_num) _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])))
  obtain ⟨n1, n2, n3, n4⟩ := hne
  have v1 : s4.reg P1Rank = 2 * matchingNumber (dummyG G d) := by
    rw [hs4]; simp only [runOps, Op.sem, setReg_reg, n1, n2, n3, n4, if_true, if_false]
    simp (config := { decide := true }) only [P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_inj, Nat.reduceMod, if_false]
    exact h3v
  have v2 : s4.reg P1Sb = bbase n b0 r ∧ s4.reg P1St = gB n ∧ s4.reg P1Sw = gB n ∧ s4.reg P1Sp = 1 := by
    rw [hs4]; simp only [runOps, Op.sem, setReg_reg, n1, n2, n3, n4, if_true, if_false]
    simp (config := { decide := true }) only [P1Rank, P1Sb, P1St, P1Sw, P1Sp, Rsb, RB, rg_inj, Nat.reduceMod,
      if_false, if_true] at k3sb k3B ⊢
    rw [k3sb, k3B, zero_add, Nat.mod_eq_of_lt hw1]; simp
  obtain ⟨v2a, v2b, v2c, v2d⟩ := v2
  have v3 : s4.reg Rstar = r := by rw [h4s.get Rstar (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k3r]
  have hP : nrm (p1Src s4 { opar s0 with pe := 0, zf := 0, mf := 0 }) = nrm (blkP n d b0 r) := by
    simp [nrm, p1Src, opar, blkP, cP, v2a, v2b, v2c, v2d, hD, hN]
  refine ⟨⟨v1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb4.fr, hb4.rb, hb4.out, hb4.std.2.2.2.1, hb4.std.2.2.2.2.1⟩,
    ⟨by rw [v3]; omega, hb4.rd, ?_, ?_⟩⟩
  · rw [rank_of_nrm x _ n _ _ hP, hc4, hg]
  · simp [p1Src, v2c]
  · simp [p1Src, v2d]
  · intro e he
    simp only [p1Src, v2a, v2b, v2c]
    have := slot_le n e he; unfold bbase at *; omega
  · intro i j _ _
    simp only [aV, p1Src, v2a, v2b, v2c, v2d, ne_eq, not_true_eq_false, false_and, if_false, srcV]
    have := bitsVal_lt s4.cat (gB n) (bbase n b0 r + (i * gN2 n + j) * gB n)
    omega
  · rw [hb4.len]
  · intro i hi
    rw [hc4]; apply hIrest
    have : r * gBS n ≤ gS n * gBS n := Nat.mul_le_mul_right _ hrS.le
    unfold p1Size at hi; omega
  · rw [v3, hc4]; exact hIcomp
  · intro i hi1 _
    rw [v3] at hi1; rw [hc4]; apply hIrest; omega
end
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def badFin (I : ImpOps) (tb : ℕ) : Prog NR :=
  .seq (opsP [.mov Rt P1Base, .add Rt R4Lg]) (.seq (opsP (setOps Rt RBS R4Lg false))
    (.seq (I.gls (rg tb) (tbc tb))
      (opsP [.mov P1Rank (rg tb), .mov P1Sb Rt, .mov P1St RBS, .mov P1Sw R4Lg, .clr P1Sp])))
theorem word_disj {n b0 r e i : ℕ} (hr : r < gS n) (he : e < gS n)
    (hi1 : bbase n b0 r ≤ i) (hi2 : i < bbase n b0 r + gBS n)
    (hi3 : ¬ (bbase n b0 r + 3 * gLg n ≤ i ∧ i < bbase n b0 r + gB n)) :
    ¬ (b0 + 4 * gLg n + e * gBS n ≤ i ∧ i < b0 + 4 * gLg n + e * gBS n + 4 * gLg n) := by
  rintro ⟨h1, h2⟩
  have hb : 8 * gLg n = gB n := rfl
  have hbs := slot_le n 0 (by omega)
  unfold bbase at *
  rcases Nat.lt_trichotomy e r with h | rfl | h
  · have : (e + 1) * gBS n ≤ r * gBS n := Nat.mul_le_mul_right _ h
    rw [add_mul] at this; omega
  · omega
  · have : (r + 1) * gBS n ≤ e * gBS n := Nat.mul_le_mul_right _ h
    rw [add_mul] at this; omega
theorem cost_bad (n L C w : ℕ) (hn : 1 ≤ n) :
    2 + (12 + (pc n L C w 32 + 5)) ≤ pc n L C w 33 := by
  have h3 : 30 * pc n L C w 32 ≤ pc n L C w 33 := pc_absorb n L C w hn 32 30 (by norm_num)
  have h4 := pc_pos n L C w 32
  omega
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {I : ImpOps}
  (H : Hyp L E R ent1 ent2 I) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include H htb htb2
theorem badFin_spec {n : ℕ} {G : SimpleGraph (Fin n)} {d b0 : ℕ} {s0 : St NR} (hC : Ctx x w n G d b0 s0)
    (hD : s0.reg RDd = d) (hN : s0.reg RDim = n + d)
    (s : St NR) (hI : FInv x w n tb d b0 s0 s) (hr : s.reg Rr = gS n) (hrs : s.reg Rstar = gS n) :
    Terminates x w (badFin I tb) s
      (fun s' => P1Post G x w d b0 tb s0 s' ∧ FOut x n d b0 s0 s')
      (pc n x.length s0.cat.length w 33) := by
  have hn : 1 ≤ n := hC.std.1
  set C := s0.cat.length with hCdef
  have hlen : s.cat.length = C := hI.base.len
  have hIrest : ∀ i, ¬ (b0 ≤ i ∧ i < b0 + gS n * gBS n) → s.cat.getD i false = s0.cat.getD i false := by
    rw [← hr]; exact hI.rest
  have hIcomp : ∀ r', r' < gS n → CompOK x n d b0 s0.cat s.cat r' := by rw [← hr]; exact hI.comp
  have hstd := hI.base.std
  have hEB := EB_le hstd
  have hW := hstd.2.2.2.2.2.2
  have h2C := two_C hW
  have hwb := wide_b hW
  have hb8 : 8 * gLg n = gB n := rfl
  have hbs := slot_le n 0 (by unfold gS gN2; positivity)
  have hreg : b0 + p1Size n ≤ C := by have := hC.hfit; omega
  have hp1 : gBS n ≤ p1Size n := by
    unfold p1Size; exact Nat.le_mul_of_pos_left _ (by unfold gS gN2; positivity)
  refine Terminates.mono ?_ (fun _ h => h) (cost_bad n x.length C w hn)
  refine Terminates.seq (stp_opsP (L := [Rt]) htb [.mov Rt P1Base, .add Rt R4Lg] s (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    hstd.2.2.2.1 hstd.2.2.2.2.1
    (Q := fun s1 => s1.reg Rt = b0 + 4 * gLg n ∧ s1.cat = s.cat ∧ Stp x w tb [Rt] s s1) ?_) (fun s1 h1 => ?_)
  · intro hS hc
    refine ⟨?_, hc, hS⟩
    have k1 : s.reg P1Base = b0 := hI.base.rb
    have k2 : s.reg R4Lg = 4 * gLg n := hstd.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [runOps, Op.sem, setReg_reg, if_true]
    simp (config := { decide := true }) only [Rt, R4Lg, P1Base, rg_inj, Nat.reduceMod, if_false] at k1 k2 ⊢
    rw [k1, k2, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨k1t, h1c, h1s⟩ := h1
  have hb1 := hI.base.stp h1s (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have k1BS : s1.reg RBS = gBS n := hb1.std.2.2.1.2.2.2.2.2.1
  have k14 : s1.reg R4Lg = 4 * gLg n := hb1.std.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine Terminates.seq (setOps_spec htb hC.hd hb1 Rt RBS R4Lg false (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])))
    (fun s2 h2 => ?_)
  obtain ⟨hBM, h2c, h2s⟩ := h2
  rw [k1t, k1BS, k14] at hBM
  have hb2 := hb1.stp h2s setL_okw
  have hpar : OParOK n w (opar s2) := oparOK_of hBM (wdsP_ok hC.hd hwb hC.hfit)
  have hpe : (opar s2).pe = 0 := hBM.2.2.2.2.2.2.1
  have hz : (opar s2).zf = 0 := hBM.2.2.2.2.2.2.2.2.2.1
  have hsp : (opar s2).sp = 0 := hBM.2.2.2.2.2.1
  have hsw : (opar s2).sw = 4 * gLg n := hBM.2.2.2.2.1
  have hsb : (opar s2).sb = b0 + 4 * gLg n := hBM.2.2.1
  have hst : (opar s2).st = gBS n := hBM.2.2.2.1
  have hd2 : (opar s2).d = d := hBM.2.1
  have hN2 : (opar s2).N = n + d := hBM.1
  have hmf : (opar s2).mf = 0 := hBM.2.2.2.2.2.2.2.2.2.2.2.1
  refine Terminates.seq ((w_gls H htb htb2 G hC.hx hb2.std hpar hpe hz hsp (by rw [hsw]; omega)
    ⟨by rw [hsw, hst]; omega, fun h => absurd hmf h⟩).mono (fun _ h => h)
    (le_of_eq (by rw [h2c, h1c, hlen]))) (fun s3 h3 => ?_)
  obtain ⟨hOS, haV, h3v, h3r, h3s⟩ := h3
  rw [hd2] at h3v h3r
  rw [kG_true G d _ (keepM_true _ _ _ hmf)] at h3v h3r
  have hb3 := hb2.stp h3s (by simp)
  rw [h2c, h1c] at hOS
  have hout : ∀ i, (∀ e, e < gS n → ¬ (b0 + 4 * gLg n + e * gBS n ≤ i ∧
      i < b0 + 4 * gLg n + e * gBS n + 4 * gLg n)) → s3.cat.getD i false = s.cat.getD i false := by
    intro i hi; apply hOS.2; rw [hsb, hst, hsw]; exact hi
  have a13 := (h1s.trans h2s).trans h3s
  have k3t : s3.reg Rt = b0 + 4 * gLg n := by rw [(h2s.trans h3s).get Rt (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1t]
  have k3BS : s3.reg RBS = gBS n := hb3.std.2.2.1.2.2.2.2.2.1
  have k34 : s3.reg R4Lg = 4 * gLg n := hb3.std.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2
  have k3r : s3.reg Rstar = gS n := by rw [a13.get Rstar (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hrs]
  refine stp_opsP (L := p1L) htb _ s3 (by simp only [p1L]; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hb3.std.2.2.2.1 hb3.std.2.2.2.2.1 ?_
  intro h4s h4c
  set s4 := runOps x w [.mov P1Rank (rg tb), .mov P1Sb Rt, .mov P1St RBS, .mov P1Sw R4Lg, .clr P1Sp] s3
    with hs4
  have hb4 := hb3.stp h4s p1L_okw
  have hne : rg tb ≠ P1Rank ∧ rg tb ≠ P1Sb ∧ rg tb ≠ P1St ∧ rg tb ≠ P1Sw := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (by simpa using tb_ne htb htb2 0 (by norm_num) _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])))
  obtain ⟨n1, n2, n3, n4⟩ := hne
  have v1 : s4.reg P1Rank = 2 * matchingNumber (dummyG G d) := by
    rw [hs4]; simp only [runOps, Op.sem, setReg_reg, n1, n2, n3, n4, if_true, if_false]
    simp (config := { decide := true }) only [P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_inj, Nat.reduceMod, if_false]
    exact h3v
  have v2 : s4.reg P1Sb = b0 + 4 * gLg n ∧ s4.reg P1St = gBS n ∧ s4.reg P1Sw = 4 * gLg n ∧
      s4.reg P1Sp = 0 := by
    rw [hs4]; simp only [runOps, Op.sem, setReg_reg, n1, n2, n3, n4, if_true, if_false]
    simp (config := { decide := true }) only [P1Rank, P1Sb, P1St, P1Sw, P1Sp, Rt, RBS, R4Lg, rg_inj,
      Nat.reduceMod, if_false, if_true] at k3t k3BS k34 ⊢
    exact ⟨k3t, k3BS, k34, trivial⟩
  obtain ⟨v2a, v2b, v2c, v2d⟩ := v2
  have v3 : s4.reg Rstar = gS n := by rw [h4s.get Rstar (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k3r]
  have hP : nrm (p1Src s4 { opar s0 with pe := 0, zf := 0, mf := 0 }) = nrm (opar s2) := by
    rw [nrm_opar hBM]; simp [nrm, p1Src, opar, uP, v2a, v2b, v2c, v2d, hD, hN]
  have hc4 : s4.cat = s3.cat := h4c
  have hwordreg : ∀ e, e < gS n → b0 ≤ b0 + 4 * gLg n + e * gBS n ∧
      b0 + 4 * gLg n + e * gBS n + 4 * gLg n ≤ b0 + p1Size n := by
    intro e he
    have : (e + 1) * gBS n ≤ gS n * gBS n := Nat.mul_le_mul_right _ he
    unfold p1Size; rw [add_mul] at this; omega
  refine ⟨⟨v1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb4.fr, hb4.rb, hb4.out, hb4.std.2.2.2.1, hb4.std.2.2.2.2.1⟩,
    ⟨by rw [v3], hb4.rd, ?_, ?_⟩⟩
  · rw [rank_of_nrm x _ n _ _ hP, hc4]; exact h3r
  · simp only [p1Src, v2c]; omega
  · simp [p1Src, v2d]
  · intro e he; simp only [p1Src, v2a, v2b, v2c]; exact hwordreg e he
  · intro i j hi hj
    rw [← aV_nrm, hP, aV_nrm, hc4]
    have hY : gY n ≤ 2 ^ gB n := by have := N_le_b n (2 * n) le_rfl; unfold gY gN2; omega
    have := haV i j (by rw [hN2]; exact hi) (by rw [hN2]; exact hj)
    exact ⟨this.1, this.2.trans hY⟩
  · rw [hb4.len]
  · intro i hi
    rw [hc4, hout i (fun e he hh => by have := hwordreg e he; omega)]
    apply hIrest; unfold p1Size at hi; omega
  · rw [v3]; intro r hr'
    apply CompOK_congr _ (hIcomp r hr')
    intro i hi1 hi2 hi3
    rw [hc4]; exact hout i (fun e he => word_disj hr' he hi1 hi2 hi3)
  · intro i hi1 hi2
    rw [v3] at hi1; unfold p1Size at hi2; omega
end
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def fwdP (L : LibOps) (I : ImpOps) (R : RankOps) (ent1 : EntCode) (tb : ℕ) : Prog NR :=
  .seq (opsP [.mov Rd RDd, .mov Rstar RS, .clr Rr])
    (.seq (.loop (.lt Rr Rstar) (fwdBody L I tb))
      (.ite (.lt Rstar RS) (goodFin L R ent1 tb) (badFin I tb)))
theorem cost_fwd (n L C w : ℕ) (hn : 1 ≤ n) :
    3 + ((gS n + 1) * (pc n L C w 27 + 1) + (pc n L C w 33 + 1)) ≤ pc n L C w 35 := by
  have hS : gS n + 1 ≤ pc n L C w 1 := by
    have := S_lt n; have := lg_le_b n; have := le_pc1_b n L C w; omega
  have h27 : pc n L C w 27 + 1 ≤ 2 * pc n L C w 27 := by have := pc_pos n L C w 27; omega
  have hm : (gS n + 1) * (pc n L C w 27 + 1) ≤ pc n L C w 1 * (2 * pc n L C w 27) :=
    Nat.mul_le_mul hS h27
  have h28 : pc n L C w 1 * pc n L C w 27 = pc n L C w 28 := by rw [← pc_add]
  have h33 : 30 * pc n L C w 33 ≤ pc n L C w 34 := pc_absorb n L C w hn 33 30 (by norm_num)
  have h34 : 30 * pc n L C w 34 ≤ pc n L C w 35 := pc_absorb n L C w hn 34 30 (by norm_num)
  have m1 := pc_mono n L C w (show 28 ≤ 33 by norm_num)
  have m2 := pc_pos n L C w 33
  have : pc n L C w 1 * (2 * pc n L C w 27) = 2 * pc n L C w 28 := by rw [← h28]; ring
  omega
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {I : ImpOps}
  (H : Hyp L E R ent1 ent2 I) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include H htb htb2
theorem fwd_main {n : ℕ} {G : SimpleGraph (Fin n)} {d b0 : ℕ} {s0 : St NR} (hC : Ctx x w n G d b0 s0)
    (hD : s0.reg RDd = d) (hN : s0.reg RDim = n + d) (hb0 : s0.reg P1Base = b0) :
    Terminates x w (fwdP L I R ent1 tb) s0
      (fun s1 => P1Post G x w d b0 tb s0 s1 ∧ FOut x n d b0 s0 s1)
      (pc n x.length s0.cat.length w 35) := by
  have hn : 1 ≤ n := hC.std.1
  have hstd := hC.std
  refine Terminates.mono ?_ (fun _ h => h) (cost_fwd n x.length s0.cat.length w hn)
  refine Terminates.seq (stp_opsP (L := [Rd, Rstar, Rr]) htb [.mov Rd RDd, .mov Rstar RS, .clr Rr] s0
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hstd.2.2.2.1 hstd.2.2.2.2.1 (Q := FInv x w n tb d b0 s0) ?_) (fun s1 h1 => ?_)
  · intro hS hc
    have hRS : s0.reg RS = gS n := hstd.2.2.1.2.2.1
    have vals : (runOps x w [.mov Rd RDd, .mov Rstar RS, .clr Rr] s0).reg Rd = d ∧
        (runOps x w [.mov Rd RDd, .mov Rstar RS, .clr Rr] s0).reg Rstar = gS n ∧
        (runOps x w [.mov Rd RDd, .mov Rstar RS, .clr Rr] s0).reg Rr = 0 := by
      simp only [runOps, Op.sem, setReg_reg, if_true]
      simp (config := { decide := true }) only [Rd, RDd, Rstar, RS, Rr, rg_inj, Nat.reduceMod, if_false,
        if_true] at hD hRS ⊢
      exact ⟨hD, hRS, trivial⟩
    obtain ⟨v1, v2, v3⟩ := vals
    set s := runOps x w [.mov Rd RDd, .mov Rstar RS, .clr Rr] s0 with hs
    have hlo : ∀ q : Reg, q.val < 16 → s.reg q = s0.reg q := fun q hq =>
      hS.lo q (by omega) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl) <;> simp [Rd, Rstar, Rr, rg_val'] at hq)
    obtain ⟨h1, h2, hG, hR, hH, hU, hW⟩ := hstd
    have hstd' : StdPre x w n s := by
      refine ⟨h1, h2, ?_, hS.rok, hS.hok, by rw [hS.len]; exact hU, by rw [hS.len]; exact hW⟩
      have hg : ∀ k, k < 16 → s.reg (rg k) = s0.reg (rg k) := fun k hk => hlo _ (by rw [rg_val']; omega)
      unfold Globals at *
      unfold RN RN2 RS RLg RB RBS RK Rs REB RY RRA RRB RRC R4Lg at *
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := hG
      rw [hg 1 (by norm_num), hg 2 (by norm_num), hg 3 (by norm_num), hg 4 (by norm_num), hg 5 (by norm_num),
        hg 6 (by norm_num), hg 7 (by norm_num), hg 8 (by norm_num), hg 9 (by norm_num), hg 10 (by norm_num),
        hg 11 (by norm_num), hg 12 (by norm_num), hg 13 (by norm_num), hg 14 (by norm_num)]
      exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩
    have hbase : Base x w n tb d b0 s0 s := by
      refine ⟨hstd', v1, ?_, ?_, hS.out, hS.len⟩
      · rw [hS.lo P1Base (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))]; exact hb0
      · intro q hp hq1 hs'
        by_cases hq : q.val < 64
        · exact hS.lo q hq (by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro (rfl | rfl | rfl) <;> exact hq1 (by simp [P1Reg, Rd, Rstar, Rr, rg_val']))
        · exact hS.hi q (by omega) hs'
    refine ⟨hbase, by rw [v3]; omega, Or.inl v2, fun r hr => by rw [v3] at hr; omega, fun i _ => by rw [hc]⟩
  have hμ : s1.reg Rstar - s1.reg Rr ≤ gS n := by rcases h1.st with h | ⟨h, h', _⟩ <;> omega
  refine Terminates.seq ((Terminates.loop (FInv x w n tb d b0 s0) (fun s => s.reg Rstar - s.reg Rr)
    (pc n x.length s0.cat.length w 27) (fwd_step H htb htb2 hC) s1 h1).mono (fun _ h => h)
    (Nat.mul_le_mul_right _ (by omega))) (fun s2 h2 => ?_)
  obtain ⟨hI, hc⟩ := h2
  simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc
  have hRS : s2.reg RS = gS n := hI.base.std.2.2.1.2.2.1
  refine Terminates.ite (fun hg => ?_) (fun hb => ?_)
  · simp only [Cond.eval, decide_eq_true_eq, hRS] at hg
    rcases hI.st with h | ⟨h, hrS, hno⟩
    · omega
    · exact (goodFin_spec H htb htb2 hC hD hN s2 hI rfl h hrS hno).mono (fun _ h => h)
        (pc_mono _ _ _ _ (by norm_num))
  · simp only [Cond.eval, decide_eq_false_iff_not, not_lt, hRS] at hb
    rcases hI.st with h | ⟨h, hrS, _⟩
    · exact badFin_spec H htb htb2 hC hD hN s2 hI (by have := hI.le; omega) h
    · omega
end
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem stp_setReg {tb : ℕ} (htb : 64 ≤ tb) {s : St NR} (q : Reg) (hq : q.val < 64) {v : ℕ}
    (hv : v < 2 ^ w) (hR : RegOK w s) (hH : HeadsOK x s) : Stp x w tb [q] s (setReg s q v) := by
  refine ⟨fun q' _ hL => ?_, fun q' hq' _ => ?_, rfl, rfl, ?_, hH⟩
  · rw [setReg_reg, if_neg (fun h => hL (by simp [h]))]
  · rw [setReg_reg, if_neg (fun h => by subst h; omega)]
  · intro q'; rw [setReg_reg]; split_ifs
    · exact hv
    · exact hR q'
def NotPar (q : Reg) : Prop := q.val < 16 ∨ 28 ≤ q.val
theorem bm_other {s : St NR} {P : OPar} (h : BMode s P) (q : Reg) (hq : NotPar q) (v : ℕ) :
    BMode (setReg s q v) P := by
  have hne : ∀ k, 16 ≤ k → k < 28 → (rg k) ≠ q := by
    intro k h1 h2 h; rw [← h] at hq; unfold NotPar at hq; rw [rg_val'] at hq; omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  simp only [BMode, setReg_reg]
  rw [if_neg (show RDim ≠ q from hne 16 (by norm_num) (by norm_num)), if_neg (show RDd ≠ q from hne 17 (by norm_num) (by norm_num)), if_neg (show RSb ≠ q from hne 18 (by norm_num) (by norm_num)), if_neg (show RSt ≠ q from hne 19 (by norm_num) (by norm_num)), if_neg (show RSw ≠ q from hne 20 (by norm_num) (by norm_num)), if_neg (show RSp ≠ q from hne 21 (by norm_num) (by norm_num)), if_neg (show RPe ≠ q from hne 22 (by norm_num) (by norm_num)), if_neg (show RPi ≠ q from hne 23 (by norm_num) (by norm_num)), if_neg (show RPy ≠ q from hne 24 (by norm_num) (by norm_num)), if_neg (show RZf ≠ q from hne 25 (by norm_num) (by norm_num)), if_neg (show RZu ≠ q from hne 26 (by norm_num) (by norm_num)), if_neg (show RMf ≠ q from hne 27 (by norm_num) (by norm_num))]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
theorem bm_stp {tb : ℕ} {L : List Reg} {s s' : St NR} {P : OPar} (h : BMode s P) (hS : Stp x w tb L s s')
    (hL : ∀ q ∈ L, NotPar q) : BMode s' P := by
  have hg : ∀ k, 16 ≤ k → k < 28 → s'.reg (rg k) = s.reg (rg k) := fun k h1 h2 =>
    hS.lo _ (by rw [rg_val']; omega) (fun hm => by have := hL _ hm; unfold NotPar at this; rw [rg_val'] at this; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  unfold BMode
  unfold RDim RDd RSb RSt RSw RSp RPe RPi RPy RZf RZu RMf at *
  rw [hg 16 (by norm_num) (by norm_num), hg 17 (by norm_num) (by norm_num), hg 18 (by norm_num) (by norm_num),
    hg 19 (by norm_num) (by norm_num), hg 20 (by norm_num) (by norm_num), hg 21 (by norm_num) (by norm_num),
    hg 22 (by norm_num) (by norm_num), hg 23 (by norm_num) (by norm_num), hg 24 (by norm_num) (by norm_num),
    hg 25 (by norm_num) (by norm_num), hg 26 (by norm_num) (by norm_num), hg 27 (by norm_num) (by norm_num)]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
theorem bm_py {s : St NR} {n d b0 r pe pi py zf zu : ℕ} (h : BMode s (bP n d b0 r pe pi py zf zu)) (v : ℕ) :
    BMode (setReg s RPy v) (bP n d b0 r pe pi v zf zu) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  simp only [BMode, setReg_reg]
  simp (config := { decide := true }) only [RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf,
    rg_inj, Nat.reduceMod, if_false, if_true] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl, h10, h11, h12, h13⟩
theorem bm_zf {s : St NR} {n d b0 r pe pi py zf zu : ℕ} (h : BMode s (bP n d b0 r pe pi py zf zu)) (v : ℕ) :
    BMode (setReg s RZf v) (bP n d b0 r pe pi py v zu) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  simp only [BMode, setReg_reg]
  simp (config := { decide := true }) only [RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf,
    rg_inj, Nat.reduceMod, if_false, if_true] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, h11, h12, h13⟩
def pertOps : List (Op NR) := [.clr RPe, .inc RPe, .mov RPi Re, .mov RZu Ru]
theorem pertOps_spec {tb : ℕ} (htb : 64 ≤ tb) {n d b0 r pi zu e u : ℕ} {s : St NR}
    (h : BMode s (uP (n + d) d (bbase n b0 r) (gB n) (gB n) 1 pi zu)) (he : s.reg Re = e) (hu : s.reg Ru = u)
    (hR : RegOK w s) (hH : HeadsOK x s) (hw : 1 < 2 ^ w) :
    Terminates x w (opsP pertOps) s
      (fun s' => BMode s' (bP n d b0 r 1 e 0 0 u) ∧ s'.cat = s.cat ∧ Stp x w tb [RPe, RPi, RZu] s s') 4 := by
  refine stp_opsP (L := [RPe, RPi, RZu]) htb _ s (by simp only [pertOps]; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hR hH ?_
  intro hS hc
  refine ⟨?_, hc, hS⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  simp only [BMode, pertOps, runOps, Op.sem, setReg_reg]
  simp (config := { decide := true }) only [RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf,
    Re, Ru, rg_inj, Nat.reduceMod, if_false, if_true] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he hu ⊢
  exact ⟨h1, h2, h3, h4, h5, h6, by rw [zero_add, Nat.mod_eq_of_lt hw]; rfl, he, h9, h10, hu, h12, rfl⟩
def limP : Prog NR :=
  .seq (opsP [.clr Rlim, .inc Rlim, .mov Rv RB])
    (.seq (.loop (.neg (.zero Rv)) (opsP [.shl Rlim, .dec Rv])) (.op (.inc Rlim)))
theorem limP_spec {tb : ℕ} (htb : 64 ≤ tb) {n : ℕ} {s : St NR} (hstd : StdPre x w n s) :
    Terminates x w limP s
      (fun s' => s'.reg Rlim = 2 ^ gB n + 1 ∧ s'.cat = s.cat ∧ Stp x w tb [Rlim, Rv] s s')
      (3 + ((gB n + 1) * (2 + 1) + 1)) := by
  have hW := hstd.2.2.2.2.2.2
  have hwb := wide_b hW
  have hpb : 2 ^ gB n + 1 < 2 ^ w := by have := wide_base hW; omega
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hRB : s.reg RB = gB n := hstd.2.2.1.2.2.2.2.1
  refine Terminates.seq (stp_opsP (L := [Rlim, Rv]) htb _ s (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hstd.2.2.2.1 hstd.2.2.2.2.1
    (Q := fun s1 => s1.reg Rlim = 1 ∧ s1.reg Rv = gB n ∧ s1.cat = s.cat ∧ Stp x w tb [Rlim, Rv] s s1) ?_)
    (fun s1 h1 => ?_)
  · intro hS hc
    refine ⟨?_, ?_, hc, hS⟩ <;> simp only [runOps, Op.sem, setReg_reg] <;>
      simp (config := { decide := true }) only [Rlim, Rv, RB, rg_inj, Nat.reduceMod, if_false, if_true] at hRB ⊢
    · rw [zero_add, Nat.mod_eq_of_lt hw1]
    · exact hRB
  obtain ⟨k1l, k1v, h1c, h1s⟩ := h1
  let J : St NR → Prop := fun s' => s'.reg Rv ≤ gB n ∧ s'.reg Rlim = 2 ^ (gB n - s'.reg Rv) ∧
    s'.cat = s.cat ∧ Stp x w tb ([Rlim, Rv]) s s'
  have hJ1 : J s1 := ⟨by omega, by rw [k1l, k1v, Nat.sub_self, pow_zero], h1c, h1s⟩
  refine Terminates.seq ((Terminates.loop J (fun s' => s'.reg Rv) 2 ?_ s1 hJ1).mono (fun _ h => h)
    (le_of_eq (by rw [k1v]))) (fun s2 h2 => ?_)
  · intro s' ⟨j1, j2, j3, j4⟩ hc
    simp only [Cond.eval, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
    refine stp_opsP (L := [Rlim, Rv]) htb _ s' (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) j4.rok j4.hok ?_
    intro hS hc'
    have hv : (runOps x w [.shl Rlim, .dec Rv] s').reg Rv = s'.reg Rv - 1 := by
      simp only [runOps, Op.sem, setReg_reg]
      simp (config := { decide := true }) only [Rlim, Rv, rg_inj, Nat.reduceMod, if_false, if_true]
    have hl : (runOps x w [.shl Rlim, .dec Rv] s').reg Rlim = 2 * s'.reg Rlim % 2 ^ w := by
      simp only [runOps, Op.sem, setReg_reg]
      simp (config := { decide := true }) only [Rlim, Rv, rg_inj, Nat.reduceMod, if_false, if_true]
    refine ⟨⟨by rw [hv]; omega, ?_, by rw [hc', j3], (j4.trans hS).mono (by simp)⟩, by rw [hv]; omega⟩
    rw [hl, hv, j2, ← pow_succ']
    have : gB n - s'.reg Rv + 1 = gB n - (s'.reg Rv - 1) := by omega
    rw [this, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
  obtain ⟨⟨j1, j2, j3, j4⟩, hc⟩ := h2
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  rw [hc, Nat.sub_zero] at j2
  refine Terminates.op ⟨?_, ?_, ?_⟩ le_rfl
  · simp only [Op.sem, setReg_reg, if_true, j2, Nat.mod_eq_of_lt hpb]
  · exact j3
  · exact (j4.trans (stp_op (L := [Rlim]) htb (.inc Rlim) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) j4.rok j4.hok).1).mono (by simp)
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem rank_bP_zu (x c : List Bool) (n d b0 r e v u : ℕ) :
    (M1 x c n (bP n d b0 r 1 e v 0 u)).rank = (M1 x c n ((blkP n d b0 r).pert e v)).rank :=
  rank_of_nrm x c n _ _ (by simp [nrm, bP, blkP, cP, OPar.pert])
def SlotAg (n b0 r e : ℕ) (c c0 : List Bool) : Prop :=
  ∀ i, bbase n b0 r + gB n ≤ i → i < bbase n b0 r + gBS n →
    ¬ (bbase n b0 r + e * gB n ≤ i ∧ i < bbase n b0 r + e * gB n + gB n) → c.getD i false = c0.getD i false
def srchL : List Reg := [RPy, RZf, Rt1, Rt2, Rm, Rres, Rv]
theorem srchL_okw : ∀ q ∈ srchL, OkW q := by
  simp only [srchL, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
theorem pc1_pb (n L C w : ℕ) : 2 ^ gB n + 1 ≤ pc n L C w 1 := by
  rw [pc_one]; generalize 2 ^ gB n = B; omega
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {I : ImpOps}
  (H : Hyp L E R ent1 ent2 I) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include H htb htb2
theorem rank_step {n : ℕ} {G : SimpleGraph (Fin n)} {d b0 : ℕ} {s0 : St NR} (hC : Ctx x w n G d b0 s0)
    {sS s : St NR} {c0 : List Bool} {r e py zf u : ℕ} (hb : Base x w n tb d b0 sS s)
    (hBM : BMode s (bP n d b0 r 1 e py zf u)) (hpy : py ≤ 2 ^ gB n) (hzf : zf ≤ 1) (hrS : r < gS n)
    (he2 : e < gS n) (h5 : SlotAg n b0 r e s.cat c0) :
    Terminates x w (R.rank ent1 oScr (rg tb) (tbc tb)) s
      (fun s' => s'.reg (rg tb) = (M1 x c0 n (bP n d b0 r 1 e py zf u)).rank ∧ s'.cat = s.cat ∧
        Stp x w tb [] s s')
      (pc n x.length sS.cat.length w 12) := by
  have hwb := wide_b hb.std.2.2.2.2.2.2
  have hpar : OParOK n w (opar s) := oparOK_of hBM (bP_ok hC.hd hwb hrS hC.hfit le_rfl hzf hpy)
  refine (w_rank H htb htb2 hb.std hpar).mono ?_ (le_of_eq (by rw [hb.len]))
  rintro s' ⟨h1, h2, h3⟩
  refine ⟨?_, h2, h3⟩
  rw [h1, rank_of_nrm x _ n _ _ (nrm_opar hBM), M1_bP_comp G hC.hx hC.hd he2 h5]
def body0 (R : RankOps) (ent1 : EntCode) (tb : ℕ) : Prog NR :=
  .seq (.op (.mov RPy Rv)) (.seq (R.rank ent1 oScr (rg tb) (tbc tb))
    (.ite (.lt (rg tb) Rm) (.op (.mov Rres Rv)) .skip))
def search0 (R : RankOps) (ent1 : EntCode) (tb : ℕ) : Prog NR :=
  .seq (opsP [.clr RPy, .inc RPy])
  (.seq (R.rank ent1 oScr (rg tb) (tbc tb))
  (.seq (opsP [.mov Rt1 (rg tb), .inc RPy])
  (.seq (R.rank ent1 oScr (rg tb) (tbc tb))
  (.seq (opsP [.mov Rt2 (rg tb), .mov Rm Rt1])
  (.seq (.ite (.lt Rm Rt2) (.op (.mov Rm Rt2)) .skip)
  (.seq (opsP [.clr Rres, .clr Rv, .inc Rv])
  (forUp Rv Rlim (body0 R ent1 tb))))))))
theorem search0_spec {n : ℕ} {G : SimpleGraph (Fin n)} {d b0 : ℕ} {s0 : St NR} (hC : Ctx x w n G d b0 s0)
    {sS s : St NR} {c0 : List Bool} {r e u : ℕ} (hb : Base x w n tb d b0 sS s)
    (hBM : BMode s (bP n d b0 r 1 e 0 0 u)) (hlim : s.reg Rlim = 2 ^ gB n + 1) (hrS : r < gS n)
    (he2 : e < gS n) (h5 : SlotAg n b0 r e s.cat c0) (hv : ValidPos x c0 n (blkP n d b0 r) e)
    (hlt : ∃ y, (M1 x c0 n (blkP n d b0 r)).rank < (M1 x c0 n ((blkP n d b0 r).pert e y)).rank) :
    Terminates x w (search0 R ent1 tb) s
      (fun s' => s'.reg Rres = srcV c0 (bbase n b0 r) (gB n) (gB n) 1 e ∧ s'.cat = s.cat ∧
        Stp x w tb srchL s s')
      (2 + (pc n x.length sS.cat.length w 12 + (2 + (pc n x.length sS.cat.length w 12 + (2 + ((1 + 1) +
        (3 + (2 ^ gB n + 1 - 1 + 1) * ((1 + (pc n x.length sS.cat.length w 12 + (1 + 1))) + 2)))))))) := by
  obtain ⟨y, hy⟩ := hlt
  set a := srcV c0 (bbase n b0 r) (gB n) (gB n) 1 e with ha
  have hstd := hb.std
  have hW := hstd.2.2.2.2.2.2
  have hpb : 2 ^ gB n + 1 < 2 ^ w := by have := wide_base hW; omega
  have hb2' : 2 ≤ 2 ^ gB n := le_trans (by norm_num) (b_ge n hstd.1)
  have hw1 : 1 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have hm : n + d ≤ gN2 n := by have := hC.hd; unfold gN2; omega
  have htag := dec_tag0 H.hB H.hJ G x c0 (blkP n d b0 r) (cP_std _ _ _ _ _ _ hC.hd) hm hC.hx e y hv hy
  have ha1 : 1 ≤ a := by simp [ha, srcV]
  have ha2 : a ≤ 2 ^ gB n := by
    have := bitsVal_lt c0 (gB n) (bbase n b0 r + e * gB n); simp only [ha, srcV]; omega
  have hne0 : ∀ k : ℕ, k < 64 → rg (tb + k) ≠ RPy ∧ rg (tb + k) ≠ Rm ∧ rg (tb + k) ≠ Rt1 ∧ rg (tb + k) ≠ Rt2 :=
    fun k hk => ⟨tb_ne htb htb2 k hk _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), tb_ne htb htb2 k hk _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])),
      tb_ne htb htb2 k hk _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), tb_ne htb htb2 k hk _ (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))⟩
  obtain ⟨n1, n2, n3, n4⟩ := hne0 0 (by norm_num)
  simp only [add_zero] at n1 n2 n3 n4
  refine Terminates.seq (stp_opsP (L := [RPy]) htb _ s (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hstd.2.2.2.1 hstd.2.2.2.2.1
    (Q := fun s1 => BMode s1 (bP n d b0 r 1 e 1 0 u) ∧ s1.cat = s.cat ∧ Stp x w tb [RPy] s s1) ?_)
    (fun s1 h1 => ?_)
  · intro hS hc
    refine ⟨?_, hc, hS⟩
    have e1 : runOps x w [.clr RPy, .inc RPy] s = setReg (setReg s RPy 0) RPy 1 := by
      simp only [runOps, Op.sem, setReg_reg, ↓reduceIte, zero_add, Nat.mod_eq_of_lt hw1]
    rw [e1]; exact bm_py (bm_py hBM 0) 1
  obtain ⟨hBM1, h1c, h1s⟩ := h1
  have hb1 := hb.stp h1s (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  refine Terminates.seq (rank_step H htb htb2 hC hb1 hBM1 (by omega) (by norm_num) hrS he2 (by rw [h1c]; exact h5))
    (fun s2 h2 => ?_)
  obtain ⟨h2v, h2c, h2s⟩ := h2
  have hb2 := hb1.stp h2s (by simp)
  have hBM2 := bm_stp hBM1 h2s (by simp)
  refine Terminates.seq (stp_opsP (L := [Rt1, RPy]) htb _ s2 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hb2.std.2.2.2.1 hb2.std.2.2.2.2.1
    (Q := fun s3 => BMode s3 (bP n d b0 r 1 e 2 0 u) ∧ s3.reg Rt1 = (M1 x c0 n (bP n d b0 r 1 e 1 0 u)).rank ∧
      s3.cat = s2.cat ∧ Stp x w tb [Rt1, RPy] s2 s3) ?_) (fun s3 h3 => ?_)
  · intro hS hc
    refine ⟨?_, ?_, hc, hS⟩
    · have hp : (setReg s2 Rt1 (s2.reg (rg tb))).reg RPy = 1 := by
        rw [setReg_reg, if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))]; exact hBM2.2.2.2.2.2.2.2.2.1
      have e1 : runOps x w [.mov Rt1 (rg tb), .inc RPy] s2 =
          setReg (setReg s2 Rt1 (s2.reg (rg tb))) RPy 2 := by
        simp only [runOps, Op.sem]; rw [hp, Nat.mod_eq_of_lt hw2]
      rw [e1]; exact bm_py (bm_other hBM2 Rt1 (by right; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) _) 2
    · have hne : Rt1 ≠ RPy := by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
      simp only [runOps, Op.sem, setReg_reg, ↓reduceIte, hne, n3]; exact h2v
  obtain ⟨hBM3, h3v, h3c, h3s⟩ := h3
  have hb3 := hb2.stp h3s (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl) <;> (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  refine Terminates.seq (rank_step H htb htb2 hC hb3 hBM3 (by omega) (by norm_num) hrS he2
    (by rw [h3c, h2c, h1c]; exact h5)) (fun s4 h4 => ?_)
  obtain ⟨h4v, h4c, h4s⟩ := h4
  have hb4 := hb3.stp h4s (by simp)
  have k4t1 : s4.reg Rt1 = (M1 x c0 n (bP n d b0 r 1 e 1 0 u)).rank := by
    rw [h4s.get Rt1 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by simp), h3v]
  have hBM4 := bm_stp hBM3 h4s (by simp)
  set R1 := (M1 x c0 n (bP n d b0 r 1 e 1 0 u)).rank with hR1
  set R2 := (M1 x c0 n (bP n d b0 r 1 e 2 0 u)).rank with hR2
  refine Terminates.seq (stp_opsP (L := [Rt2, Rm]) htb _ s4 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hb4.std.2.2.2.1 hb4.std.2.2.2.2.1
    (Q := fun s5 => s5.reg Rt2 = R2 ∧ s5.reg Rm = R1 ∧ s5.cat = s4.cat ∧ Stp x w tb [Rt2, Rm] s4 s5) ?_)
    (fun s5 h5 => ?_)
  · intro hS hc
    have hne : Rm ≠ Rt2 := by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
    have hne' : Rt1 ≠ Rt2 := by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
    refine ⟨?_, ?_, hc, hS⟩ <;> simp only [runOps, Op.sem, setReg_reg, ↓reduceIte, hne, hne', n4]
    · exact h4v
    · exact k4t1
  obtain ⟨k5t2, k5m, h5c, h5s⟩ := h5
  have hl5 : ∀ q ∈ [Rt2, Rm], NotPar q := by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl) <;> (right; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have hBM5 := bm_stp hBM4 h5s hl5
  set M := max (M1 x c0 n ((blkP n d b0 r).pert e 1)).rank (M1 x c0 n ((blkP n d b0 r).pert e 2)).rank with hM
  have hRM : max R1 R2 = M := by rw [hR1, hR2, rank_bP_zu, rank_bP_zu]
  refine Terminates.seq (Terminates.ite (B := 1) (P := .op (.mov Rm Rt2)) (Q := .skip)
    (F := fun s6 => s6.reg Rm = M ∧ s6 = s6 ∧ s6.cat = s5.cat ∧ Stp x w tb [Rm] s5 s6)
    (fun hlt => Terminates.op ?_ le_rfl) (fun hge => Terminates.skip ?_)) (fun s6 h6 => ?_)
  · simp only [Cond.eval, decide_eq_true_eq, k5m, k5t2] at hlt
    have hop := stp_op (L := [Rm]) htb (.mov Rm Rt2) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h5s.rok h5s.hok
    refine ⟨?_, rfl, hop.2, hop.1⟩
    simp only [Op.sem, setReg_reg, ↓reduceIte, k5t2, ← hRM]; omega
  · simp only [Cond.eval, decide_eq_false_iff_not, not_lt, k5m, k5t2] at hge
    exact ⟨by rw [k5m, ← hRM]; omega, rfl, rfl, Stp.refl h5s.rok h5s.hok⟩
  obtain ⟨k6m, _, h6c, h6s⟩ := h6
  have hBM6 := bm_stp hBM5 h6s (by simp only [List.mem_singleton]; rintro q rfl; right; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  refine Terminates.seq (stp_opsP (L := [Rres, Rv]) htb _ s6 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h6s.rok h6s.hok
    (Q := fun s7 => s7.reg Rres = 0 ∧ s7.reg Rv = 1 ∧ s7.cat = s6.cat ∧ Stp x w tb [Rres, Rv] s6 s7) ?_)
    (fun s7 h7 => ?_)
  · intro hS hc
    have hne : Rres ≠ Rv := by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
    have hne' : Rv ≠ Rres := by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
    refine ⟨?_, ?_, hc, hS⟩ <;> simp only [runOps, Op.sem, setReg_reg, ↓reduceIte, hne, hne', zero_add,
      Nat.mod_eq_of_lt hw1]
  obtain ⟨k7r, k7v, h7c, h7s⟩ := h7
  have hl7 : ∀ q ∈ [Rres, Rv], NotPar q := by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl) <;> (right; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have hBM7 := bm_stp hBM6 h7s hl7
  have a07 : Stp x w tb srchL s s7 :=
    ((((((h1s.trans h2s).trans h3s).trans h4s).trans h5s).trans h6s).trans h7s).mono (by simp [srchL])
  have hc7 : s7.cat = s.cat := by rw [h7c, h6c, h5c, h4c, h3c, h2c, h1c]
  have k7m : s7.reg Rm = M := by rw [h7s.get Rm (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k6m]
  have k7l : s7.reg Rlim = 2 ^ gB n + 1 := by rw [a07.get Rlim (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hlim]
  let J : ℕ → St NR → Prop := fun k s' => Stp x w tb srchL s s' ∧ s'.cat = s.cat ∧
    (∃ py, py ≤ 2 ^ gB n ∧ BMode s' (bP n d b0 r 1 e py 0 u)) ∧ s'.reg Rm = M ∧
    s'.reg Rres = (if a < k then a else 0)
  have hJ1 : J 1 s7 := ⟨a07, hc7, ⟨2, by omega, hBM7⟩, k7m, by rw [k7r, if_neg (by omega)]⟩
  refine forUp' (w := w) J (2 ^ gB n + 1) _ hpb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) ?_ ?_ 1 s7 (by omega) hJ1 k7v k7l |>.mono
    (fun s' h => ⟨by rw [h.1.2.2.2.2, if_pos (by omega)], h.1.2.1, h.1.1⟩) le_rfl
  · intro k t _ hk ⟨j1, j2, ⟨py, hpy, j3⟩, j4, j5⟩
    have hSt := stp_setReg (x := x) (tb := tb) htb (s := t) Rv (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (show k < 2 ^ w by omega) j1.rok j1.hok
    refine ⟨(j1.trans hSt).mono (by simp [srchL]), j2, ⟨py, hpy, bm_other j3 Rv (by right; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) k⟩, ?_, ?_⟩
    · rw [setReg_reg, if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), j4]
    · rw [setReg_reg, if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), j5]
  · intro k t hk ⟨j1, j2, ⟨py, hpy, j3⟩, j4, j5⟩ hv hl
    have hbt := hb.stp j1 srchL_okw
    refine Terminates.seq (Terminates.op (Q := fun t1 => t1 = setReg t RPy k) (by simp [Op.sem, hv]) le_rfl)
      (fun t1 ht1 => ?_)
    subst ht1
    have hst1 := stp_setReg (x := x) (tb := tb) htb (s := t) RPy (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (show k < 2 ^ w by omega)
      j1.rok j1.hok
    have hbt1 := hbt.stp hst1 (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    have hBMt1 := bm_py j3 k
    refine Terminates.seq (rank_step H htb htb2 hC hbt1 hBMt1 (by omega) (by norm_num) hrS he2
      (by show SlotAg n b0 r e t.cat c0; rw [j2]; exact h5)) (fun t2 ht2 => ?_)
    obtain ⟨ht2v, ht2c, ht2s⟩ := ht2
    rw [rank_bP_zu] at ht2v
    have hrk := htag k
    have k2m : t2.reg Rm = M := by
      rw [ht2s.get Rm (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by simp), setReg_reg, if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), j4]
    have k2v : t2.reg Rv = k := by
      rw [ht2s.get Rv (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by simp), setReg_reg, if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hv]
    have k2l : t2.reg Rlim = 2 ^ gB n + 1 := by
      rw [ht2s.get Rlim (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by simp), setReg_reg, if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hl]
    have k2r : t2.reg Rres = (if a < k then a else 0) := by
      rw [ht2s.get Rres (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by simp), setReg_reg, if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), j5]
    have a2 : Stp x w tb srchL s t2 := ((j1.trans hst1).trans ht2s).mono (by simp [srchL])
    have hBMt2 := bm_stp hBMt1 ht2s (by simp)
    refine Terminates.ite (fun hlt => Terminates.op ?_ le_rfl) (fun hge => Terminates.skip ?_)
    · simp only [Cond.eval, decide_eq_true_eq, ht2v, k2m] at hlt
      have hka : k = a := hrk.1 hlt
      have hop := stp_op (L := [Rres]) htb (.mov Rres Rv) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) ht2s.rok ht2s.hok
      refine ⟨⟨(a2.trans hop.1).mono (by simp [srchL]), by rw [hop.2, ht2c]; exact j2,
        ⟨k, by omega, bm_stp hBMt2 hop.1 (by simp only [List.mem_singleton]; rintro q rfl; right; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))⟩,
        by rw [hop.1.get Rm (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k2m], ?_⟩, ?_, ?_⟩
      · simp only [Op.sem, setReg_reg, ↓reduceIte, k2v]; rw [if_pos (by omega)]; exact hka
      · rw [hop.1.get Rv (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k2v]
      · rw [hop.1.get Rlim (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k2l]
    · simp only [Cond.eval, decide_eq_false_iff_not, not_lt, ht2v, k2m] at hge
      have hka : k ≠ a := fun h => by have := hrk.2 h; omega
      refine ⟨⟨a2, by rw [ht2c]; exact j2, ⟨k, by omega, hBMt2⟩, k2m, ?_⟩, k2v, k2l⟩
      rw [k2r]
      by_cases h : a < k
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
end
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def body1 (R : RankOps) (ent1 : EntCode) (tb : ℕ) : Prog NR :=
  .seq (opsP [.mov RPy Rv, .clr RZf])
  (.seq (R.rank ent1 oScr (rg tb) (tbc tb))
  (.seq (opsP [.mov Rt1 (rg tb), .inc RZf])
  (.seq (R.rank ent1 oScr (rg tb) (tbc tb))
  (.ite (.lt (rg tb) Rt1) (.op (.mov Rres Rv)) (.ite (.lt Rt1 (rg tb)) (.op (.mov Rres Rv)) .skip)))))
def search1 (R : RankOps) (ent1 : EntCode) (tb : ℕ) : Prog NR :=
  .seq (opsP [.clr Rres, .clr Rv, .inc Rv]) (forUp Rv Rlim (body1 R ent1 tb))
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {I : ImpOps}
  (H : Hyp L E R ent1 ent2 I) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include H htb htb2
theorem search1_spec {n : ℕ} {G : SimpleGraph (Fin n)} {d b0 : ℕ} {s0 : St NR} (hC : Ctx x w n G d b0 s0)
    {sS s : St NR} {c0 : List Bool} {r e u : ℕ} (hb : Base x w n tb d b0 sS s)
    (hBM : BMode s (bP n d b0 r 1 e 0 0 u)) (hlim : s.reg Rlim = 2 ^ gB n + 1) (hrS : r < gS n)
    (he2 : e < gS n) (h5 : SlotAg n b0 r e s.cat c0) (hv : ValidPos x c0 n (blkP n d b0 r) e)
    {y : ℕ} (heq : (M1 x c0 n (blkP n d b0 r)).rank = (M1 x c0 n ((blkP n d b0 r).pert e y)).rank)
    (hu : u < n + d)
    (hin : (⟨u, hu⟩ : Fin (n + d)) ∈ defi (M1 x c0 n ((blkP n d b0 r).pert e y)))
    (hout : (⟨u, hu⟩ : Fin (n + d)) ∉ defi (M1 x c0 n (blkP n d b0 r))) :
    Terminates x w (search1 R ent1 tb) s
      (fun s' => s'.reg Rres = srcV c0 (bbase n b0 r) (gB n) (gB n) 1 e ∧ s'.cat = s.cat ∧
        Stp x w tb srchL s s')
      (3 + (2 ^ gB n + 1 - 1 + 1) * ((2 + (pc n x.length sS.cat.length w 12 + (2 +
        (pc n x.length sS.cat.length w 12 + (2 + 1))))) + 2)) := by
  set a := srcV c0 (bbase n b0 r) (gB n) (gB n) 1 e with ha
  have hstd := hb.std
  have hW := hstd.2.2.2.2.2.2
  have hpb : 2 ^ gB n + 1 < 2 ^ w := by have := wide_base hW; omega
  have hb2' : 2 ≤ 2 ^ gB n := le_trans (by norm_num) (b_ge n hstd.1)
  have hw1 : 1 < 2 ^ w := by omega
  have hm : n + d ≤ gN2 n := by have := hC.hd; unfold gN2; omega
  have htag := dec_tag1 H.hB H.hD G x c0 (blkP n d b0 r) (cP_std _ _ _ _ _ _ hC.hd) hm hC.hx e y hv heq u hu
    hin hout
  have ha1 : 1 ≤ a := by simp [ha, srcV]
  have ha2 : a ≤ 2 ^ gB n := by
    have := bitsVal_lt c0 (gB n) (bbase n b0 r + e * gB n); simp only [ha, srcV]; omega
  have n3 : rg tb ≠ Rt1 := by simpa using tb_ne htb htb2 0 (by norm_num) Rt1 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  refine Terminates.seq (stp_opsP (L := [Rres, Rv]) htb _ s (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hstd.2.2.2.1 hstd.2.2.2.2.1
    (Q := fun s7 => s7.reg Rres = 0 ∧ s7.reg Rv = 1 ∧ s7.cat = s.cat ∧ Stp x w tb [Rres, Rv] s s7) ?_)
    (fun s7 h7 => ?_)
  · intro hS hc
    have hne : Rres ≠ Rv := by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
    have hne' : Rv ≠ Rres := by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
    refine ⟨?_, ?_, hc, hS⟩ <;> simp only [runOps, Op.sem, setReg_reg, ↓reduceIte, hne, hne', zero_add,
      Nat.mod_eq_of_lt hw1]
  obtain ⟨k7r, k7v, h7c, h7s⟩ := h7
  have hl7 : ∀ q ∈ [Rres, Rv], NotPar q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl) <;> (right; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have hBM7 := bm_stp hBM h7s hl7
  have a07 : Stp x w tb srchL s s7 := h7s.mono (by simp [srchL])
  have k7l : s7.reg Rlim = 2 ^ gB n + 1 := by rw [a07.get Rlim (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hlim]
  let J : ℕ → St NR → Prop := fun k s' => Stp x w tb srchL s s' ∧ s'.cat = s.cat ∧
    (∃ py zf, py ≤ 2 ^ gB n ∧ zf ≤ 1 ∧ BMode s' (bP n d b0 r 1 e py zf u)) ∧
    s'.reg Rres = (if a < k then a else 0)
  have hJ1 : J 1 s7 := ⟨a07, h7c, ⟨0, 0, by omega, by omega, hBM7⟩, by rw [k7r, if_neg (by omega)]⟩
  refine forUp' (w := w) J (2 ^ gB n + 1) _ hpb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) ?_ ?_ 1 s7 (by omega) hJ1 k7v k7l |>.mono
    (fun s' h => ⟨by rw [h.1.2.2.2, if_pos (by omega)], h.1.2.1, h.1.1⟩) le_rfl
  · intro k t _ hk ⟨j1, j2, ⟨py, zf, hpy, hzf, j3⟩, j5⟩
    have hSt := stp_setReg (x := x) (tb := tb) htb (s := t) Rv (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (show k < 2 ^ w by omega) j1.rok j1.hok
    refine ⟨(j1.trans hSt).mono (by simp [srchL]), j2, ⟨py, zf, hpy, hzf, bm_other j3 Rv (by right; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) k⟩, ?_⟩
    rw [setReg_reg, if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), j5]
  · intro k t hk ⟨j1, j2, ⟨py, zf, hpy, hzf, j3⟩, j5⟩ hv' hl
    have hbt := hb.stp j1 srchL_okw
    refine Terminates.seq (stp_opsP (L := [RPy, RZf]) htb _ t (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) j1.rok j1.hok
      (Q := fun t1 => BMode t1 (bP n d b0 r 1 e k 0 u) ∧ t1.cat = t.cat ∧ Stp x w tb [RPy, RZf] t t1 ∧
        t1.reg Rv = k ∧ t1.reg Rlim = 2 ^ gB n + 1 ∧ t1.reg Rres = (if a < k then a else 0)) ?_)
      (fun t1 ht1 => ?_)
    · intro hS hc
      have e1 : runOps x w [.mov RPy Rv, .clr RZf] t = setReg (setReg t RPy k) RZf 0 := by
        simp only [runOps, Op.sem, hv']
      refine ⟨by rw [e1]; exact bm_zf (bm_py j3 k) 0, hc, hS, ?_, ?_, ?_⟩ <;>
        rw [e1, setReg_reg, setReg_reg, if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))]
      · exact hv'
      · exact hl
      · exact j5
    obtain ⟨hBMt1, ht1c, ht1s, k1v, k1l, k1r⟩ := ht1
    have hbt1 := hbt.stp ht1s (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl) <;> (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    refine Terminates.seq (rank_step H htb htb2 hC hbt1 hBMt1 (by omega) (by norm_num) hrS he2
      (by show SlotAg n b0 r e t1.cat c0; rw [ht1c, j2]; exact h5)) (fun t2 ht2 => ?_)
    obtain ⟨ht2v, ht2c, ht2s⟩ := ht2
    rw [rank_bP_zu] at ht2v
    have hBMt2 := bm_stp hBMt1 ht2s (by simp)
    have hbt2 := hbt1.stp ht2s (by simp)
    refine Terminates.seq (stp_opsP (L := [Rt1, RZf]) htb _ t2 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) ht2s.rok ht2s.hok
      (Q := fun t3 => BMode t3 (bP n d b0 r 1 e k 1 u) ∧
        t3.reg Rt1 = (M1 x c0 n ((blkP n d b0 r).pert e k)).rank ∧ t3.cat = t2.cat ∧
        Stp x w tb [Rt1, RZf] t2 t3) ?_) (fun t3 ht3 => ?_)
    · intro hS hc
      have hz : (setReg t2 Rt1 (t2.reg (rg tb))).reg RZf = 0 := by
        rw [setReg_reg, if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))]; exact hBMt2.2.2.2.2.2.2.2.2.2.1
      have e1 : runOps x w [.mov Rt1 (rg tb), .inc RZf] t2 =
          setReg (setReg t2 Rt1 (t2.reg (rg tb))) RZf 1 := by
        simp only [runOps, Op.sem]; rw [hz, zero_add, Nat.mod_eq_of_lt hw1]
      refine ⟨by rw [e1]; exact bm_zf (bm_other hBMt2 Rt1 (by right; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) _) 1, ?_, hc, hS⟩
      rw [e1, setReg_reg, if_neg (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), setReg_reg, if_pos rfl]; exact ht2v
    obtain ⟨hBMt3, k3t1, ht3c, ht3s⟩ := ht3
    have hbt3 := hbt2.stp ht3s (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl) <;> (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    refine Terminates.seq (rank_step H htb htb2 hC hbt3 hBMt3 (by omega) le_rfl hrS he2
      (by show SlotAg n b0 r e t3.cat c0; rw [ht3c, ht2c, ht1c, j2]; exact h5)) (fun t4 ht4 => ?_)
    obtain ⟨ht4v, ht4c, ht4s⟩ := ht4
    have hR2 : t4.reg (rg tb) = (M1 x c0 n (((blkP n d b0 r).pert e k).p1zr u)).rank := ht4v
    have hrk := htag k
    have a4 : Stp x w tb srchL s t4 := ((((j1.trans ht1s).trans ht2s).trans ht3s).trans ht4s).mono
      (by simp [srchL])
    have hc4 : t4.cat = s.cat := by rw [ht4c, ht3c, ht2c, ht1c, j2]
    have hBMt4 := bm_stp hBMt3 ht4s (by simp)
    have a34 := ht3s.trans ht4s
    have a24 := ht2s.trans a34
    have k4t1 : t4.reg Rt1 = (M1 x c0 n ((blkP n d b0 r).pert e k)).rank := by
      rw [ht4s.get Rt1 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by simp), k3t1]
    have k4v : t4.reg Rv = k := by rw [a24.get Rv (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1v]
    have k4l : t4.reg Rlim = 2 ^ gB n + 1 := by rw [a24.get Rlim (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1l]
    have k4r : t4.reg Rres = (if a < k then a else 0) := by rw [a24.get Rres (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1r]
    have hset : Terminates x w (.op (.mov Rres Rv)) t4
        (fun t' => J (k + 1) t' ∧ t'.reg Rv = k ∧ t'.reg Rlim = 2 ^ gB n + 1) 1 ∨ k ≠ a := by
      by_cases hka : k = a
      · left
        have hop := stp_op (L := [Rres]) htb (.mov Rres Rv) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) ht4s.rok ht4s.hok
        refine Terminates.op ⟨⟨(a4.trans hop.1).mono (by simp [srchL]), by rw [hop.2, hc4],
          ⟨k, 1, by omega, le_rfl, bm_stp hBMt4 hop.1 (by simp only [List.mem_singleton]; rintro q rfl; right; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))⟩,
          ?_⟩, ?_, ?_⟩ le_rfl
        · simp only [Op.sem, setReg_reg, ↓reduceIte, k4v]; rw [if_pos (by omega)]; exact hka
        · rw [hop.1.get Rv (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k4v]
        · rw [hop.1.get Rlim (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k4l]
      · right; exact hka
    have hskip : k ≠ a → J (k + 1) t4 ∧ t4.reg Rv = k ∧ t4.reg Rlim = 2 ^ gB n + 1 := by
      intro hka
      refine ⟨⟨a4, hc4, ⟨k, 1, by omega, le_rfl, hBMt4⟩, ?_⟩, k4v, k4l⟩
      rw [k4r]
      by_cases h : a < k
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    refine Terminates.ite (fun hlt => ?_) (fun hge => Terminates.ite (fun hlt' => ?_) (fun hge' => ?_))
    · simp only [Cond.eval, decide_eq_true_eq, hR2, k4t1] at hlt
      rcases hset with h | h
      · exact h.mono (fun _ h => h) (by norm_num)
      · exact absurd (hrk.1 (by omega)) h
    · simp only [Cond.eval, decide_eq_true_eq, hR2, k4t1] at hlt'
      rcases hset with h | h
      · exact h
      · exact absurd (hrk.1 (by omega)) h
    · simp only [Cond.eval, decide_eq_false_iff_not, not_lt, hR2, k4t1] at hge hge'
      refine Terminates.skip (hskip ?_)
      intro hka; have := hrk.2 hka; omega
end
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def hdrP (L : LibOps) (tb : ℕ) : Prog NR :=
  .seq (blkAddr L tb)
  (.seq (L.readBits Re Rsb RLg (tbc tb))
  (.seq (opsP [.mov Rt Rsb, .add Rt RLg])
  (.seq (L.readBits Rk Rt RLg (tbc tb))
  (.seq (.op (.add Rt RLg))
  (.seq (L.readBits Ru Rt RLg (tbc tb))
  (.seq (opsP (setOps Rsb RB RB true))
  (opsP pertOps)))))))
def hdrL : List Reg := [Rsb, Re, Rt, Rk, Ru, RDd, RDim, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RPi, RZu]
theorem hdrL_okw : ∀ q ∈ hdrL, OkW q := by
  simp only [hdrL, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
section
variable {L : LibOps} (hL : LibOK L) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include hL htb htb2
theorem hdr_spec {n d b0 r : ℕ} {sS s : St NR} (hb : Base x w n tb d b0 sS s) (hr : s.reg Rr = r)
    (hrS : r < gS n) (hd : d ≤ n) (hfit : b0 + p1Size n ≤ gEB n) :
    Terminates x w (hdrP L tb) s
      (fun s' => s'.reg Rsb = bbase n b0 r ∧ s'.reg Rk = bitsVal s.cat (bbase n b0 r + gLg n) (gLg n) ∧
        BMode s' (bP n d b0 r 1 (bitsVal s.cat (bbase n b0 r) (gLg n)) 0 0
          (bitsVal s.cat (bbase n b0 r + 2 * gLg n) (gLg n))) ∧
        s'.reg Re = bitsVal s.cat (bbase n b0 r) (gLg n) ∧ s'.cat = s.cat ∧ Stp x w tb hdrL s s')
      ((libC s.cat.length w + 1) + (libC s.cat.length w + (2 + (libC s.cat.length w + (1 +
        (libC s.cat.length w + (12 + 4))))))) := by
  have hstd := hb.std
  have hW := hstd.2.2.2.2.2.2
  have hlgw := lg_lt_w hW
  have hEB := EB_le hstd
  have hb3 := lg3_le_b n
  have hfr := blk_fit (b0 := b0) hrS
  have hbs : gB n ≤ gBS n := slot_le n 0 (by unfold gS gN2; have := hstd.1; positivity) |>.trans' (by omega)
  set C := s.cat.length with hC
  have hA : bbase n b0 r + 3 * gLg n ≤ C := by have := hfit; omega
  have h2C := two_C hW
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hA2 : bbase n b0 r + 2 * gLg n < 2 ^ w := by omega
  set e := bitsVal s.cat (bbase n b0 r) (gLg n) with he
  set k := bitsVal s.cat (bbase n b0 r + gLg n) (gLg n) with hk
  set u := bitsVal s.cat (bbase n b0 r + 2 * gLg n) (gLg n) with hu
  refine Terminates.seq (blkAddr_spec hL htb htb2 hb hr hrS hfit) (fun s1 h1 => ?_)
  obtain ⟨k1sb, h1c, h1s⟩ := h1
  have hb1 := hb.stp h1s (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have k1Lg : s1.reg RLg = gLg n := hb1.std.2.2.1.2.2.2.1
  refine Terminates.seq ((w_readBits hL htb htb2 (d := Re) (a := Rsb) (len := RLg) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h1s.rok h1s.hok (by simp only [k1Lg]; exact hlgw) (by simp only [k1Lg, k1sb, h1c]; omega)).mono
    (fun _ h => h) (le_of_eq (by rw [h1c]))) (fun s2 h2 => ?_)
  obtain ⟨k2e, h2c, h2s⟩ := h2
  rw [k1sb, k1Lg, h1c] at k2e
  have hb2 := hb1.stp h2s (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have k2Lg : s2.reg RLg = gLg n := hb2.std.2.2.1.2.2.2.1
  have k2sb : s2.reg Rsb = bbase n b0 r := by rw [h2s.get Rsb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1sb]
  refine Terminates.seq (stp_opsP (L := [Rt]) htb [.mov Rt Rsb, .add Rt RLg] s2 (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h2s.rok h2s.hok
    (Q := fun s3 => s3.reg Rt = bbase n b0 r + gLg n ∧ s3.cat = s2.cat ∧ Stp x w tb [Rt] s2 s3) ?_)
    (fun s3 h3 => ?_)
  · intro hS hc
    refine ⟨?_, hc, hS⟩
    simp only [runOps, Op.sem, setReg_reg, if_true]
    simp (config := { decide := true }) only [Rt, RLg, Rsb, rg_inj, Nat.reduceMod, if_false] at k2sb k2Lg ⊢
    rw [k2sb, k2Lg, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨k3t, h3c, h3s⟩ := h3
  have hb3' := hb2.stp h3s (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have k3Lg : s3.reg RLg = gLg n := hb3'.std.2.2.1.2.2.2.1
  have hc3 : s3.cat = s.cat := by rw [h3c, h2c, h1c]
  have hl3 : s3.cat.length = C := by rw [hc3]
  refine Terminates.seq ((w_readBits hL htb htb2 (d := Rk) (a := Rt) (len := RLg) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h3s.rok h3s.hok (by simp only [k3Lg]; exact hlgw) (by simp only [k3Lg, k3t, hl3]; omega)).mono
    (fun _ h => h) (le_of_eq (by rw [hl3]))) (fun s4 h4 => ?_)
  obtain ⟨k4k, h4c, h4s⟩ := h4
  rw [k3t, k3Lg, hc3] at k4k
  have hb4 := hb3'.stp h4s (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have k4Lg : s4.reg RLg = gLg n := hb4.std.2.2.1.2.2.2.1
  have k4t : s4.reg Rt = bbase n b0 r + gLg n := by rw [h4s.get Rt (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k3t]
  refine Terminates.seq (Terminates.op (Q := fun s5 => s5.reg Rt = bbase n b0 r + 2 * gLg n ∧
    s5.cat = s4.cat ∧ Stp x w tb [Rt] s4 s5) ?_ le_rfl) (fun s5 h5 => ?_)
  · have hop := stp_op (L := [Rt]) htb (.add Rt RLg) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h4s.rok h4s.hok
    refine ⟨?_, hop.2, hop.1⟩
    simp only [Op.sem, setReg_reg, if_true, k4t, k4Lg]
    rw [show bbase n b0 r + gLg n + gLg n = bbase n b0 r + 2 * gLg n by ring, Nat.mod_eq_of_lt hA2]
  obtain ⟨k5t, h5c, h5s⟩ := h5
  have hb5 := hb4.stp h5s (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have k5Lg : s5.reg RLg = gLg n := hb5.std.2.2.1.2.2.2.1
  have hc5 : s5.cat = s.cat := by rw [h5c, h4c, hc3]
  have hl5 : s5.cat.length = C := by rw [hc5]
  refine Terminates.seq ((w_readBits hL htb htb2 (d := Ru) (a := Rt) (len := RLg) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h5s.rok h5s.hok (by simp only [k5Lg]; exact hlgw) (by simp only [k5Lg, k5t, hl5]; omega)).mono
    (fun _ h => h) (le_of_eq (by rw [hl5]))) (fun s6 h6 => ?_)
  obtain ⟨k6u, h6c, h6s⟩ := h6
  rw [k5t, k5Lg, hc5] at k6u
  have hb6 := hb5.stp h6s (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have a26 := (h3s.trans h4s).trans (h5s.trans h6s)
  have k6sb : s6.reg Rsb = bbase n b0 r := by rw [a26.get Rsb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k2sb]
  have k6B : s6.reg RB = gB n := hb6.std.2.2.1.2.2.2.2.1
  have k6e : s6.reg Re = e := by rw [a26.get Re (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k2e]
  have k6k : s6.reg Rk = k := by rw [(h5s.trans h6s).get Rk (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k4k]
  refine Terminates.seq (setOps_spec htb hd hb6 Rsb RB RB true (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])))
    (fun s7 h7 => ?_)
  obtain ⟨hBM7, h7c, h7s⟩ := h7
  rw [k6sb, k6B] at hBM7
  have k7e : s7.reg Re = e := by rw [h7s.get Re (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k6e]
  have k7u : s7.reg Ru = u := by rw [h7s.get Ru (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k6u]
  refine (pertOps_spec htb hBM7 k7e k7u h7s.rok h7s.hok hw1).mono ?_ le_rfl
  rintro s8 ⟨hBM8, h8c, h8s⟩
  have a78 := h7s.trans h8s
  refine ⟨?_, ?_, hBM8, ?_, by rw [h8c, h7c, h6c, hc5], ?_⟩
  · rw [a78.get Rsb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k6sb]
  · rw [a78.get Rk (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k6k]
  · rw [a78.get Re (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k6e]
  · exact (((((h1s.trans h2s).trans h3s).trans h4s).trans h5s).trans h6s |>.trans a78).mono
      (by simp [hdrL, setL])
end
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def wbP (L : LibOps) (tb : ℕ) : Prog NR :=
  .seq (L.mul Rt Re RB (tbc tb))
  (.seq (.op (.add Rt Rsb))
  (.seq (L.readBits Rt2 Rt RB (tbc tb))
  (.seq (L.writeBits Rsb RB Rt2 (tbc tb))
  (.seq (.op (.dec Rres))
  (L.writeBits Rt RB Rres (tbc tb))))))
def decomp (L : LibOps) (R : RankOps) (ent1 : EntCode) (tb : ℕ) : Prog NR :=
  .seq (hdrP L tb) (.seq limP (.seq (.ite (.zero Rk) (search0 R ent1 tb) (search1 R ent1 tb)) (wbP L tb)))
def decL : List Reg := hdrL ++ [Rlim, Rv] ++ srchL ++ [Rt, Rt2, Rres]
theorem decL_okw : ∀ q ∈ decL, OkW q := by
  intro q hq
  simp only [decL, List.mem_append] at hq
  rcases hq with ((h | h) | h) | h
  · exact hdrL_okw q h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
  · exact srchL_okw q h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])
section costs
variable (n L C w : ℕ) (hn : 1 ≤ n)
include hn
theorem cost_s0 : 2 + (pc n L C w 12 + (2 + (pc n L C w 12 + (2 + ((1 + 1) +
    (3 + (2 ^ gB n + 1 - 1 + 1) * ((1 + (pc n L C w 12 + (1 + 1))) + 2))))))) ≤ pc n L C w 14 := by
  have h1 := pc1_pb n L C w
  have hP := pc_pos n L C w 12
  have hB1 : 1 ≤ 2 ^ gB n := Nat.one_le_two_pow
  have hP13 := pc_pos n L C w 13
  have hm : (2 ^ gB n + 1 - 1 + 1) * ((1 + (pc n L C w 12 + (1 + 1))) + 2) ≤
      pc n L C w 1 * (6 * pc n L C w 12) := Nat.mul_le_mul (by omega) (by omega)
  have h13 : pc n L C w 1 * pc n L C w 12 = pc n L C w 13 := by rw [← pc_add]
  have : pc n L C w 1 * (6 * pc n L C w 12) = 6 * pc n L C w 13 := by rw [← h13]; ring
  have a1 : 30 * pc n L C w 13 ≤ pc n L C w 14 := pc_absorb n L C w hn 13 30 (by norm_num)
  have a2 := pc_mono n L C w (show 12 ≤ 13 by norm_num)
  omega
theorem cost_s1 : 3 + (2 ^ gB n + 1 - 1 + 1) * ((2 + (pc n L C w 12 + (2 +
    (pc n L C w 12 + (2 + 1))))) + 2) ≤ pc n L C w 14 := by
  have h1 := pc1_pb n L C w
  have hP := pc_pos n L C w 12
  have hB1 : 1 ≤ 2 ^ gB n := Nat.one_le_two_pow
  have hP13 := pc_pos n L C w 13
  have hm : (2 ^ gB n + 1 - 1 + 1) * ((2 + (pc n L C w 12 + (2 + (pc n L C w 12 + (2 + 1))))) + 2) ≤
      pc n L C w 1 * (11 * pc n L C w 12) := Nat.mul_le_mul (by omega) (by omega)
  have h13 : pc n L C w 1 * pc n L C w 12 = pc n L C w 13 := by rw [← pc_add]
  have : pc n L C w 1 * (11 * pc n L C w 12) = 11 * pc n L C w 13 := by rw [← h13]; ring
  have a1 : 30 * pc n L C w 13 ≤ pc n L C w 14 := pc_absorb n L C w hn 13 30 (by norm_num)
  omega
theorem cost_dec : ((libC C w + 1) + (libC C w + (2 + (libC C w + (1 + (libC C w + (12 + 4)))))) +
    ((3 + ((gB n + 1) * (2 + 1) + 1)) + ((pc n L C w 14 + 1) +
      (libC C w + (1 + (libC C w + (libC C w + (1 + libC C w)))))))) ≤ pc n L C w 15 := by
  have h1 := libC_le n L C w hn
  have h2 := pc_mono n L C w (show 2 ≤ 14 by norm_num)
  have h3 := pc_mono n L C w (show 1 ≤ 14 by norm_num)
  have hb : gB n < 2 ^ gB n := Nat.lt_two_pow_self
  have hb1 := le_pc1_b n L C w
  have a1 : 30 * pc n L C w 14 ≤ pc n L C w 15 := pc_absorb n L C w hn 14 30 (by norm_num)
  have hP := pc_pos n L C w 14
  have hB1 : 1 ≤ 2 ^ gB n := Nat.one_le_two_pow
  have hge := pc_ge n L C w hn
  have : (gB n + 1) * (2 + 1) = 3 * gB n + 3 := by ring
  omega
end costs
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {I : ImpOps}
  (H : Hyp L E R ent1 ent2 I) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include H htb htb2
theorem wb_spec {n d b0 bb e v : ℕ} {sS s : St NR} (hb : Base x w n tb d b0 sS s) (he : s.reg Re = e)
    (hsb : s.reg Rsb = bb) (hv : s.reg Rres = v) (he2 : e < gS n) (hfit : bb + gBS n ≤ s.cat.length) :
    Terminates x w (wbP L tb) s
      (fun s' => s'.cat = decC n s.cat bb e v ∧ Stp x w tb [Rt, Rt2, Rres] s s')
      (libC s.cat.length w + (1 + (libC s.cat.length w + (libC s.cat.length w + (1 + libC s.cat.length w))))) := by
  have hL := H.hL
  have hstd := hb.std
  have hW := hstd.2.2.2.2.2.2
  have h2C := two_C hW
  have hwb := wide_b hW
  have hsl := slot_le n e he2
  set C := s.cat.length with hC
  have heb : e * gB n ≤ C := by omega
  have hA : bb + e * gB n + gB n ≤ C := by omega
  have hA' : bb + e * gB n < 2 ^ w := by omega
  have hRB : s.reg RB = gB n := hstd.2.2.1.2.2.2.2.1
  refine Terminates.seq (w_mul hL htb htb2 (r := Rt) (a := Re) (b := RB) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    hstd.2.2.2.1 hstd.2.2.2.2.1 (by simp only [he, hRB]; omega)) (fun s1 h1 => ?_)
  obtain ⟨k1t, h1c, h1s⟩ := h1
  rw [he, hRB] at k1t
  have k1sb : s1.reg Rsb = bb := by rw [h1s.get Rsb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hsb]
  refine Terminates.seq (Terminates.op (Q := fun s2 => s2.reg Rt = bb + e * gB n ∧ s2.cat = s1.cat ∧
    Stp x w tb [Rt] s1 s2) ?_ le_rfl) (fun s2 h2 => ?_)
  · have hop := stp_op (L := [Rt]) htb (.add Rt Rsb) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h1s.rok h1s.hok
    refine ⟨?_, hop.2, hop.1⟩
    simp only [Op.sem, setReg_reg, if_true, k1t, k1sb]
    rw [add_comm, Nat.mod_eq_of_lt hA']
  obtain ⟨k2t, h2c, h2s⟩ := h2
  have a12 := h1s.trans h2s
  have k2B : s2.reg RB = gB n := by rw [a12.get RB (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hRB]
  have hc2 : s2.cat = s.cat := by rw [h2c, h1c]
  have hl2 : s2.cat.length = C := by rw [hc2]
  refine Terminates.seq ((w_readBits hL htb htb2 (d := Rt2) (a := Rt) (len := RB) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h2s.rok h2s.hok (by simp only [k2B]; exact hwb) (by simp only [k2B, k2t, hl2]; exact hA)).mono
    (fun _ h => h) (le_of_eq (by rw [hl2]))) (fun s3 h3 => ?_)
  obtain ⟨k3v, h3c, h3s⟩ := h3
  rw [k2B, k2t, hc2] at k3v
  have a13 := a12.trans h3s
  have k3B : s3.reg RB = gB n := by rw [a13.get RB (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hRB]
  have k3sb : s3.reg Rsb = bb := by rw [a13.get Rsb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hsb]
  have hc3 : s3.cat = s.cat := by rw [h3c, hc2]
  have hl3 : s3.cat.length = C := by rw [hc3]
  refine Terminates.seq ((w_writeBits hL htb htb2 (a := Rsb) (len := RB) (v := Rt2) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h3s.rok h3s.hok (by simp only [k3B]; exact hwb) (by simp only [k3B, k3sb, hl3]; omega)).mono
    (fun _ h => h) (le_of_eq (by rw [hl3]))) (fun s4 h4 => ?_)
  obtain ⟨h4c, h4s⟩ := h4
  rw [k3B, k3sb, k3v, hc3] at h4c
  have a14 := a13.trans h4s
  have hl4 : s4.cat.length = C := by rw [h4c, bitsSet_length]
  refine Terminates.seq (Terminates.op (Q := fun s5 => s5.reg Rres = v - 1 ∧ s5.cat = s4.cat ∧
    Stp x w tb [Rres] s4 s5) ?_ le_rfl) (fun s5 h5 => ?_)
  · have hop := stp_op (L := [Rres]) htb (.dec Rres) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h4s.rok h4s.hok
    refine ⟨?_, hop.2, hop.1⟩
    simp only [Op.sem, setReg_reg, if_true]
    rw [a14.get Rres (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hv]
  obtain ⟨k5v, h5c, h5s⟩ := h5
  have a15 := a14.trans h5s
  have k5B : s5.reg RB = gB n := by rw [a15.get RB (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), hRB]
  have k5t : s5.reg Rt = bb + e * gB n := by
    rw [((h3s.trans h4s).trans h5s).get Rt (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k2t]
  have hl5 : s5.cat.length = C := by rw [h5c, hl4]
  refine ((w_writeBits hL htb htb2 (a := Rt) (len := RB) (v := Rres) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
    (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) h5s.rok h5s.hok (by simp only [k5B]; exact hwb) (by simp only [k5B, k5t, hl5]; exact hA)).mono
    ?_ (le_of_eq (by rw [hl5])))
  rintro s6 ⟨h6c, h6s⟩
  refine ⟨?_, (a15.trans h6s).mono (by simp)⟩
  rw [h6c, k5B, k5t, k5v, h5c, h4c]; rfl
end
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {I : ImpOps}
  (H : Hyp L E R ent1 ent2 I) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include H htb htb2
theorem decomp_spec {n : ℕ} {G : SimpleGraph (Fin n)} {d b0 : ℕ} {s0 : St NR} (hC : Ctx x w n G d b0 s0)
    {sS s : St NR} {c0 : List Bool} {r : ℕ} (hb : Base x w n tb d b0 sS s) (hr : s.reg Rr = r)
    (hrS : r < gS n) (hcomp : CompOK x n d b0 c0 s.cat r) (hlen : c0.length = s.cat.length) :
    Terminates x w (decomp L R ent1 tb) s
      (fun s' => (∀ i, s'.cat.getD i false =
          if bbase n b0 r ≤ i ∧ i < bbase n b0 r + gBS n then c0.getD i false else s.cat.getD i false) ∧
        s'.cat.length = s.cat.length ∧ Stp x w tb decL s s')
      (pc n x.length sS.cat.length w 15) := by
  have hn : 1 ≤ n := hb.std.1
  obtain ⟨e, k, u, hf, he1, he2, hk1, hu, h1, h2, h3, h4, h5⟩ := hcomp
  set bb := bbase n b0 r with hbb
  have hEB := EB_le hb.std
  have hfr := blk_fit (b0 := b0) hrS
  have hfit : bb + gBS n ≤ s.cat.length := by have := hC.hfit; omega
  have hlS : s.cat.length = sS.cat.length := hb.len
  refine Terminates.mono ?_ (fun _ h => h) (cost_dec n x.length sS.cat.length w hn)
  refine Terminates.seq ((hdr_spec H.hL htb htb2 hb hr hrS hC.hd hC.hfit).mono (fun _ h => h)
    (le_of_eq (by rw [hlS]))) (fun s1 h1 => ?_)
  obtain ⟨k1sb, k1k, hBM1, k1e, h1c, h1s⟩ := h1
  rw [h1, h3] at hBM1
  rw [h2] at k1k
  rw [h1] at k1e
  have hb1 := hb.stp h1s hdrL_okw
  refine Terminates.seq (limP_spec htb hb1.std) (fun s2 h2' => ?_)
  obtain ⟨k2l, h2c, h2s⟩ := h2'
  have hb2 := hb1.stp h2s (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl) <;> (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have hBM2 := bm_stp hBM1 h2s (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl) <;> (right; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])))
  have hc2 : s2.cat = s.cat := by rw [h2c, h1c]
  have k2k : s2.reg Rk = k := by rw [h2s.get Rk (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1k]
  have k2e : s2.reg Re = e := by rw [h2s.get Re (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1e]
  have k2sb : s2.reg Rsb = bb := by rw [h2s.get Rsb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1sb]
  have hag : SlotAg n b0 r e s2.cat c0 := by rw [hc2]; exact h5
  refine Terminates.seq (Terminates.ite (B := pc n x.length sS.cat.length w 14)
    (F := fun s3 => s3.reg Rres = srcV c0 bb (gB n) (gB n) 1 e ∧ s3.cat = s2.cat ∧ Stp x w tb srchL s2 s3)
    (fun hz => ?_) (fun hz => ?_)) (fun s3 h3' => ?_)
  · simp only [Cond.eval, beq_iff_eq, k2k] at hz
    obtain ⟨hv, htag⟩ := hf
    rcases htag with ⟨_, hlt⟩ | ⟨hk, _⟩
    · exact (search0_spec H htb htb2 hC hb2 hBM2 k2l hrS he2 hag hv hlt).mono (fun _ h => h)
        (cost_s0 n x.length sS.cat.length w hn)
    · omega
  · simp only [Cond.eval, beq_eq_false_iff_ne, ne_eq, k2k] at hz
    obtain ⟨hv, htag⟩ := hf
    rcases htag with ⟨hk, _⟩ | ⟨_, y, heq, hu', hin, hout⟩
    · omega
    · exact (search1_spec H htb htb2 hC hb2 hBM2 k2l hrS he2 hag hv heq hu' hin hout).mono (fun _ h => h)
        (cost_s1 n x.length sS.cat.length w hn)
  obtain ⟨k3r, h3c, h3s⟩ := h3'
  have hb3 := hb2.stp h3s srchL_okw
  have k3e : s3.reg Re = e := by rw [h3s.get Re (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by simp [srchL]; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k2e]
  have k3sb : s3.reg Rsb = bb := by rw [h3s.get Rsb (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by simp [srchL]; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k2sb]
  have hc3 : s3.cat = s.cat := by rw [h3c, hc2]
  refine (wb_spec H htb htb2 hb3 k3e k3sb k3r he2 (by rw [hc3]; exact hfit)).mono ?_
    (le_of_eq (by rw [hc3, hlS]))
  rintro s4 ⟨h4c, h4s⟩
  rw [hc3] at h4c
  refine ⟨?_, by rw [h4c, decC_length], ((((h1s.trans h2s).trans h3s).trans h4s).mono (by simp [decL]))⟩
  intro i
  rw [h4c]
  exact decC_ok hfit hlen hf he1 he2 h4 h5 i
end
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def restP (L : LibOps) (R : RankOps) (ent1 : EntCode) (tb : ℕ) : Prog NR :=
  .seq (.op (.mov Rr Rstar)) (.loop (.neg (.zero Rr)) (.seq (.op (.dec Rr)) (decomp L R ent1 tb)))
structure RInv (x : List Bool) (w n tb d b0 : ℕ) (c0 : List Bool) (sS s : St NR) : Prop where
  base : Base x w n tb d b0 sS s
  le : s.reg Rr ≤ gS n
  comp : ∀ r, r < s.reg Rr → CompOK x n d b0 c0 s.cat r
  reg : ∀ i, b0 + s.reg Rr * gBS n ≤ i → i < b0 + p1Size n → s.cat.getD i false = c0.getD i false
  out : ∀ i, ¬ (b0 ≤ i ∧ i < b0 + p1Size n) → s.cat.getD i false = sS.cat.getD i false
theorem cost_rest (n L C w : ℕ) (hn : 1 ≤ n) :
    1 + (gS n + 1) * ((1 + pc n L C w 15) + 1) ≤ pc n L C w 18 := by
  have hS : gS n + 1 ≤ pc n L C w 1 := by
    have := S_lt n; have := lg_le_b n; have := le_pc1_b n L C w; omega
  have hP := pc_pos n L C w 15
  have hm : (gS n + 1) * ((1 + pc n L C w 15) + 1) ≤ pc n L C w 1 * (3 * pc n L C w 15) :=
    Nat.mul_le_mul hS (by omega)
  have h16 : pc n L C w 1 * pc n L C w 15 = pc n L C w 16 := by rw [← pc_add]
  have : pc n L C w 1 * (3 * pc n L C w 15) = 3 * pc n L C w 16 := by rw [← h16]; ring
  have a1 : 30 * pc n L C w 16 ≤ pc n L C w 17 := pc_absorb n L C w hn 16 30 (by norm_num)
  have a2 : 30 * pc n L C w 17 ≤ pc n L C w 18 := pc_absorb n L C w hn 17 30 (by norm_num)
  have := pc_pos n L C w 16
  omega
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {I : ImpOps}
  (H : Hyp L E R ent1 ent2 I) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include H htb htb2
theorem rest_step {n : ℕ} {G : SimpleGraph (Fin n)} {d b0 : ℕ} {s0 : St NR} (hC : Ctx x w n G d b0 s0)
    {sS : St NR} {c0 : List Bool} (hlen0 : c0.length = sS.cat.length) (s : St NR)
    (hI : RInv x w n tb d b0 c0 sS s) (hc : (Cond.neg (.zero Rr)).eval x s = true) :
    Terminates x w (.seq (.op (.dec Rr)) (decomp L R ent1 tb)) s
      (fun s' => RInv x w n tb d b0 c0 sS s' ∧ s'.reg Rr < s.reg Rr)
      (1 + pc n x.length sS.cat.length w 15) := by
  simp only [Cond.eval, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
  obtain ⟨r, hr⟩ : ∃ r, s.reg Rr = r + 1 := ⟨s.reg Rr - 1, by omega⟩
  have hrS : r < gS n := by have := hI.le; omega
  refine Terminates.seq (Terminates.op (Q := fun s1 => s1 = Op.sem x w (.dec Rr) s) rfl le_rfl)
    (fun s1 h1 => ?_)
  subst h1
  have hop := stp_op (L := [Rr]) htb (.dec Rr) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hI.base.std.2.2.2.1 hI.base.std.2.2.2.2.1
  have hb1 := hI.base.stp hop.1 (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have k1r : (Op.sem x w (.dec Rr) s).reg Rr = r := by simp only [Op.sem, setReg_reg, if_true, hr]; omega
  have hc1 : (Op.sem x w (.dec Rr) s).cat = s.cat := hop.2
  refine (decomp_spec H htb htb2 hC hb1 k1r hrS (by rw [hc1]; exact hI.comp r (by omega))
    (by rw [hc1, hI.base.len, hlen0])).mono ?_ le_rfl
  rintro s2 ⟨h2bits, h2len, h2s⟩
  rw [hc1] at h2bits h2len
  have hb2 := hb1.stp h2s decL_okw
  have k2r : s2.reg Rr = r := by rw [h2s.get Rr (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) (by simp [decL, hdrL, srchL, setL]; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])), k1r]
  have hfr := blk_fit (b0 := b0) hrS
  refine ⟨⟨hb2, by omega, ?_, ?_, ?_⟩, by omega⟩
  · intro r' hr'
    rw [k2r] at hr'
    apply CompOK_congr _ (hI.comp r' (by omega))
    intro i hi1 hi2 _
    rw [h2bits i, if_neg]
    have : (r' + 1) * gBS n ≤ r * gBS n := Nat.mul_le_mul_right _ hr'
    unfold bbase at *; rw [add_mul] at this; omega
  · intro i hi1 hi2
    rw [k2r] at hi1
    rw [h2bits i]
    split_ifs with h
    · rfl
    · apply hI.reg i _ hi2
      rw [hr, add_mul]; unfold bbase at h; omega
  · intro i hi
    rw [h2bits i, if_neg (by unfold bbase at *; omega)]
    exact hI.out i hi
end
end CatalyticMatching.Impl.P1x
namespace CatalyticMatching.Impl.P1x
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
section
variable {L : LibOps} {E : EngOps} {R : RankOps} {ent1 ent2 : EntCode} {I : ImpOps}
  (H : Hyp L E R ent1 ent2 I) {tb : ℕ} (htb : 64 ≤ tb) (htb2 : tb + p1Tot ≤ NR)
include H htb htb2
theorem rest_main {n : ℕ} {G : SimpleGraph (Fin n)} {d b0 : ℕ} {s0 : St NR} (hC : Ctx x w n G d b0 s0)
    {s2 : St NR} {rs : ℕ} (hstd : StdPre x w n s2) (hrs : s2.reg Rstar = rs) (hrsS : rs ≤ gS n)
    (hd2 : s2.reg Rd = d) (hb2 : s2.reg P1Base = b0)
    (hcomp : ∀ r, r < rs → CompOK x n d b0 s0.cat s2.cat r)
    (hreg : ∀ i, b0 + rs * gBS n ≤ i → i < b0 + p1Size n → s2.cat.getD i false = s0.cat.getD i false)
    (hlen0 : s0.cat.length = s2.cat.length) :
    Terminates x w (restP L R ent1 tb) s2 (P1RestPost x w b0 tb n s0 s2)
      (pc n x.length s2.cat.length w 18) := by
  have hn : 1 ≤ n := hstd.1
  have hbase : Base x w n tb d b0 s2 s2 := ⟨hstd, hd2, hb2, fun _ _ _ _ => rfl, rfl, rfl⟩
  refine Terminates.mono ?_ (fun _ h => h) (cost_rest n x.length s2.cat.length w hn)
  refine Terminates.seq (Terminates.op (Q := fun s1 => s1 = Op.sem x w (.mov Rr Rstar) s2) rfl le_rfl)
    (fun s1 h1 => ?_)
  subst h1
  have hop := stp_op (L := [Rr]) htb (.mov Rr Rstar) (by (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn])) hstd.2.2.2.1 hstd.2.2.2.2.1
  have hb1 := hbase.stp hop.1 (by simp only [List.mem_singleton]; rintro q rfl; (simp (config := { decide := true }) [Rsb, Rt, Rv, Rres, Rm, Rt1, Rlim, Rt2, Rstar, Rd, Rr, Re, Rk, Ru, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RN, RS, RLg, RB, RBS, R4Lg, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, rg_val', rg_inj, setL, OkW, OpIn]))
  have k1r : (Op.sem x w (.mov Rr Rstar) s2).reg Rr = rs := by
    simp only [Op.sem, setReg_reg, if_true, hrs]
  have hc1 : (Op.sem x w (.mov Rr Rstar) s2).cat = s2.cat := hop.2
  have hI1 : RInv x w n tb d b0 s0.cat s2 (Op.sem x w (.mov Rr Rstar) s2) :=
    ⟨hb1, by rw [k1r]; exact hrsS, by rw [k1r, hc1]; exact hcomp, by rw [k1r, hc1]; exact hreg,
      fun i _ => by rw [hc1]⟩
  refine (Terminates.loop (RInv x w n tb d b0 s0.cat s2) (fun s => s.reg Rr)
    (1 + pc n x.length s2.cat.length w 15) (rest_step H htb htb2 hC hlen0) _ hI1).mono ?_
    (Nat.mul_le_mul_right _ (by rw [k1r]; omega))
  rintro s3 ⟨hI, hc⟩
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine ⟨hI.base.len, ?_, hI.base.fr, hI.base.out, hI.base.std.2.2.2.1, hI.base.std.2.2.2.2.1⟩
  intro i
  split_ifs with h
  · exact hI.reg i (by rw [hc]; omega) h.2
  · exact hI.out i h
end
end CatalyticMatching.Impl.P1x
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def mkP1 (L : LibOps) (_E : EngOps) (R : RankOps) (ent1 : EntCode) (I : ImpOps) : P1Ops :=
  ⟨fun tb => P1x.fwdP L I R ent1 tb, fun tb => P1x.restP L R ent1 tb⟩
theorem mkP1_ok (L : LibOps) (E : EngOps) (R : RankOps) (ent1 ent2 : EntCode) (I : ImpOps)
    (hL : LibOK L) (hE : EngOK E) (hR : RankOK E R) (hO : OracleOK ent1 ent2) (hI : ImpOK E I)
    (hB : Bridge1) (hJ : RankJump) (hD : DefiPersist) (hGL : GeelenLocalOpt) :
    P1OK (mkP1 L E R ent1 I) := by
  have H : P1x.Hyp L E R ent1 ent2 I := ⟨hL, hE, hR, hO, hI, hB, hJ, hD, hGL⟩
  refine ⟨?_⟩
  intro x w n G d b0 tb s0 hx hstd hDd hN hdn hb0 hfit htb htb2
  have hC : P1x.Ctx x w n G d b0 s0 := ⟨hx, hstd, hdn, hfit⟩
  refine (P1x.fwd_main H htb htb2 hC hDd hN hb0).mono ?_ (P1x.pc_mono _ _ _ _ (by norm_num))
  rintro s1 ⟨hP, hF⟩
  refine ⟨hP, ?_⟩
  intro s2 hstd2 hreg2 hlen2 hbits2
  have hlen01 : s1.cat.length = s0.cat.length := hP.2.2.2.2.2.2.1
  have hb1 : s1.reg P1Base = b0 := hP.2.2.2.2.2.2.2.2.2.1
  have hP1 : ∀ q : Reg, 36 ≤ q.val → q.val < 48 → s2.reg q = s1.reg q := fun q h1 h2 => hreg2 q ⟨h1, h2⟩
  have hrs : s2.reg P1x.Rstar = s1.reg P1x.Rstar := hP1 _ (by decide) (by decide)
  have hrd : s2.reg P1x.Rd = d := by rw [hP1 _ (by decide) (by decide)]; exact hF.rd
  have hrb : s2.reg P1Base = b0 := by rw [hP1 _ (by decide) (by decide)]; exact hb1
  have hfr := hF.rstar
  refine (P1x.rest_main H htb htb2 hC hstd2 hrs hfr hrd hrb ?_ ?_ (by rw [hlen2, hlen01])).mono
    (fun _ h => h) (le_of_eq_of_le (by rw [hlen2, hlen01]) (P1x.pc_mono _ _ _ _ (by norm_num)))
  · intro r hr
    apply P1x.CompOK_congr _ (hF.comp r hr)
    intro i hi1 hi2 _
    have := P1x.blk_fit (n := n) (b0 := b0) (lt_of_lt_of_le hr hfr)
    exact hbits2 i (by unfold P1x.bbase at hi1; omega) (by omega)
  · intro i hi1 hi2
    rw [hbits2 i (by omega) hi2]
    exact hF.rest i hi1 hi2
end CatalyticMatching.Impl
end


