-- Prove2me | Definitions.hex_3c.hex_42.Def_CMatch_P2B
-- name    : CMatch_P2B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:28:51.811936+00:00
-- url     : https://prove2.me/theorems/3c42d921-99dd-5cda-8e5e-dc569a375ec6
-- title:
--   Catalytic matching: Phase 2 (part B)
-- statement:
--   Phase 2: weight blocks from the catalyst are tested with the threshold criterion of Lemma 3.10; an isolating block yields the perfect matching of the dummy graph which is output; otherwise blocks are compressed, with a self-reduction fallback. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_3d.hex_aa.Def_CMatch_OR
import Definitions.hex_18.hex_79.Def_CMatch_P1A
import Definitions.hex_86.hex_94.Def_CMatch_P2A

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
section
variable (L : LibOps) (hL : LibOK L) (R : RankOps) (ent2 : EntCode)
include hL
theorem dvT (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode) (hO : OracleOK ent1 ent2)
    {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR} (hc : Ctx x w n d a wb tb s) (md : ℕ) (hmd : md ≤ 2)
    (ri rj out : Reg) (hloc : ∀ q ∈ [ri, rj, out], 64 ≤ q.val ∧ q.val < tb + 64) :
    Terminates x w (dvP L R ent2 md ri rj out (tb + 64)) s
      (fun s' => s'.reg out = detVal (gK n) (DZ x s.cat n (pA n d a wb) md (s.reg ri) (s.reg rj)) ∧
        SP x w (fun q => q = RMd ∨ q = RMi ∨ q = RMj ∨ q = out ∨ Scr (tb + 64) 216 q) s s')
      (Bb x.length s.cat.length w n ^ 36) := by
  have hT := hc.hT
  refine (dvP_spec L hL E hE R hR ent1 ent2 hO n d md hmd ri rj out (tb + 64) s (by omega)
    (by have := hT.le; show _ ≤ 512; omega) hloc hc.hS hc.RDd hc.RDim hc.hdn hc.ready).mono ?_ le_rfl
  rintro s' ⟨h1, h2, h3, h4, h5, h6, -⟩
  exact ⟨by rw [h1, hc.DZ], h2, h3, h4, h5, h6⟩
theorem adjT {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR} (hc : Ctx x w n d a wb tb s)
    (ri rj out t : Reg) (hloc : ∀ q ∈ [ri, rj, out, t], 64 ≤ q.val ∧ q.val < tb + 64)
    (hot : out ≠ t) (hor : out ≠ ri) (hoj : out ≠ rj) (hti : t ≠ ri) (htj : t ≠ rj) :
    Terminates x w (adjP L ri rj out t (tb + 64)) s
      (fun s' => s'.reg out = (if adjX x n d (s.reg ri) (s.reg rj) then 1 else 0) ∧
        SP x w (fun q => q = out ∨ q = t ∨ Scr (tb + 64) 8 q) s s')
      (Bb x.length s.cat.length w n ^ 3) := by
  have hT := hc.hT
  have hz := hc.sz
  have hLC := hz.hLC
  have hcl := hz.le_base
  have hBg := hz.Bb_ge
  have hB16 := hz.b16
  have hbig : 4 * (x.length + 2) * (x.length + 2) < 2 ^ w := by
    apply hz.lt_w
    have hLC' := hz.hLC
    have h0 := Nat.zero_le (2 ^ gB n)
    have hT' : x.length + 2 ≤ 2 ^ gB n + s.cat.length + gK n + 16 := by omega
    have h4 : 16 ≤ 2 ^ gB n + s.cat.length + gK n + 16 := by omega
    generalize 2 ^ gB n + s.cat.length + gK n + 16 = T at *
    calc 4 * (x.length + 2) * (x.length + 2) ≤ T * T * T := by
          have := Nat.mul_le_mul hT' hT'
          nlinarith
      _ = T ^ 3 := by ring
      _ ≤ T ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hw1 : 1 ≤ w := by have := hz.b_lt_w; omega
  refine (adjP_spec L hL n d ri rj out t (tb + 64) s (by have := hT.1; omega)
    (by have := hT.le; show tb + 64 + 8 ≤ 512; omega) hloc hot hor hoj hti htj hc.R hc.H hw1 hc.RN hc.RDim
    hc.xlen hbig).mono ?_ ?_
  · rintro s' ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have := pow_step hB16 1 (l := 2); have := pow_step hB16 2 (l := 3)
    have : 20 * (w + 2) + 10 * (2 * x.length + 6) + 20 ≤ 256 * Bb x.length s.cat.length w n := by
      omega
    generalize Bb x.length s.cat.length w n ^ 3 = B3 at *
    generalize Bb x.length s.cat.length w n ^ 2 = B2 at *; simp only [pow_one] at *; omega
theorem testP_spec {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR} (hc : Ctx x w n d a wb tb s)
    (h7 : s.reg (lc tb 7) ≤ gK n) (h8 : s.reg (lc tb 8) ≤ gK n)
    (h22 : s.reg (lc tb 22) < 2 ^ gB n) :
    Terminates x w (testP L tb) s
      (fun s' => SP x w (MB tb) s s' ∧
        ((s.reg (lc tb 7) < gK n ∧ s.reg (lc tb 8) < gK n ∧
          s.reg (lc tb 7) / gs n = s.reg (lc tb 8) / gs n + s.reg (lc tb 22) + s.reg (lc tb 22)) →
          s'.reg (lc tb 10) = 1 ∧ s'.reg (lc tb 6) = s.reg (lc tb 14)) ∧
        (¬ (s.reg (lc tb 7) < gK n ∧ s.reg (lc tb 8) < gK n ∧
          s.reg (lc tb 7) / gs n = s.reg (lc tb 8) / gs n + s.reg (lc tb 22) + s.reg (lc tb 22)) →
          s'.reg (lc tb 10) = s.reg (lc tb 10) ∧ s'.reg (lc tb 6) = s.reg (lc tb 6)))
      (Bb x.length s.cat.length w n ^ 3 + 2) := by
  have hT := hc.hT
  unfold testP
  refine Terminates.ite' (fun hc1 => ?_) (fun hc1 => Terminates.skip' ?_) le_rfl
  · simp only [eval_lt, decide_eq_true_eq, hc.RK] at hc1
    refine Terminates.ite' (fun hc2 => ?_) (fun hc2 => Terminates.skip' ?_) le_rfl
    · simp only [eval_lt, decide_eq_true_eq, hc.RK] at hc2
      refine (cmpP_spec L hL hc h7 h8 h22).mono ?_ le_rfl
      rintro s' ⟨h1, h2, h3⟩
      exact ⟨h1, fun e => h2 e.2.2, fun e => h3 (fun e' => e ⟨hc1, hc2, e'⟩)⟩
    · simp only [eval_lt, decide_eq_false_iff_not, not_lt, hc.RK] at hc2
      exact ⟨SP.refl _ hc.R hc.H, fun e => absurd e.2.1 (by omega), fun _ => ⟨rfl, rfl⟩⟩
  · simp only [eval_lt, decide_eq_false_iff_not, not_lt, hc.RK] at hc1
    exact ⟨SP.refl _ hc.R hc.H, fun e => absurd e.1 (by omega), fun _ => ⟨rfl, rfl⟩⟩
theorem innerP_spec (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR}
    (hc : Ctx x w n d a wb tb s) (hk : s.reg (lc tb 4) < n + d) (hl : s.reg (lc tb 5) < n + d) :
    Terminates x w (innerP L R ent2 tb) s
      (fun s' => SP x w (MB tb) s s' ∧
        (ThrAt x s.cat n d a wb (s.reg (lc tb 4)) (s.reg (lc tb 5)) →
          s'.reg (lc tb 10) = 1 ∧ s'.reg (lc tb 6) = s.reg (lc tb 4) * gN2 n + s.reg (lc tb 5)) ∧
        (¬ ThrAt x s.cat n d a wb (s.reg (lc tb 4)) (s.reg (lc tb 5)) →
          s'.reg (lc tb 10) = s.reg (lc tb 10) ∧ s'.reg (lc tb 6) = s.reg (lc tb 6)))
      (3 * Bb x.length s.cat.length w n ^ 36) := by
  have hT := hc.hT
  have hT1 := hT.1
  have hT2 := hT.le
  have hz := hc.sz
  have hB16 := hz.b16
  set k := s.reg (lc tb 4)
  set l := s.reg (lc tb 5)
  set B := Bb x.length s.cat.length w n with hB
  have hloc : ∀ m, m < 64 → 64 ≤ (lc tb m).val ∧ (lc tb m).val < tb + 64 := fun m hm =>
    ⟨lc_ge hT hm, lc_lt hT hm⟩
  unfold innerP
  refine Terminates.seq' (dvT L hL R ent2 E hE hR ent1 hO hc 1 (by norm_num) (lc tb 4) (lc tb 5)
    (lc tb 7) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl | rfl) <;> exact hloc _ (by norm_num)))
    (fun s1 hs1 => ?_) (B₂ := 2 * B ^ 36) (by rw [← hB]; omega)
  obtain ⟨h1v, h1⟩ := hs1
  have h1' := h1.mono (dvMB hT (by norm_num) (by norm_num))
  have hc1 : Ctx x w n d a wb tb s1 := hc.sp (h1'.mono MB_MP)
  have h1k : s1.reg (lc tb 4) = k := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
  have h1l : s1.reg (lc tb 5) = l := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
  have h1c : s1.cat = s.cat := h1.2.1
  refine Terminates.seq' (dvT L hL R ent2 E hE hR ent1 hO hc1 2 (by norm_num) (lc tb 4) (lc tb 5)
    (lc tb 8) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl | rfl) <;> exact hloc _ (by norm_num)))
    (fun s2 hs2 => ?_) (B₂ := B ^ 36) (by rw [h1c, ← hB]; omega)
  obtain ⟨h2v, h2⟩ := hs2
  have h2' := h2.mono (dvMB hT (by norm_num) (by norm_num))
  have hc2 : Ctx x w n d a wb tb s2 := hc1.sp (h2'.mono MB_MP)
  have h2k : s2.reg (lc tb 4) = k := by rw [h2.reg (q := lc tb 4) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h1k]
  have h2l : s2.reg (lc tb 5) = l := by rw [h2.reg (q := lc tb 5) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h1l]
  have h27 : s2.reg (lc tb 7) = s1.reg (lc tb 7) := h2.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
  have h2c : s2.cat = s.cat := h2.2.1.trans h1c
  rw [h1c] at h2v
  refine Terminates.seq' (wvP_spec L hL hc2 (by rw [h2k]; exact hk) (by rw [h2l]; exact hl))
    (fun s3 hs3 => ?_) (B₂ := B ^ 3 + 2) ?_
  rotate_left
  · rw [h2c, ← hB]
    have := pow_step hB16 3 (l := 4)
    have : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ (by omega)
    have : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have : B ^ 4 ≤ B ^ 36 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  obtain ⟨h3i, h3w, h3⟩ := hs3
  simp only [h2k, h2l, h2c] at h3i h3w
  have h3' := h3.mono (M3w_MB hT)
  have hc3 : Ctx x w n d a wb tb s3 := hc2.sp (h3'.mono MB_MP)
  have h37 : s3.reg (lc tb 7) = detVal (gK n) (DZ x s.cat n (pA n d a wb) 1 k l) := by
    rw [h3.reg (q := lc tb 7) (by unfold M3w; (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h27, h1v]
  have h38 : s3.reg (lc tb 8) = detVal (gK n) (DZ x s.cat n (pA n d a wb) 2 k l) := by
    rw [h3.reg (q := lc tb 8) (by unfold M3w; (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h2v, h1k, h1l]
  have hD1 := DZ_lt (x := x) hc.ha hc.hdn s.cat wb 1 k l
  have hD2 := DZ_lt (x := x) hc.ha hc.hdn s.cat wb 2 k l
  have h3c : s3.cat = s.cat := h3.2.1.trans h2c
  refine (testP_spec L hL hc3 (by rw [h37]; exact detVal_le hD1) (by rw [h38]; exact detVal_le hD2)
    (by rw [h3w]; unfold wV; exact lt_of_lt_of_le (bitsVal_lt _ _ _) le_rfl)).mono ?_ ?_
  · rintro s4 ⟨h4, h4a, h4b⟩
    have key : ThrAt x s.cat n d a wb k l ↔
        (s3.reg (lc tb 7) < gK n ∧ s3.reg (lc tb 8) < gK n ∧
          s3.reg (lc tb 7) / gs n = s3.reg (lc tb 8) / gs n + s3.reg (lc tb 22) + s3.reg (lc tb 22)) := by
      rw [h37, h38, h3w, thr_test hD1 hD2]; rfl
    refine ⟨((h1'.trans h2').trans h3').trans h4, fun e => ?_, fun e => ?_⟩
    · obtain ⟨a1, a2⟩ := h4a (key.1 e)
      exact ⟨a1, by rw [a2, h3i]⟩
    · obtain ⟨a1, a2⟩ := h4b (fun e' => e (key.2 e'))
      rw [a1, a2, h3.reg (q := lc tb 10) (by unfold M3w; (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h2.reg (q := lc tb 10) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)),
        h1.reg (q := lc tb 10) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h3.reg (q := lc tb 6) (by unfold M3w; (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)),
        h2.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h1.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))]
      try exact ⟨rfl, rfl⟩
  · rw [h3c, ← hB]
theorem bodyT_spec (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR}
    (hc : Ctx x w n d a wb tb s) (hk : s.reg (lc tb 4) < n + d) (hl : s.reg (lc tb 5) < n + d) :
    Terminates x w (bodyT L R ent2 tb) s
      (fun s' => SP x w (MB tb) s s' ∧
        ((s.reg (lc tb 4) < s.reg (lc tb 5) ∧ adjX x n d (s.reg (lc tb 4)) (s.reg (lc tb 5)) = true ∧
          ThrAt x s.cat n d a wb (s.reg (lc tb 4)) (s.reg (lc tb 5))) →
          s'.reg (lc tb 10) = 1 ∧ s'.reg (lc tb 6) = s.reg (lc tb 4) * gN2 n + s.reg (lc tb 5)) ∧
        (¬ (s.reg (lc tb 4) < s.reg (lc tb 5) ∧ adjX x n d (s.reg (lc tb 4)) (s.reg (lc tb 5)) = true ∧
          ThrAt x s.cat n d a wb (s.reg (lc tb 4)) (s.reg (lc tb 5))) →
          s'.reg (lc tb 10) = s.reg (lc tb 10) ∧ s'.reg (lc tb 6) = s.reg (lc tb 6)))
      (4 * Bb x.length s.cat.length w n ^ 36) := by
  have hT := hc.hT
  have hT1 := hT.1
  have hT2 := hT.le
  have hz := hc.sz
  have hB16 := hz.b16
  set k := s.reg (lc tb 4)
  set l := s.reg (lc tb 5)
  set B := Bb x.length s.cat.length w n with hB
  have hB3 : B ^ 3 + 2 ≤ B ^ 36 := by
    have := pow_step hB16 3 (l := 4)
    have : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ (by omega)
    have : B ^ 4 ≤ B ^ 36 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hloc : ∀ m, m < 64 → 64 ≤ (lc tb m).val ∧ (lc tb m).val < tb + 64 := fun m hm =>
    ⟨lc_ge hT hm, lc_lt hT hm⟩
  unfold bodyT
  refine Terminates.ite' (B := B ^ 3 + 3 * B ^ 36 + 1) (fun hlt => ?_) (fun hlt => Terminates.skip' ?_)
    (by omega)
  · simp only [eval_lt, decide_eq_true_eq] at hlt
    refine Terminates.seq' (adjT L hL hc (lc tb 4) (lc tb 5) (lc tb 11) (lc tb 12)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro q (rfl | rfl | rfl | rfl) <;> exact hloc _ (by norm_num))
      (lc_ne hT) (lc_ne hT) (lc_ne hT) (lc_ne hT) (lc_ne hT)) (fun s1 hs1 => ?_)
      (B₂ := 3 * B ^ 36 + 1) (by rw [← hB]; omega)
    obtain ⟨h1v, h1⟩ := hs1
    have h1' := h1.mono (Mr2_MB hT (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have hc1 : Ctx x w n d a wb tb s1 := hc.sp (h1'.mono MB_MP)
    have h1k : s1.reg (lc tb 4) = k := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
    have h1l : s1.reg (lc tb 5) = l := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
    have h1c : s1.cat = s.cat := h1.2.1
    have h110 : s1.reg (lc tb 10) = s.reg (lc tb 10) := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
    have h16 : s1.reg (lc tb 6) = s.reg (lc tb 6) := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
    refine Terminates.ite' (B := 3 * B ^ 36) (fun hc2 => Terminates.skip' ?_) (fun hc2 => ?_) le_rfl
    · simp only [eval_zero, h1v, beq_iff_eq] at hc2
      have hadj : adjX x n d k l = false := by
        by_contra hne; simp only [Bool.not_eq_false] at hne; rw [if_pos hne] at hc2; exact absurd hc2 (by norm_num)
      refine ⟨h1', fun e => by rw [hadj] at e; exact absurd e.2.1 (by simp), fun _ => ⟨h110, h16⟩⟩
    · simp only [eval_zero, h1v, beq_eq_false_iff_ne, ne_eq] at hc2
      have hadj : adjX x n d k l = true := by
        by_contra hne; simp only [Bool.not_eq_true] at hne; rw [hne] at hc2; exact hc2 (by simp)
      refine (innerP_spec L hL R ent2 E hE hR ent1 hO hc1 (by rw [h1k]; exact hk)
        (by rw [h1l]; exact hl)).mono ?_ (by rw [h1c])
      rintro s2 ⟨h2, h2a, h2b⟩
      rw [h1k, h1l, h1c] at h2a h2b
      refine ⟨h1'.trans h2, fun e => h2a e.2.2, fun e => ?_⟩
      have := h2b (fun e' => e ⟨hlt, hadj, e'⟩)
      rw [this.1, this.2, h110, h16]; exact ⟨rfl, rfl⟩
  · simp only [eval_lt, decide_eq_false_iff_not, not_lt] at hlt
    exact ⟨SP.refl _ hc.R hc.H, fun e => absurd e.1 (by omega), fun _ => ⟨rfl, rfl⟩⟩
theorem thrScan_spec (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR}
    (hc : Ctx x w n d a wb tb s) :
    Terminates x w (thrScan L R ent2 tb) s
      (fun s' => SP x w (MS tb) s s' ∧
        TS x s.cat n d a wb (s'.reg (lc tb 10)) (s'.reg (lc tb 6)) (n + d) 0)
      (Bb x.length s.cat.length w n ^ 40) := by
  have hT := hc.hT
  have hT1 := hT.1
  have hT2 := hT.le
  have hz := hc.sz
  have hB16 := hz.b16
  have hN2 := hc.N2
  set B := Bb x.length s.cat.length w n with hB
  have hNB : n + d + 1 ≤ B := by
    have := hz.Bb_ge; have := hz.hN2; have := hz.b_le_base; omega
  have hNw : n + d < 2 ^ w := by have := hz.base_lt_w; have := hz.hN2; have := hz.b_le_base; omega
  unfold thrScan
  refine T_op_seq ?_ |>.mono (fun _ h => h) (loop2_cost hB16 hNB le_rfl)
  rw [sem_clr]
  set s1 := setReg s (lc tb 10) 0 with hs1
  have h01 : SP x w (MS tb) s s1 := SP.set hc.R hc.H (MS_lc hT (by norm_num) (by norm_num))
    (Nat.two_pow_pos w)
  have hD1 : s1.reg RDim = n + d := by
    rw [h01.reg (q := RDim) (by unfold MS; (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))]; exact hc.RDim
  let J : ℕ → ℕ → St NR → Prop := fun k l s' =>
    SP x w (MS tb) s s' ∧ Ctx x w n d a wb tb s' ∧
      TS x s.cat n d a wb (s'.reg (lc tb 10)) (s'.reg (lc tb 6)) k l
  have hJset : ∀ k l s' (m : ℕ) (v : ℕ), 4 ≤ m → m < 6 → v ≤ n + d → J k l s' →
      J k l (setReg s' (lc tb m) v) := by
    rintro k l s' m v hm hm' hv ⟨j1, j2, j3⟩
    have hset : SP x w (MS tb) s' (setReg s' (lc tb m) v) :=
      SP.set j1.2.2.2.1 j1.2.2.2.2 (MS_lc hT hm (by omega)) (by omega)
    refine ⟨j1.trans hset, j2.sp (hset.mono MS_MP), ?_⟩
    rw [setReg_reg_ne _ _ (lc_ne hT (by norm_num) (by omega) (by omega)),
      setReg_reg_ne _ _ (lc_ne hT (by norm_num) (by omega) (by omega))]
    exact j3
  refine (forC2_spec (i := lc tb 4) (j := lc tb 5) (ni := RDim) (nj := RDim) (body := bodyT L R ent2 tb)
    J (n + d) (n + d) (4 * B ^ 36) hNw hNw (lc_ne hT) (lc_ne_rg hT (by norm_num) (by norm_num))
    (lc_ne_rg hT (by norm_num) (by norm_num)) (lc_ne_rg hT (by norm_num) (by norm_num))
    (lc_ne_rg hT (by norm_num) (by norm_num))
    (fun k l s' v hv hJ => hJset k l s' 4 v (by norm_num) (by norm_num) hv hJ)
    (fun k l s' v hv hJ => hJset k l s' 5 v (by norm_num) (by norm_num) hv hJ)
    ?_ ?_ s1 ⟨h01, hc.sp (h01.mono MS_MP), Or.inl ⟨by simp [hs1], fun i j h => by omega⟩⟩
    hD1 hD1).mono ?_ le_rfl
  · rintro k s' ⟨j1, j2, j3 | j3⟩
    · refine ⟨j1, j2, Or.inl ⟨j3.1, fun i j h hij hj => j3.2 i j ?_ hij hj⟩⟩
      omega
    · exact ⟨j1, j2, Or.inr j3⟩
  · intro k l s' hk hl hJ hi hj _ _
    obtain ⟨j1, j2, j3⟩ := hJ
    have hcat : s'.cat = s.cat := j1.2.1
    refine (bodyT_spec L hL R ent2 E hE hR ent1 hO j2 (by rw [hi]; exact hk)
      (by rw [hj]; exact hl)).mono ?_ (by rw [hcat])
    rintro s'' ⟨h1, h2, h3⟩
    rw [hi, hj, hcat] at h2 h3
    have hc'' := j2.sp (h1.mono MB_MP)
    refine ⟨⟨j1.trans (h1.mono MB_MS), hc'', ?_⟩, by rw [h1.reg (nMB_lc hT (Or.inl (by norm_num))), hi],
      by rw [h1.reg (nMB_lc hT (Or.inl (by norm_num))), hj], hc''.RDim, hc''.RDim⟩
    by_cases hthr : k < l ∧ adjX x n d k l = true ∧ ThrAt x s.cat n d a wb k l
    · obtain ⟨e1, e2⟩ := h2 hthr
      exact Or.inr ⟨e1, k, l, hthr.1, hl, hthr.2.1, hthr.2.2, e2⟩
    · obtain ⟨e1, e2⟩ := h3 hthr
      rw [e1, e2]
      rcases j3 with ⟨t1, t2⟩ | t
      · refine Or.inl ⟨t1, fun i j hb hij hj' hadj hth => ?_⟩
        rcases hb with hb | ⟨rfl, hb⟩
        · exact t2 i j (Or.inl hb) hij hj' hadj hth
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
          · exact t2 i j (Or.inr ⟨rfl, hb⟩) hij hj' hadj hth
          · exact hthr ⟨hij, hadj, hth⟩
      · exact Or.inr t
  · rintro s' ⟨⟨j1, -, j3⟩, -, -⟩
    exact ⟨j1, j3⟩
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
theorem idx_inj {p q i j m : ℕ} (hq : q < m) (hj : j < m) (h : p * m + q = i * m + j) :
    p = i ∧ q = j := by
  have hm : 0 < m := by omega
  have e1 : (p * m + q) / m = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hq, zero_add]
  have e2 : (i * m + j) / m = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, zero_add]
  have e3 : (p * m + q) % m = q := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have e4 : (i * m + j) % m = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  constructor
  · rw [← e1, ← e2, h]
  · rw [← e3, ← e4, h]
theorem idx_lt' {p q m : ℕ} (hp : p < m) (hq : q < m) : p * m + q < m * m := by
  calc p * m + q < p * m + m := by omega
    _ = (p + 1) * m := by ring
    _ ≤ m * m := Nat.mul_le_mul_right _ hp
def pM (n d : ℕ) (a : Src) (wb md i0 j0 : ℕ) : OPar :=
  ⟨n + d, d, a.sb, a.st, a.sw, a.sp, 0, 0, 0, 0, 0, 0, 0, 0, wb, gB n, gB n, md, i0, j0⟩
theorem pA_with (n d : ℕ) (a : Src) (wb md i0 j0 : ℕ) :
    { pA n d a wb with md := md, mi := i0, mj := j0 } = pM n d a wb md i0 j0 := rfl
theorem wZ_congr_entry {n d : ℕ} {a : Src} (ha : AOK n a) (hdn : d ≤ n) (x c c' : List Bool)
    (wb md i0 j0 : ℕ) (hdiag : ∀ p, p < n + d → adjX x n d p p = false) (hmd : md = 1 ∨ md = 2)
    (hj0 : j0 < gN2 n)
    (hsrc : ∀ t, t < gRC n → c.getD t false = c'.getD t false)
    (hw : ∀ f, f < gS n → f ≠ 0 → f ≠ i0 * gN2 n + j0 →
      bitsVal c (wb + f * gB n) (gB n) = bitsVal c' (wb + f * gB n) (gB n))
    (p q : ℕ) (hp : p < n + d) (hq : q < n + d) :
    wZ x c n (gN2 n) (gs n) (pM n d a wb md i0 j0) p q =
      wZ x c' n (gN2 n) (gs n) (pM n d a wb md i0 j0) p q := by
  have hN2 : n + d ≤ gN2 n := by unfold gN2; omega
  have hp2 : p < gN2 n := by omega
  have hq2 : q < gN2 n := by omega
  have haV : ∀ u v, u < gN2 n → v < gN2 n →
      aV c (gN2 n) (pM n d a wb md i0 j0) u v = aV c' (gN2 n) (pM n d a wb md i0 j0) u v := by
    intro u v hu hv
    unfold aV srcV
    have hc1 : ¬ ((pM n d a wb md i0 j0).pe ≠ 0 ∧ u * gN2 n + v = (pM n d a wb md i0 j0).pi) :=
      fun h => h.1 rfl
    rw [if_neg hc1, if_neg hc1]
    congr 1
    apply KA.bitsVal_congr
    intro t ht
    apply hsrc
    have := ha.2.2 (u * gN2 n + v) (by unfold gS; exact idx_lt' hu hv)
    show a.sb + (u * gN2 n + v) * a.st + t < gRC n
    have ht' : t < a.sw := ht
    omega
  have hslot : ∀ u v, u < v → u < gN2 n → v < gN2 n → ¬ (u = i0 ∧ v = j0) →
      wV c (gN2 n) (pM n d a wb md i0 j0) u v = wV c' (gN2 n) (pM n d a wb md i0 j0) u v := by
    intro u v huv hu hv hne'
    unfold wV
    show bitsVal c (wb + (u * gN2 n + v) * gB n) (gB n) = bitsVal c' (wb + (u * gN2 n + v) * gB n) (gB n)
    apply hw _ (by unfold gS; exact idx_lt' hu hv) (by
      intro h0; have : v = 0 := by omega
      omega)
    intro e
    exact hne' (idx_inj hv hj0 e)
  unfold wZ
  have em : (pM n d a wb md i0 j0).md = md := rfl
  have ei : (pM n d a wb md i0 j0).mi = i0 := rfl
  have ej : (pM n d a wb md i0 j0).mj = j0 := rfl
  have ed : (pM n d a wb md i0 j0).d = d := rfl
  rw [em, ei, ej]
  by_cases h1 : md = 1 ∧ (p = i0 ∧ q = j0 ∨ p = j0 ∧ q = i0)
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : md = 2 ∧ (p = i0 ∨ p = j0 ∨ q = i0 ∨ q = j0)
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2]
  have hpq : ¬ ((p = i0 ∧ q = j0) ∨ (p = j0 ∧ q = i0)) := by
    intro hh
    rcases hmd with hm | hm
    · exact h1 ⟨hm, hh⟩
    · rcases hh with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact h2 ⟨hm, Or.inl e1⟩
      · exact h2 ⟨hm, Or.inr (Or.inl e1)⟩
  unfold wZ0 adjM
  rw [keepM_mf0 rfl, keepM_mf0 rfl, ed]
  by_cases hadj : adjX x n d p q = true
  · have hne : p ≠ q := by
      rintro rfl; rw [hdiag p hp] at hadj; exact absurd hadj (by simp)
    rw [hadj, Bool.and_true, if_pos rfl, if_pos rfl]
    by_cases hlt : p < q
    · rw [if_pos hlt, if_pos hlt, haV p q hp2 hq2,
        hslot p q hlt hp2 hq2 (fun e => hpq (Or.inl e))]
    · rw [if_neg hlt, if_neg hlt, haV q p hq2 hp2,
        hslot q p (by omega) hq2 hp2 (fun e => hpq (Or.inr ⟨e.2, e.1⟩))]
  · simp only [Bool.not_eq_true] at hadj
    rw [hadj, Bool.false_and, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
theorem DZ_congr {n d : ℕ} {a : Src} (ha : AOK n a) (hdn : d ≤ n) (x c c' : List Bool)
    (wb md i0 j0 : ℕ) (hdiag : ∀ p, p < n + d → adjX x n d p p = false) (hmd : md = 1 ∨ md = 2)
    (hj0 : j0 < gN2 n)
    (hsrc : ∀ t, t < gRC n → c.getD t false = c'.getD t false)
    (hw : ∀ f, f < gS n → f ≠ 0 → f ≠ i0 * gN2 n + j0 →
      bitsVal c (wb + f * gB n) (gB n) = bitsVal c' (wb + f * gB n) (gB n)) :
    DZ x c n (pA n d a wb) md i0 j0 = DZ x c' n (pA n d a wb) md i0 j0 := by
  unfold DZ
  rw [pA_with]
  have e : matOf (pM n d a wb md i0 j0).N (wZ x c n (gN2 n) (gs n) (pM n d a wb md i0 j0)) =
      matOf (pM n d a wb md i0 j0).N (wZ x c' n (gN2 n) (gs n) (pM n d a wb md i0 j0)) := by
    funext p q
    exact wZ_congr_entry ha hdn x c c' wb md i0 j0 hdiag hmd hj0 hsrc hw p q p.2 q.2
  have hN : (pA n d a wb).N = (pM n d a wb md i0 j0).N := rfl
  rw [hN, e]
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def SPC (x : List Bool) (w : ℕ) (M : Reg → Prop) (s s' : St NR) : Prop :=
  Kp M s s' ∧ s'.cat.length = s.cat.length ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s'
theorem SP.spc {M : Reg → Prop} {s s' : St NR} (h : SP x w M s s') : SPC x w M s s' :=
  ⟨h.1, by rw [h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
theorem SPC.trans {M : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : SPC x w M s₁ s₂) (h₂ : SPC x w M s₂ s₃) :
    SPC x w M s₁ s₃ :=
  ⟨Kp.trans h₁.1 h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2⟩
theorem SPC.mono {M M' : Reg → Prop} {s s' : St NR} (h : SPC x w M s s') (hM : ∀ q, M q → M' q) :
    SPC x w M' s s' := ⟨h.1.mono hM, h.2⟩
theorem SPC.reg {M : Reg → Prop} {s s' : St NR} (h : SPC x w M s s') {q : Reg} (hq : ¬ M q) :
    s'.reg q = s.reg q := h.1 q hq
theorem Ctx.spc {n d : ℕ} {a : Src} {wb tb : ℕ} {s s' : St NR} (h : Ctx x w n d a wb tb s)
    (h' : SPC x w (MP tb) s s') : Ctx x w n d a wb tb s' := by
  have e : ∀ q : Reg, q.val < 33 → s'.reg q = s.reg q := fun q hq => h'.1 q (nMP_low h.hT hq)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := h.hP
  refine ⟨h.hT, stdpre_of h.hS (fun q hq => e q (by omega)) h'.2.2.2.1 h'.2.2.2.2 h'.2.1, ?_,
    by rw [e RWb (by decide), h.hwb], h.ha, h.hdn, h.hr⟩
  exact ⟨(e Impl.RDim (by decide)).trans p1, (e Impl.RDd (by decide)).trans p2, (e RSb (by decide)).trans p3,
    (e RSt (by decide)).trans p4, (e RSw (by decide)).trans p5, (e RSp (by decide)).trans p6,
    (e RPe (by decide)).trans p7, (e RPy (by decide)).trans p8, (e RZf (by decide)).trans p9,
    (e RMf (by decide)).trans p10, (e RWst (by decide)).trans p11, (e RWw (by decide)).trans p12⟩
theorem Ctx.RLg {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR} (h : Ctx x w n d a wb tb s) :
    s.reg RLg = gLg n := h.hS.2.2.1.2.2.2.1
section
variable (L : LibOps) (R : RankOps) (ent2 : EntCode) (tb : ℕ)
def compP : Prog NR :=
  .seq (L.readBits (lc tb 22) RWb RB (tb + 64)) (.seq (L.mul (lc tb 21) (lc tb 6) RB (tb + 64))
    (.seq (.op (.add (lc tb 21) RWb)) (.seq (L.writeBits (lc tb 21) RB (lc tb 22) (tb + 64))
      (L.writeBits RWb RLg (lc tb 6) (tb + 64)))))
def decompP : Prog NR :=
  .seq (L.readBits (lc tb 6) RWb RLg (tb + 64))
  (.seq (L.divmod (lc tb 4) (lc tb 5) (lc tb 6) RN2 (tb + 64))
  (.seq (dvP L R ent2 1 (lc tb 4) (lc tb 5) (lc tb 7) (tb + 64))
  (.seq (dvP L R ent2 2 (lc tb 4) (lc tb 5) (lc tb 8) (tb + 64))
  (.seq (L.divmod (lc tb 15) (lc tb 13) (lc tb 7) Rs (tb + 64))
  (.seq (L.divmod (lc tb 16) (lc tb 13) (lc tb 8) Rs (tb + 64))
  (.seq (.op (.sub (lc tb 15) (lc tb 16)))
  (.seq (.op (.shr (lc tb 15)))
  (.seq (L.mul (lc tb 21) (lc tb 6) RB (tb + 64))
  (.seq (.op (.add (lc tb 21) RWb))
  (.seq (L.readBits (lc tb 22) (lc tb 21) RB (tb + 64))
  (.seq (L.writeBits RWb RB (lc tb 22) (tb + 64))
  (L.writeBits (lc tb 21) RB (lc tb 15) (tb + 64)))))))))))))
end
theorem Mr_MS {tb k : ℕ} (h : TB tb) (hk : 4 ≤ k) (hk' : k < 23) (q : Reg)
    (hq : q = lc tb k ∨ Scr (tb + 64) 8 q) : MS tb q :=
  hq.elim (fun e => e ▸ MS_lc h hk hk') (fun e => MB_MS q (MB_cb (by norm_num) q e))
theorem Mr2_MS {tb k k' : ℕ} (h : TB tb) (hk : 4 ≤ k) (hk' : k < 23) (hl : 4 ≤ k') (hl' : k' < 23)
    (q : Reg) (hq : q = lc tb k ∨ q = lc tb k' ∨ Scr (tb + 64) 8 q) : MS tb q := by
  rcases hq with e | e | e
  · exact e ▸ MS_lc h hk hk'
  · exact e ▸ MS_lc h hl hl'
  · exact MB_MS q (MB_cb (by norm_num) q e)
theorem dvMS {tb k : ℕ} (h : TB tb) (hk : 6 ≤ k) (hk' : k < 23) (q : Reg)
    (hq : q = RMd ∨ q = RMi ∨ q = RMj ∨ q = lc tb k ∨ Scr (tb + 64) 216 q) : MS tb q :=
  MB_MS q (dvMB h hk hk' q hq)
theorem MS_cb {tb : ℕ} (q : Reg) (hq : Scr (tb + 64) 8 q) : MS tb q := MB_MS q (MB_cb (by norm_num) q hq)
section
variable (L : LibOps) (hL : LibOK L) (R : RankOps) (ent2 : EntCode)
include hL
theorem compP_spec {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR} (hc : Ctx x w n d a wb tb s)
    (he1 : 1 ≤ s.reg (lc tb 6)) (heS : s.reg (lc tb 6) < gS n) :
    Terminates x w (compP L tb) s
      (fun s' => s'.cat = comp n s.cat wb (s.reg (lc tb 6)) ∧ SPC x w (MS tb) s s')
      (Bb x.length s.cat.length w n ^ 3) := by
  have hT := hc.hT
  have hT1 := hT.1
  have hT2 := hT.le
  have hz := hc.sz
  have hblk := hc.blk
  have hcat := hc.cat_ge
  have hT0 := Nat.zero_le (2 ^ gB n)
  have hbb := hz.hbb
  have hS2 := hz.hS
  have hBg := hz.Bb_ge
  have hB16 := hz.b16
  have hbl := hz.b_le_base
  have hcl := hz.le_base
  have hbw := hz.base_lt_w
  have hblw := hz.b_lt_w
  have hlb := hz.hlb
  set e := s.reg (lc tb 6) with he_def
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  have heb : e * gB n + gB n ≤ gBS n := by
    unfold gBS; have := Nat.mul_le_mul_right (gB n) (show e + 1 ≤ gS n by omega); nlinarith
  have hlt : e < 2 ^ gLg n := by
    have h1 : 4 * n * n + 4 * n + 4 < 2 ^ gLg n := by
      unfold gLg; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have : e < gS n := heS
    unfold gS gN2 at this
    nlinarith
  unfold compP
  refine Terminates.seq' (T_readBits L hL hT (M := fun q => q = lc tb 22 ∨ Scr (tb + 64) 8 q)
    (fun q hq => Or.inr hq) (lc tb 22) RWb RB (Or.inl rfl) (lc_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) (rg_nscr hT (by norm_num)) s hc.R hc.H
    (by rw [hc.RB]; exact hblw) (by rw [hc.RB, hc.hwb]; omega))
    (fun s1 hs1 => ?_) (B₂ := 20 * (w + 2) + 1 + 20 * (C + C + 2)) ?_
  rotate_left
  · rw [hc.RB, hc.hwb]
    have := hc.H.2
    have : 10 * (s.ch + wb + gB n + 2) + (20 * (w + 2) + 1 + 20 * (C + C + 2)) ≤ 256 * B := by omega
    have := pow_step hB16 1 (l := 2); have := pow_step hB16 2 (l := 3)
    generalize B ^ 3 = B3 at *; generalize B ^ 2 = B2 at *; simp only [pow_one] at *; omega
  obtain ⟨h1v, h1⟩ := hs1
  rw [hc.RB, hc.hwb] at h1v
  have h1' := h1.mono (Mr_MS hT (by norm_num) (by norm_num))
  have hc1 : Ctx x w n d a wb tb s1 := hc.sp (h1'.mono MS_MP)
  have h1e : s1.reg (lc tb 6) = e := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
  refine Terminates.seq' (T_mul L hL hT (M := fun q => q = lc tb 21 ∨ Scr (tb + 64) 8 q)
    (fun q hq => Or.inr hq) (lc tb 21) (lc tb 6) RB (Or.inl rfl) (lc_nscr hT (by norm_num))
    (lc_nscr hT (by norm_num)) (rg_nscr hT (by norm_num)) s1 hc1.R hc1.H
    (hz.mul_ok (by rw [h1e]; omega) (by rw [hc1.RB]; omega)))
    (fun s2 hs2 => ?_) (B₂ := 1 + 20 * (C + C + 2)) (by omega)
  obtain ⟨h2v, h2⟩ := hs2
  rw [h1e, hc1.RB] at h2v
  have h2' := h2.mono (Mr_MS hT (by norm_num) (by norm_num))
  have hc2 : Ctx x w n d a wb tb s2 := hc1.sp (h2'.mono MS_MP)
  refine (T_op_seq (B := 20 * (C + C + 2)) ?_).mono (fun _ h => h) (by omega)
  rw [sem_add s2 (lc tb 21) RWb (by rw [h2v, hc2.hwb]; omega)]
  set s3 := setReg s2 (lc tb 21) (s2.reg (lc tb 21) + s2.reg RWb) with hs3
  have h3v : s3.reg (lc tb 21) = e * gB n + wb := by simp [hs3, h2v, hc2.hwb]
  have h23 : SP x w (fun q => q = lc tb 21 ∨ Scr (tb + 64) 8 q) s2 s3 :=
    SP.set hc2.R hc2.H (Or.inl rfl) (by rw [h2v, hc2.hwb]; omega)
  have h23' := h23.mono (Mr_MS hT (by norm_num) (by norm_num))
  have hc3 : Ctx x w n d a wb tb s3 := hc2.sp (h23'.mono MS_MP)
  have h3c : s3.cat = s.cat := by rw [h23.2.1, h2.2.1, h1.2.1]
  have h322 : s3.reg (lc tb 22) = bitsVal s.cat wb (gB n) := by
    rw [h23.reg (q := lc tb 22) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h2.reg (q := lc tb 22) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h1v]
  have h36 : s3.reg (lc tb 6) = e := by rw [h23.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h2.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h1e]
  refine Terminates.seq' (T_writeBits L hL hT (M := fun q => Scr (tb + 64) 8 q) (fun q hq => hq)
    (lc tb 21) RB (lc tb 22) (lc_nscr hT (by norm_num)) (rg_nscr hT (by norm_num))
    (lc_nscr hT (by norm_num)) s3 hc3.R hc3.H (by rw [hc3.RB]; exact hblw)
    (by rw [h3v, hc3.RB, h3c]; omega))
    (fun s4 hs4 => ?_) (B₂ := 10 * (C + C + 2)) ?_
  rotate_left
  · rw [h3v, hc3.RB]; have := hc3.H.2; rw [h3c] at this; omega
  obtain ⟨h4c, h4k, h4o, h4R, h4H⟩ := hs4
  rw [h3v, hc3.RB, h322, h3c] at h4c
  have h34 : SPC x w (MS tb) s3 s4 :=
    ⟨h4k.mono (fun q hq => MS_cb q hq), by rw [h4c, bitsSet_length, h3c], h4o, h4R, h4H⟩
  have hc4 : Ctx x w n d a wb tb s4 := hc3.spc (h34.mono MS_MP)
  have h46 : s4.reg (lc tb 6) = e := by rw [h4k _ (lc_nscr hT (by norm_num)), h36]
  refine (T_writeBits L hL hT (M := fun q => Scr (tb + 64) 8 q) (fun q hq => hq)
    RWb RLg (lc tb 6) (rg_nscr hT (by norm_num)) (rg_nscr hT (by norm_num))
    (lc_nscr hT (by norm_num)) s4 hc4.R hc4.H (by rw [hc4.RLg]; omega)
    (by rw [hc4.hwb, hc4.RLg, h4c, bitsSet_length]; omega)).mono ?_ ?_
  · rintro s5 ⟨h5c, h5k, h5o, h5R, h5H⟩
    rw [hc4.hwb, hc4.RLg, h46, h4c] at h5c
    refine ⟨by rw [h5c]; unfold comp; rw [add_comm (e * gB n) wb], ?_⟩
    have h45 : SPC x w (MS tb) s4 s5 :=
      ⟨h5k.mono (fun q hq => MS_cb q hq), by rw [h5c, bitsSet_length, h4c], h5o, h5R, h5H⟩
    exact (((h1'.spc.trans h2'.spc).trans h23'.spc).trans h34).trans h45
  · rw [hc4.hwb, hc4.RLg]; have := hc4.H.2; rw [h4c, bitsSet_length] at this; omega
theorem decompP_spec (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR}
    (hc : Ctx x w n d a wb tb s) (i0 j0 W : ℕ) (hij : i0 < j0) (hj : j0 < n + d)
    (hhdr : bitsVal s.cat wb (gLg n) = i0 * gN2 n + j0) (hW : W < 2 ^ gB n)
    (hthr : DZ x s.cat n (pA n d a wb) 1 i0 j0 ≠ 0 ∧ DZ x s.cat n (pA n d a wb) 2 i0 j0 ≠ 0 ∧
      padicValInt 2 (DZ x s.cat n (pA n d a wb) 1 i0 j0) / gs n =
        padicValInt 2 (DZ x s.cat n (pA n d a wb) 2 i0 j0) / gs n + 2 * W) :
    Terminates x w (decompP L R ent2 tb) s
      (fun s' => s'.cat = decomp n s.cat wb (i0 * gN2 n + j0) W ∧ SPC x w (MS tb) s s')
      (3 * Bb x.length s.cat.length w n ^ 36) := by
  have hT := hc.hT
  have hT1 := hT.1
  have hT2 := hT.le
  have hz := hc.sz
  have hblk := hc.blk
  have hcat := hc.cat_ge
  have hT0 := Nat.zero_le (2 ^ gB n)
  have hbb := hz.hbb
  have hS2 := hz.hS
  have hBg := hz.Bb_ge
  have hB16 := hz.b16
  have hbl := hz.b_le_base
  have hcl := hz.le_base
  have hKl := hz.K_le_base
  have hbw := hz.base_lt_w
  have hblw := hz.b_lt_w
  have hlb := hz.hlb
  have hN2 := hc.N2
  set e := i0 * gN2 n + j0 with he_def
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  have hj2 : j0 < gN2 n := by omega
  have heS : e < gS n := by unfold gS; exact idx_lt' (by omega) hj2
  have heb : e * gB n + gB n ≤ gBS n := by
    unfold gBS; have := Nat.mul_le_mul_right (gB n) (show e + 1 ≤ gS n by omega); nlinarith
  have hσ : 0 < gs n := by unfold gs; omega
  have hn2 : 0 < gN2 n := by omega
  have hloc : ∀ m, m < 64 → 64 ≤ (lc tb m).val ∧ (lc tb m).val < tb + 64 := fun m hm =>
    ⟨lc_ge hT hm, lc_lt hT hm⟩
  set Rc := 2 * (20 * (gK n + 2)) + 2 + 20 * (w + 2) + 1 + 3 * (10 * (C + C + C + 2)) with hRdef
  have hR3 : 10 * (C + C + C + 2) + 20 * (gS n + 2) + Rc + 2 ≤ B ^ 36 := by
    have := pow_step hB16 1 (l := 2); have := pow_step hB16 2 (l := 3)
    have : B ^ 3 ≤ B ^ 36 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have : 10 * (C + C + C + 2) + 20 * (gS n + 2) + Rc + 2 ≤ 256 * B := by omega
    generalize B ^ 3 = B3 at *; generalize B ^ 2 = B2 at *; simp only [pow_one] at *; omega
  unfold decompP
  refine Terminates.seq' (T_readBits L hL hT (M := fun q => q = lc tb 6 ∨ Scr (tb + 64) 8 q)
    (fun q hq => Or.inr hq) (lc tb 6) RWb RLg (Or.inl rfl) (lc_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) (rg_nscr hT (by norm_num)) s hc.R hc.H
    (by rw [hc.RLg]; omega) (by rw [hc.RLg, hc.hwb]; omega))
    (fun s1 hs1 => ?_) (B₂ := 20 * (gS n + 2) + B ^ 36 + B ^ 36 + Rc) ?_
  rotate_left
  · rw [hc.RLg, hc.hwb]; have := hc.H.2; omega
  obtain ⟨h1v, h1⟩ := hs1
  rw [hc.RLg, hc.hwb, hhdr] at h1v
  have h1' := h1.mono (Mr_MS hT (by norm_num) (by norm_num))
  have hc1 : Ctx x w n d a wb tb s1 := hc.sp (h1'.mono MS_MP)
  refine Terminates.seq' (T_divmod L hL hT
    (M := fun q => q = lc tb 4 ∨ q = lc tb 5 ∨ Scr (tb + 64) 8 q) (fun q hq => Or.inr (Or.inr hq))
    (lc tb 4) (lc tb 5) (lc tb 6) RN2 (Or.inl rfl) (Or.inr (Or.inl rfl))
    (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) (lc_ne hT) s1 hc1.R hc1.H (by rw [hc1.RN2]; exact hn2))
    (fun s2 hs2 => ?_) (B₂ := B ^ 36 + B ^ 36 + Rc) ?_
  rotate_left
  · rw [h1v, hc1.RN2]; have : e / gN2 n ≤ gS n := le_trans (Nat.div_le_self _ _) heS.le; omega
  obtain ⟨h2i, h2j, h2⟩ := hs2
  rw [h1v, hc1.RN2] at h2i h2j
  have hidx := idx_inj (p := e / gN2 n) (q := e % gN2 n) (i := i0) (j := j0) (Nat.mod_lt _ hn2) hj2
    (by rw [Nat.div_add_mod' e (gN2 n)])
  rw [hidx.1] at h2i; rw [hidx.2] at h2j
  have h2' := h2.mono (Mr2_MS hT (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hc2 : Ctx x w n d a wb tb s2 := hc1.sp (h2'.mono MS_MP)
  have h2c : s2.cat = s.cat := h2.2.1.trans h1.2.1
  have h2e : s2.reg (lc tb 6) = e := by rw [h2.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h1v]
  refine Terminates.seq' (dvT L hL R ent2 E hE hR ent1 hO hc2 1 (by norm_num) (lc tb 4) (lc tb 5)
    (lc tb 7) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl | rfl) <;> exact hloc _ (by norm_num)))
    (fun s3 hs3 => ?_) (B₂ := B ^ 36 + Rc) (by rw [h2c, ← hB]; omega)
  obtain ⟨h3v, h3⟩ := hs3
  rw [h2i, h2j, h2c] at h3v
  have h3' := h3.mono (dvMS hT (by norm_num) (by norm_num))
  have hc3 : Ctx x w n d a wb tb s3 := hc2.sp (h3'.mono MS_MP)
  have h3c : s3.cat = s.cat := h3.2.1.trans h2c
  have h3i : s3.reg (lc tb 4) = i0 := by rw [h3.reg (q := lc tb 4) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h2i]
  have h3j : s3.reg (lc tb 5) = j0 := by rw [h3.reg (q := lc tb 5) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h2j]
  refine Terminates.seq' (dvT L hL R ent2 E hE hR ent1 hO hc3 2 (by norm_num) (lc tb 4) (lc tb 5)
    (lc tb 8) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl | rfl) <;> exact hloc _ (by norm_num)))
    (fun s4 hs4 => ?_) (B₂ := Rc) (by rw [h3c, ← hB])
  obtain ⟨h4v, h4⟩ := hs4
  rw [h3i, h3j, h3c] at h4v
  have h4' := h4.mono (dvMS hT (by norm_num) (by norm_num))
  have hc4 : Ctx x w n d a wb tb s4 := hc3.sp (h4'.mono MS_MP)
  have h4c : s4.cat = s.cat := h4.2.1.trans h3c
  have h47 : s4.reg (lc tb 7) = padicValInt 2 (DZ x s.cat n (pA n d a wb) 1 i0 j0) := by
    rw [h4.reg (q := lc tb 7) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h3v, detVal_ne hthr.1]
  have h48 : s4.reg (lc tb 8) = padicValInt 2 (DZ x s.cat n (pA n d a wb) 2 i0 j0) := by
    rw [h4v, detVal_ne hthr.2.1]
  have hD1 := DZ_lt (x := x) hc.ha hc.hdn s.cat wb 1 i0 j0
  have hD2 := DZ_lt (x := x) hc.ha hc.hdn s.cat wb 2 i0 j0
  have hv7 : s4.reg (lc tb 7) ≤ gK n := by rw [h47]; exact (padic_lt hthr.1 hD1).le
  have hv8 : s4.reg (lc tb 8) ≤ gK n := by rw [h48]; exact (padic_lt hthr.2.1 hD2).le
  have h4e : s4.reg (lc tb 6) = e := by rw [h4.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h3.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h2e]
  refine Terminates.seq' (T_divmod L hL hT
    (M := fun q => q = lc tb 15 ∨ q = lc tb 13 ∨ Scr (tb + 64) 8 q) (fun q hq => Or.inr (Or.inr hq))
    (lc tb 15) (lc tb 13) (lc tb 7) Rs (Or.inl rfl) (Or.inr (Or.inl rfl))
    (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) (lc_ne hT) s4 hc4.R hc4.H (by rw [hc4.Rs]; exact hσ))
    (fun s5 hs5 => ?_)
    (B₂ := 20 * (gK n + 2) + 2 + 20 * (w + 2) + 1 + 3 * (10 * (C + C + C + 2))) ?_
  rotate_left
  · rw [hc4.Rs]; have : s4.reg (lc tb 7) / gs n ≤ gK n := le_trans (Nat.div_le_self _ _) hv7; omega
  obtain ⟨h5q, -, h5⟩ := hs5
  rw [hc4.Rs] at h5q
  have h5' := h5.mono (Mr2_MS hT (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hc5 : Ctx x w n d a wb tb s5 := hc4.sp (h5'.mono MS_MP)
  have h58 : s5.reg (lc tb 8) = s4.reg (lc tb 8) := h5.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
  refine Terminates.seq' (T_divmod L hL hT
    (M := fun q => q = lc tb 16 ∨ q = lc tb 13 ∨ Scr (tb + 64) 8 q) (fun q hq => Or.inr (Or.inr hq))
    (lc tb 16) (lc tb 13) (lc tb 8) Rs (Or.inl rfl) (Or.inr (Or.inl rfl))
    (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) (lc_ne hT) s5 hc5.R hc5.H (by rw [hc5.Rs]; exact hσ))
    (fun s6 hs6 => ?_)
    (B₂ := 2 + 20 * (w + 2) + 1 + 3 * (10 * (C + C + C + 2))) ?_
  rotate_left
  · rw [hc5.Rs, h58]; have : s4.reg (lc tb 8) / gs n ≤ gK n := le_trans (Nat.div_le_self _ _) hv8
    omega
  obtain ⟨h6q, -, h6⟩ := hs6
  rw [hc5.Rs, h58] at h6q
  have h6' := h6.mono (Mr2_MS hT (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hc6 : Ctx x w n d a wb tb s6 := hc5.sp (h6'.mono MS_MP)
  have h615 : s6.reg (lc tb 15) = s4.reg (lc tb 7) / gs n := by rw [h6.reg (q := lc tb 15) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h5q]
  have hdiff : s6.reg (lc tb 15) - s6.reg (lc tb 16) = 2 * W := by
    rw [h615, h6q, h47, h48, hthr.2.2]; omega
  refine (T_op_seq (T_op_seq (B := 20 * (w + 2) + 1 + 3 * (10 * (C + C + C + 2))) ?_)).mono
    (fun _ h => h) (by omega)
  rw [sem_sub, sem_shr]
  set s8 := setReg (setReg s6 (lc tb 15) (s6.reg (lc tb 15) - s6.reg (lc tb 16))) (lc tb 15)
    ((setReg s6 (lc tb 15) (s6.reg (lc tb 15) - s6.reg (lc tb 16))).reg (lc tb 15) / 2) with hs8
  have h8W : s8.reg (lc tb 15) = W := by simp only [hs8, setReg_reg_self, hdiff]; omega
  have hWw : W < 2 ^ w := by omega
  have h68 : SP x w (fun q => q = lc tb 15 ∨ Scr (tb + 64) 8 q) s6 s8 :=
    (SP.set hc6.R hc6.H (Or.inl rfl) (by rw [hdiff]; exact hz.lt_w3 (by omega))).trans
      (SP.set (hc6.R.setReg (by rw [hdiff]; exact hz.lt_w3 (by omega))) hc6.H (Or.inl rfl)
        (by simp only [setReg_reg_self, hdiff]; omega))
  have h68' := h68.mono (Mr_MS hT (by norm_num) (by norm_num))
  have hc8 : Ctx x w n d a wb tb s8 := hc6.sp (h68'.mono MS_MP)
  have h8e : s8.reg (lc tb 6) = e := by
    rw [h68.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h6.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h5.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h4e]
  have h8c : s8.cat = s.cat := by rw [h68.2.1, h6.2.1, h5.2.1, h4c]
  refine Terminates.seq' (T_mul L hL hT (M := fun q => q = lc tb 21 ∨ Scr (tb + 64) 8 q)
    (fun q hq => Or.inr hq) (lc tb 21) (lc tb 6) RB (Or.inl rfl) (lc_nscr hT (by norm_num))
    (lc_nscr hT (by norm_num)) (rg_nscr hT (by norm_num)) s8 hc8.R hc8.H
    (hz.mul_ok (by rw [h8e]; omega) (by rw [hc8.RB]; omega)))
    (fun s9 hs9 => ?_) (B₂ := 1 + 3 * (10 * (C + C + C + 2))) (by omega)
  obtain ⟨h9v, h9⟩ := hs9
  rw [h8e, hc8.RB] at h9v
  have h9' := h9.mono (Mr_MS hT (by norm_num) (by norm_num))
  have hc9 : Ctx x w n d a wb tb s9 := hc8.sp (h9'.mono MS_MP)
  refine (T_op_seq (B := 3 * (10 * (C + C + C + 2))) ?_).mono (fun _ h => h) (by omega)
  rw [sem_add s9 (lc tb 21) RWb (by rw [h9v, hc9.hwb]; omega)]
  set s10 := setReg s9 (lc tb 21) (s9.reg (lc tb 21) + s9.reg RWb) with hs10
  have h10v : s10.reg (lc tb 21) = e * gB n + wb := by simp [hs10, h9v, hc9.hwb]
  have h910 : SP x w (fun q => q = lc tb 21 ∨ Scr (tb + 64) 8 q) s9 s10 :=
    SP.set hc9.R hc9.H (Or.inl rfl) (by rw [h9v, hc9.hwb]; omega)
  have h910' := h910.mono (Mr_MS hT (by norm_num) (by norm_num))
  have hc10 : Ctx x w n d a wb tb s10 := hc9.sp (h910'.mono MS_MP)
  have h10c : s10.cat = s.cat := by rw [h910.2.1, h9.2.1, h8c]
  have h10W : s10.reg (lc tb 15) = W := by rw [h910.reg (q := lc tb 15) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h9.reg (q := lc tb 15) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h8W]
  refine Terminates.seq' (T_readBits L hL hT (M := fun q => q = lc tb 22 ∨ Scr (tb + 64) 8 q)
    (fun q hq => Or.inr hq) (lc tb 22) (lc tb 21) RB (Or.inl rfl) (lc_nscr hT (by norm_num))
    (lc_nscr hT (by norm_num)) (rg_nscr hT (by norm_num)) s10 hc10.R hc10.H
    (by rw [hc10.RB]; exact hblw) (by rw [h10v, hc10.RB, h10c]; omega))
    (fun s11 hs11 => ?_) (B₂ := 2 * (10 * (C + C + C + 2))) ?_
  rotate_left
  · rw [h10v, hc10.RB]; have := hc10.H.2; rw [h10c] at this; omega
  obtain ⟨h11v, h11⟩ := hs11
  rw [h10v, hc10.RB, h10c] at h11v
  have h11' := h11.mono (Mr_MS hT (by norm_num) (by norm_num))
  have hc11 : Ctx x w n d a wb tb s11 := hc10.sp (h11'.mono MS_MP)
  have h11c : s11.cat = s.cat := by rw [h11.2.1, h10c]
  have h1121 : s11.reg (lc tb 21) = e * gB n + wb := by rw [h11.reg (q := lc tb 21) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h10v]
  have h1115 : s11.reg (lc tb 15) = W := by rw [h11.reg (q := lc tb 15) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h10W]
  refine Terminates.seq' (T_writeBits L hL hT (M := fun q => Scr (tb + 64) 8 q) (fun q hq => hq)
    RWb RB (lc tb 22) (rg_nscr hT (by norm_num)) (rg_nscr hT (by norm_num))
    (lc_nscr hT (by norm_num)) s11 hc11.R hc11.H (by rw [hc11.RB]; exact hblw)
    (by rw [hc11.hwb, hc11.RB, h11c]; omega))
    (fun s12 hs12 => ?_) (B₂ := 10 * (C + C + C + 2)) ?_
  rotate_left
  · rw [hc11.hwb, hc11.RB]; have := hc11.H.2; rw [h11c] at this; omega
  obtain ⟨h12c, h12k, h12o, h12R, h12H⟩ := hs12
  rw [hc11.hwb, hc11.RB, h11c, h11v] at h12c
  have h1112 : SPC x w (MS tb) s11 s12 :=
    ⟨h12k.mono (fun q hq => MS_cb q hq), by rw [h12c, bitsSet_length, h11c], h12o, h12R, h12H⟩
  have hc12 : Ctx x w n d a wb tb s12 := hc11.spc (h1112.mono MS_MP)
  have h1221 : s12.reg (lc tb 21) = e * gB n + wb := by
    rw [h12k _ (lc_nscr hT (by norm_num)), h1121]
  have h1215 : s12.reg (lc tb 15) = W := by rw [h12k _ (lc_nscr hT (by norm_num)), h1115]
  refine (T_writeBits L hL hT (M := fun q => Scr (tb + 64) 8 q) (fun q hq => hq)
    (lc tb 21) RB (lc tb 15) (lc_nscr hT (by norm_num)) (rg_nscr hT (by norm_num))
    (lc_nscr hT (by norm_num)) s12 hc12.R hc12.H (by rw [hc12.RB]; exact hblw)
    (by rw [h1221, hc12.RB, h12c, bitsSet_length]; omega)).mono ?_ ?_
  · rintro s13 ⟨h13c, h13k, h13o, h13R, h13H⟩
    rw [h1221, hc12.RB, h1215, h12c] at h13c
    refine ⟨by rw [h13c]; unfold decomp; rw [add_comm (e * gB n) wb], ?_⟩
    have h1213 : SPC x w (MS tb) s12 s13 :=
      ⟨h13k.mono (fun q hq => MS_cb q hq), by rw [h13c, bitsSet_length, h12c], h13o, h13R, h13H⟩
    exact ((((((((((h1'.spc.trans h2'.spc).trans h3'.spc).trans h4'.spc).trans h5'.spc).trans
      h6'.spc).trans h68'.spc).trans h9'.spc).trans h910'.spc).trans h11'.spc).trans h1112).trans
      h1213
  · rw [h1221, hc12.RB]; have := hc12.H.2; simp only [h12c, bitsSet_length, h11c] at this; omega
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem vp_length (n : ℕ) : (vertexPairs n).length = n * n := by
  simp [vertexPairs, List.length_flatMap]
theorem vp_take_succ (N k l : ℕ) (hk : k < N) (hl : l < N) :
    (vertexPairs N).take (k * N + l + 1) =
      (vertexPairs N).take (k * N + l) ++ [(⟨k, hk⟩, ⟨l, hl⟩)] := by
  rw [List.take_add_one, Orx.vertexPairs_getElem? N k l hk hl]
  rfl
theorem emitLoop {i j ni nj : Reg} {body : Prog NR} (Inv : St NR → Prop) (N B : ℕ)
    (f : ℕ → ℕ → Bool) (hN : N < 2 ^ w) (hij : i ≠ j) (hin : i ≠ ni) (hjn : j ≠ nj)
    (hinj : i ≠ nj) (hjni : j ≠ ni)
    (hIi : ∀ s v, v ≤ N → Inv s → Inv (setReg s i v))
    (hIj : ∀ s v, v ≤ N → Inv s → Inv (setReg s j v))
    (hbody : ∀ k l s, k < N → l < N → Inv s → s.reg i = k → s.reg j = l → s.reg ni = N →
      s.reg nj = N → Terminates x w body s (fun s' => Inv s' ∧ s'.out = s.out ++ [f k l] ∧
        s'.reg i = k ∧ s'.reg j = l ∧ s'.reg ni = N ∧ s'.reg nj = N) B)
    (s : St NR) (h0 : Inv s) (hni : s.reg ni = N) (hnj : s.reg nj = N) :
    Terminates x w (forC i ni (forC j nj body)) s
      (fun s' => Inv s' ∧ s'.out = s.out ++ (vertexPairs N).map (fun ij => f ij.1.val ij.2.val) ∧
        s'.reg ni = N ∧ s'.reg nj = N)
      ((N + 1) * ((N + 1) * (B + 2) + 3) + 1) := by
  refine (forC2_spec (i := i) (j := j) (ni := ni) (nj := nj) (body := body)
    (fun k l s' => Inv s' ∧ s'.out = s.out ++ ((vertexPairs N).take (k * N + l)).map
      (fun ij => f ij.1.val ij.2.val)) N N B hN hN hij hin hjn hinj hjni
    (fun k l s' v hv h => ⟨hIi s' v hv h.1, h.2⟩) (fun k l s' v hv h => ⟨hIj s' v hv h.1, h.2⟩)
    (fun k s' h => ⟨h.1, by rw [h.2]; congr 3; ring⟩) ?_ s ⟨h0, by simp⟩ hni hnj).mono ?_ le_rfl
  · intro k l s' hk hl hJ hi hj hni' hnj'
    refine (hbody k l s' hk hl hJ.1 hi hj hni' hnj').mono ?_ le_rfl
    rintro s'' ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨h1, ?_⟩, h3, h4, h5, h6⟩
    rw [h2, hJ.2, show k * N + (l + 1) = k * N + l + 1 by ring, vp_take_succ N k l hk hl]
    simp
  · rintro s' ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, ?_, h3, h4⟩
    rw [h2, add_zero, ← vp_length, List.take_length]
theorem p2Bits_eq (n d : ℕ) (S : Fin (n + d) → Fin (n + d) → Prop) (g : ℕ → ℕ → Bool)
    (hg : ∀ (i j : ℕ) (hi : i < n) (hj : j < n),
      (g i j = true ↔ (S ⟨i, by omega⟩ ⟨j, by omega⟩ ∨ S ⟨j, by omega⟩ ⟨i, by omega⟩))) :
    p2Bits n d S = (vertexPairs n).map (fun ij => g ij.1.val ij.2.val) := by
  classical
  unfold p2Bits
  apply List.map_congr_left
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ -
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_iff]
  exact (hg i j hi hj).symm
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def SPO (x : List Bool) (w : ℕ) (M : Reg → Prop) (s s' : St NR) : Prop :=
  Kp M s s' ∧ s'.cat = s.cat ∧ RegOK w s' ∧ HeadsOK x s'
theorem SP.spo {M : Reg → Prop} {s s' : St NR} (h : SP x w M s s') : SPO x w M s s' :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
theorem SPO.trans {M : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : SPO x w M s₁ s₂) (h₂ : SPO x w M s₂ s₃) :
    SPO x w M s₁ s₃ := ⟨Kp.trans h₁.1 h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1, h₂.2.2.2⟩
theorem SPO.mono {M M' : Reg → Prop} {s s' : St NR} (h : SPO x w M s s') (hM : ∀ q, M q → M' q) :
    SPO x w M' s s' := ⟨h.1.mono hM, h.2⟩
theorem SPO.reg {M : Reg → Prop} {s s' : St NR} (h : SPO x w M s s') {q : Reg} (hq : ¬ M q) :
    s'.reg q = s.reg q := h.1 q hq
theorem SPO.spc {M : Reg → Prop} {s s' : St NR} (h : SPO x w M s s') (ho : s'.out = s.out) :
    SPC x w M s s' := ⟨h.1, by rw [h.2.1], ho, h.2.2.1, h.2.2.2⟩
theorem Ctx.spo {n d : ℕ} {a : Src} {wb tb : ℕ} {s s' : St NR} (h : Ctx x w n d a wb tb s)
    (h' : SPO x w (MP tb) s s') : Ctx x w n d a wb tb s' := by
  have e : ∀ q : Reg, q.val < 33 → s'.reg q = s.reg q := fun q hq => h'.1 q (nMP_low h.hT hq)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := h.hP
  refine ⟨h.hT, stdpre_of h.hS (fun q hq => e q (by omega)) h'.2.2.1 h'.2.2.2 (by rw [h'.2.1]), ?_,
    by rw [e RWb (by decide), h.hwb], h.ha, h.hdn, h.hr⟩
  exact ⟨(e Impl.RDim (by decide)).trans p1, (e Impl.RDd (by decide)).trans p2, (e RSb (by decide)).trans p3,
    (e RSt (by decide)).trans p4, (e RSw (by decide)).trans p5, (e RSp (by decide)).trans p6,
    (e RPe (by decide)).trans p7, (e RPy (by decide)).trans p8, (e RZf (by decide)).trans p9,
    (e RMf (by decide)).trans p10, (e RWst (by decide)).trans p11, (e RWw (by decide)).trans p12⟩
theorem T_emit {s : St NR} (b : Bool) (hR : RegOK w s) (hH : HeadsOK x s) (M : Reg → Prop) :
    Terminates x w (.op (.emit b)) s (fun s' => SPO x w M s s' ∧ s'.out = s.out ++ [b]) 1 :=
  T_op ⟨⟨fun _ _ => rfl, rfl, hR, hH⟩, rfl⟩
section
variable (L : LibOps) (R : RankOps) (ent2 : EntCode) (tb : ℕ)
def obody2 : Prog NR :=
  .seq (adjP L (lc tb 17) (lc tb 18) (lc tb 11) (lc tb 12) (tb + 64))
    (.ite (.zero (lc tb 11)) (.op (.emit false))
      (.seq (dvP L R ent2 1 (lc tb 17) (lc tb 18) (lc tb 7) (tb + 64))
        (.seq (L.divmod (lc tb 15) (lc tb 13) (lc tb 7) Rs (tb + 64))
          (.ite (.lt (lc tb 7) RK)
            (.ite (.lt (lc tb 15) (lc tb 28)) (.op (.emit true))
              (.ite (.lt (lc tb 28) (lc tb 15)) (.op (.emit true)) (.op (.emit false))))
            (.op (.emit true))))))
def obody : Prog NR :=
  .seq (.ite (.lt (lc tb 4) (lc tb 5))
      (.seq (.op (.mov (lc tb 17) (lc tb 4))) (.op (.mov (lc tb 18) (lc tb 5))))
      (.seq (.op (.mov (lc tb 17) (lc tb 5))) (.op (.mov (lc tb 18) (lc tb 4)))))
    (.ite (.lt (lc tb 17) (lc tb 18)) (obody2 L R ent2 tb) (.op (.emit false)))
def outGood : Prog NR :=
  .seq (.op (.clr (lc tb 4))) (.seq (.op (.clr (lc tb 5)))
    (.seq (dvP L R ent2 0 (lc tb 4) (lc tb 5) (lc tb 9) (tb + 64))
      (.seq (L.divmod (lc tb 28) (lc tb 13) (lc tb 9) Rs (tb + 64))
        (forC (lc tb 4) RN (forC (lc tb 5) RN (obody L R ent2 tb))))))
end
def gBit (x cat : List Bool) (n d : ℕ) (a : Src) (wb p q : ℕ) : Prop :=
  adjX x n d p q = true ∧
    ¬ (DZ x cat n (pA n d a wb) 1 p q ≠ 0 ∧
      padicValInt 2 (DZ x cat n (pA n d a wb) 1 p q) / gs n =
        padicValInt 2 (DZ x cat n (pA n d a wb) 0 0 0) / gs n)
noncomputable instance gBit_dec (x cat : List Bool) (n d : ℕ) (a : Src) (wb p q : ℕ) :
    Decidable (gBit x cat n d a wb p q) := by unfold gBit; infer_instance
def MO (tb : ℕ) (q : Reg) : Prop := MS tb q ∨ q = lc tb 28
theorem MS_MO {tb : ℕ} (q : Reg) (h : MS tb q) : MO tb q := Or.inl h
theorem MB_MO {tb : ℕ} (q : Reg) (h : MB tb q) : MO tb q := Or.inl (MB_MS q h)
theorem MO_MP {tb : ℕ} (h : TB tb) (q : Reg) (hq : MO tb q) : MP tb q := by
  rcases hq with hq | rfl
  · exact MS_MP q hq
  · right; right; right; unfold Scr; rw [lc_val h (by norm_num)]; omega
theorem DZ_md0 (x cat : List Bool) (n : ℕ) (P : OPar) (i j : ℕ) :
    DZ x cat n P 0 i j = DZ x cat n P 0 0 0 := by
  unfold DZ wZ
  simp
  rfl
section
variable (L : LibOps) (hL : LibOK L) (R : RankOps) (ent2 : EntCode)
include hL
theorem obody2_spec (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR}
    (hc : Ctx x w n d a wb tb s) (hp : s.reg (lc tb 17) < n + d) (hq : s.reg (lc tb 18) < n + d)
    (hD0 : DZ x s.cat n (pA n d a wb) 0 0 0 ≠ 0)
    (hqF : s.reg (lc tb 28) = padicValInt 2 (DZ x s.cat n (pA n d a wb) 0 0 0) / gs n) :
    Terminates x w (obody2 L R ent2 tb) s
      (fun s' => SPO x w (MB tb) s s' ∧ s'.out = s.out ++
        [decide (gBit x s.cat n d a wb (s.reg (lc tb 17)) (s.reg (lc tb 18)))])
      (3 * Bb x.length s.cat.length w n ^ 36) := by
  classical
  have hT := hc.hT
  have hT1 := hT.1
  have hT2 := hT.le
  have hz := hc.sz
  have hB16 := hz.b16
  set p := s.reg (lc tb 17)
  set q := s.reg (lc tb 18)
  set B := Bb x.length s.cat.length w n with hB
  have hσ : 0 < gs n := by unfold gs; omega
  have hB3 : B ^ 3 + 30 * B + 10 ≤ B ^ 36 := by
    have := pow_step hB16 1 (l := 2); have := pow_step hB16 2 (l := 3); have := pow_step hB16 3 (l := 4)
    have : B ^ 4 ≤ B ^ 36 := Nat.pow_le_pow_right (by omega) (by norm_num)
    simp only [pow_one] at *; omega
  have hloc : ∀ m, m < 64 → 64 ≤ (lc tb m).val ∧ (lc tb m).val < tb + 64 := fun m hm =>
    ⟨lc_ge hT hm, lc_lt hT hm⟩
  unfold obody2
  refine Terminates.seq' (adjT L hL hc (lc tb 17) (lc tb 18) (lc tb 11) (lc tb 12)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl) <;> exact hloc _ (by norm_num))
    (lc_ne hT) (lc_ne hT) (lc_ne hT) (lc_ne hT) (lc_ne hT)) (fun s1 hs1 => ?_)
    (B₂ := B ^ 36 + 30 * B + 10) (by rw [← hB]; omega)
  obtain ⟨h1v, h1⟩ := hs1
  have h1' := h1.mono (Mr2_MB hT (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hc1 : Ctx x w n d a wb tb s1 := hc.sp (h1'.mono MB_MP)
  have h1p : s1.reg (lc tb 17) = p := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
  have h1q : s1.reg (lc tb 18) = q := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
  have h128 : s1.reg (lc tb 28) = s.reg (lc tb 28) := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
  have h1c : s1.cat = s.cat := h1.2.1
  refine Terminates.ite' (B := B ^ 36 + 30 * B + 9) (fun hc2 => ?_) (fun hc2 => ?_) le_rfl
  · simp only [eval_zero, h1v, beq_iff_eq] at hc2
    have hadj : adjX x n d p q = false := by
      by_contra hne; simp only [Bool.not_eq_false] at hne; rw [if_pos hne] at hc2
      exact absurd hc2 (by norm_num)
    refine (T_emit false hc1.R hc1.H (MB tb)).mono ?_ (by omega)
    rintro s2 ⟨h2, h2o⟩
    have hbv : decide (gBit x s.cat n d a wb p q) = false := by simp [gBit, hadj]
    exact ⟨h1'.spo.trans h2, by rw [h2o, h1.2.2.1, hbv]⟩
  · simp only [eval_zero, h1v, beq_eq_false_iff_ne, ne_eq] at hc2
    have hadj : adjX x n d p q = true := by
      by_contra hne; simp only [Bool.not_eq_true] at hne; rw [hne] at hc2; exact hc2 (by simp)
    refine Terminates.seq' (dvT L hL R ent2 E hE hR ent1 hO hc1 1 (by norm_num) (lc tb 17) (lc tb 18)
      (lc tb 7) (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                    rintro r (rfl | rfl | rfl) <;> exact hloc _ (by norm_num)))
      (fun s2 hs2 => ?_) (B₂ := 30 * B + 9) (by rw [h1c, ← hB]; try omega)
    obtain ⟨h2v, h2⟩ := hs2
    rw [h1p, h1q, h1c] at h2v
    have h2' := h2.mono (dvMB hT (by norm_num) (by norm_num))
    have hc2' : Ctx x w n d a wb tb s2 := hc1.sp (h2'.mono MB_MP)
    have h228 : s2.reg (lc tb 28) = s.reg (lc tb 28) := by rw [h2.reg (q := lc tb 28) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h128]
    have hD1 := DZ_lt (x := x) hc.ha hc.hdn s.cat wb 1 p q
    have hv7 : s2.reg (lc tb 7) ≤ gK n := by rw [h2v]; exact detVal_le hD1
    refine Terminates.seq' (T_divmod L hL hT
      (M := fun r => r = lc tb 15 ∨ r = lc tb 13 ∨ Scr (tb + 64) 8 r) (fun r hr => Or.inr (Or.inr hr))
      (lc tb 15) (lc tb 13) (lc tb 7) Rs (Or.inl rfl) (Or.inr (Or.inl rfl))
      (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
      (rg_nscr hT (by norm_num)) (lc_ne hT) s2 hc2'.R hc2'.H (by rw [hc2'.Rs]; exact hσ))
      (fun s3 hs3 => ?_) (B₂ := 4) ?_
    rotate_left
    · rw [hc2'.Rs]
      have : s2.reg (lc tb 7) / gs n ≤ gK n := le_trans (Nat.div_le_self _ _) hv7
      have := hz.Bb_ge; have := hz.K_le_base
      omega
    obtain ⟨h3q, -, h3⟩ := hs3
    rw [hc2'.Rs] at h3q
    have h3' := h3.mono (Mr2_MB hT (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have hc3 : Ctx x w n d a wb tb s3 := hc2'.sp (h3'.mono MB_MP)
    have h37 : s3.reg (lc tb 7) = s2.reg (lc tb 7) := h3.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
    have h328 : s3.reg (lc tb 28) = s.reg (lc tb 28) := by rw [h3.reg (q := lc tb 28) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h228]
    have h0123 : SPO x w (MB tb) s s3 := ((h1'.trans h2').trans h3').spo
    have ho3 : s3.out = s.out := by rw [h3.2.2.1, h2.2.2.1, h1.2.2.1]
    have hc3' : s3.cat = s.cat := by rw [h3.2.1, h2.2.1, h1c]
    refine Terminates.ite' (B := 3) (fun hc4 => ?_) (fun hc4 => ?_) le_rfl
    · simp only [eval_lt, decide_eq_true_eq, hc3.RK, h37, h2v] at hc4
      have hD1ne : DZ x s.cat n (pA n d a wb) 1 p q ≠ 0 := fun e => by
        rw [(detVal_eq_K hD1).2 e] at hc4; omega
      have e7 : s2.reg (lc tb 7) = padicValInt 2 (DZ x s.cat n (pA n d a wb) 1 p q) := by
        rw [h2v, detVal_ne hD1ne]
      have hbit : gBit x s.cat n d a wb p q ↔ s3.reg (lc tb 15) ≠ s3.reg (lc tb 28) := by
        rw [h3q, h328, hqF, e7]; unfold gBit; simp [hadj, hD1ne]
      refine Terminates.ite' (B := 2) (fun hc5 => ?_) (fun hc5 => ?_) le_rfl
      · simp only [eval_lt, decide_eq_true_eq] at hc5
        refine (T_emit true hc3.R hc3.H (MB tb)).mono ?_ (by omega)
        rintro s4 ⟨h4, h4o⟩
        have hbv : decide (gBit x s.cat n d a wb p q) = true := decide_eq_true (hbit.2 (by omega))
        exact ⟨h0123.trans h4, by rw [h4o, ho3, hbv]⟩
      · simp only [eval_lt, decide_eq_false_iff_not, not_lt] at hc5
        refine Terminates.ite' (B := 1) (fun hc6 => ?_) (fun hc6 => ?_) le_rfl
        · simp only [eval_lt, decide_eq_true_eq] at hc6
          refine (T_emit true hc3.R hc3.H (MB tb)).mono ?_ le_rfl
          rintro s4 ⟨h4, h4o⟩
          have hbv : decide (gBit x s.cat n d a wb p q) = true := decide_eq_true (hbit.2 (by omega))
          exact ⟨h0123.trans h4, by rw [h4o, ho3, hbv]⟩
        · simp only [eval_lt, decide_eq_false_iff_not, not_lt] at hc6
          refine (T_emit false hc3.R hc3.H (MB tb)).mono ?_ le_rfl
          rintro s4 ⟨h4, h4o⟩
          have hbv : decide (gBit x s.cat n d a wb p q) = false :=
            decide_eq_false (fun hg => absurd (hbit.1 hg) (by omega))
          exact ⟨h0123.trans h4, by rw [h4o, ho3, hbv]⟩
    · simp only [eval_lt, decide_eq_false_iff_not, not_lt, hc3.RK, h37, h2v] at hc4
      have hD1z : DZ x s.cat n (pA n d a wb) 1 p q = 0 :=
        (detVal_eq_K hD1).1 (le_antisymm (detVal_le hD1) hc4)
      refine (T_emit true hc3.R hc3.H (MB tb)).mono ?_ (by omega)
      rintro s4 ⟨h4, h4o⟩
      have hbv : decide (gBit x s.cat n d a wb p q) = true := by simp [gBit, hadj, hD1z]
      exact ⟨h0123.trans h4, by rw [h4o, ho3, hbv]⟩
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem T_mov2 {tb : ℕ} (hT : TB tb) {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) (a b : Reg)
    (hb : b ≠ lc tb 17) :
    Terminates x w (.seq (.op (.mov (lc tb 17) a)) (.op (.mov (lc tb 18) b))) s
      (fun s' => SP x w (MB tb) s s' ∧ s'.reg (lc tb 17) = s.reg a ∧ s'.reg (lc tb 18) = s.reg b) 2 := by
  refine T_op_seq (T_op ?_)
  rw [sem_mov, sem_mov]
  have hb' : (setReg s (lc tb 17) (s.reg a)).reg b = s.reg b := setReg_reg_ne _ _ hb
  refine ⟨(SP.set hR hH (MB_lc hT (by norm_num) (by norm_num)) (hR a)).trans
    (SP.set (hR.setReg (hR a)) hH (MB_lc hT (by norm_num) (by norm_num)) (by rw [hb']; exact hR b)),
    ?_, ?_⟩
  · rw [setReg_reg_ne _ _ (lc_ne hT), setReg_reg_self]
  · rw [setReg_reg_self, hb']
noncomputable def oBit (x cat : List Bool) (n d : ℕ) (a : Src) (wb k l : ℕ) : Bool :=
  decide (min k l < max k l ∧ gBit x cat n d a wb (min k l) (max k l))
section
variable (L : LibOps) (hL : LibOK L) (R : RankOps) (ent2 : EntCode)
include hL
theorem obody_spec (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR}
    (hc : Ctx x w n d a wb tb s) (hk : s.reg (lc tb 4) < n + d) (hl : s.reg (lc tb 5) < n + d)
    (hD0 : DZ x s.cat n (pA n d a wb) 0 0 0 ≠ 0)
    (hqF : s.reg (lc tb 28) = padicValInt 2 (DZ x s.cat n (pA n d a wb) 0 0 0) / gs n) :
    Terminates x w (obody L R ent2 tb) s
      (fun s' => SPO x w (MB tb) s s' ∧
        s'.out = s.out ++ [oBit x s.cat n d a wb (s.reg (lc tb 4)) (s.reg (lc tb 5))])
      (4 * Bb x.length s.cat.length w n ^ 36) := by
  have hT := hc.hT
  have hz := hc.sz
  have hB16 := hz.b16
  have h1B : 16 ≤ Bb x.length s.cat.length w n ^ 36 :=
    le_trans hB16 (Nat.le_self_pow (by norm_num) _)
  unfold obody
  refine Terminates.seq' (M := fun s1 => SP x w (MB tb) s s1 ∧
      s1.reg (lc tb 17) = min (s.reg (lc tb 4)) (s.reg (lc tb 5)) ∧
      s1.reg (lc tb 18) = max (s.reg (lc tb 4)) (s.reg (lc tb 5)))
    (B₁ := 3) (B₂ := 3 * Bb x.length s.cat.length w n ^ 36 + 1)
    (Terminates.ite' (B := 2) (fun hc1 => ?_) (fun hc1 => ?_) le_rfl) (fun s1 hs1 => ?_) (by omega)
  · simp only [eval_lt, decide_eq_true_eq] at hc1
    refine (T_mov2 hT hc.R hc.H (lc tb 4) (lc tb 5) (lc_ne hT)).mono ?_ le_rfl
    rintro s1 ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2, min_eq_left hc1.le], by rw [h3, max_eq_right hc1.le]⟩
  · simp only [eval_lt, decide_eq_false_iff_not, not_lt] at hc1
    refine (T_mov2 hT hc.R hc.H (lc tb 5) (lc tb 4) (lc_ne hT)).mono ?_ le_rfl
    rintro s1 ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2, min_eq_right hc1], by rw [h3, max_eq_left hc1]⟩
  obtain ⟨h1, h1p, h1q⟩ := hs1
  have hc1 : Ctx x w n d a wb tb s1 := hc.sp (h1.mono MB_MP)
  have h1c : s1.cat = s.cat := h1.2.1
  have h1o : s1.out = s.out := h1.2.2.1
  have h128 : s1.reg (lc tb 28) = s.reg (lc tb 28) := h1.reg (nMB_lc hT (Or.inr ⟨by norm_num, by norm_num⟩))
  refine Terminates.ite' (B := 3 * Bb x.length s.cat.length w n ^ 36) (fun hc2 => ?_) (fun hc2 => ?_) le_rfl
  · simp only [eval_lt, decide_eq_true_eq] at hc2
    refine (obody2_spec L hL R ent2 E hE hR ent1 hO hc1
      (by rw [h1p]; exact lt_of_le_of_lt (min_le_left _ _) hk)
      (by rw [h1q]; exact max_lt hk hl) (by rw [h1c]; exact hD0)
      (by rw [h128, h1c]; exact hqF)).mono ?_ (by rw [h1c])
    rintro s2 ⟨h2, h2o⟩
    refine ⟨h1.spo.trans h2, ?_⟩
    rw [h2o, h1o, h1p, h1q, h1c]
    unfold oBit
    rw [h1p, h1q] at hc2
    congr 2
    simp only [hc2, true_and]
  · simp only [eval_lt, decide_eq_false_iff_not, not_lt] at hc2
    refine (T_emit false hc1.R hc1.H (MB tb)).mono ?_ (by omega)
    rintro s2 ⟨h2, h2o⟩
    refine ⟨h1.spo.trans h2, ?_⟩
    rw [h2o, h1o]
    unfold oBit
    rw [h1p, h1q] at hc2
    have : ¬ (min (s.reg (lc tb 4)) (s.reg (lc tb 5)) < max (s.reg (lc tb 4)) (s.reg (lc tb 5))) := by
      omega
    simp [this]
theorem outGood_spec (E : EngOps) (hE : EngOK E) (hR : RankOK E R) (ent1 : EntCode)
    (hO : OracleOK ent1 ent2) {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR}
    (hc : Ctx x w n d a wb tb s) (hD0 : DZ x s.cat n (pA n d a wb) 0 0 0 ≠ 0) :
    Terminates x w (outGood L R ent2 tb) s
      (fun s' => SPO x w (MO tb) s s' ∧
        s'.out = s.out ++ (vertexPairs n).map (fun ij => oBit x s.cat n d a wb ij.1.val ij.2.val))
      (Bb x.length s.cat.length w n ^ 41) := by
  have hT := hc.hT
  have hT1 := hT.1
  have hT2 := hT.le
  have hz := hc.sz
  have hB16 := hz.b16
  have hσ : 0 < gs n := by unfold gs; omega
  set B := Bb x.length s.cat.length w n with hB
  have hloc : ∀ m, m < 64 → 64 ≤ (lc tb m).val ∧ (lc tb m).val < tb + 64 := fun m hm =>
    ⟨lc_ge hT hm, lc_lt hT hm⟩
  have hNB : n + 1 ≤ B := by
    have := hz.Bb_ge; have := hz.hN2; have := hz.b_le_base; unfold gN2 at *; omega
  have hNw : n < 2 ^ w := by
    have := hz.base_lt_w; have := hz.hN2; have := hz.b_le_base; unfold gN2 at *; omega
  have hB36 : B ^ 36 ≤ B ^ 40 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hB40 : 16 * B ^ 40 ≤ B ^ 41 := pow_step hB16 40 (l := 41)
  have hB37 : 16 * B ^ 36 ≤ B ^ 37 := pow_step hB16 36 (l := 37)
  have hB37' : B ^ 37 ≤ B ^ 40 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hBB : B ≤ B ^ 36 := Nat.le_self_pow (by norm_num) _
  unfold outGood
  refine T_op_seq (T_op_seq (B := B ^ 36 + 40 * B + B ^ 40) ?_) |>.mono (fun _ h => h) (by omega)
  rw [sem_clr, sem_clr]
  set s2 := setReg (setReg s (lc tb 4) 0) (lc tb 5) 0 with hs2
  have h02 : SP x w (MO tb) s s2 :=
    (SP.set hc.R hc.H (MS_MO _ (MS_lc hT (by norm_num) (by norm_num))) (Nat.two_pow_pos w)).trans
      (SP.set (hc.R.setReg (Nat.two_pow_pos w)) hc.H (MS_MO _ (MS_lc hT (by norm_num) (by norm_num)))
        (Nat.two_pow_pos w))
  have hc2 : Ctx x w n d a wb tb s2 := hc.sp (h02.mono (MO_MP hT))
  have h24 : s2.reg (lc tb 4) = 0 := by rw [hs2, setReg_reg_ne _ _ (lc_ne hT), setReg_reg_self]
  have h25 : s2.reg (lc tb 5) = 0 := by rw [hs2, setReg_reg_self]
  have h2c : s2.cat = s.cat := h02.2.1
  refine Terminates.seq' (dvT L hL R ent2 E hE hR ent1 hO hc2 0 (by norm_num) (lc tb 4) (lc tb 5)
    (lc tb 9) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro q (rfl | rfl | rfl) <;> exact hloc _ (by norm_num)))
    (fun s3 hs3 => ?_) (B₂ := 40 * B + B ^ 40) (by rw [h2c, ← hB]; try omega)
  obtain ⟨h3v, h3⟩ := hs3
  rw [h24, h25, h2c] at h3v
  have h3' := h3.mono (dvMB hT (by norm_num) (by norm_num))
  have hc3 : Ctx x w n d a wb tb s3 := hc2.sp (h3'.mono MB_MP)
  have h3c : s3.cat = s.cat := h3.2.1.trans h2c
  have hD := DZ_lt (x := x) hc.ha hc.hdn s.cat wb 0 0 0
  have hv9 : s3.reg (lc tb 9) ≤ gK n := by rw [h3v]; exact detVal_le hD
  refine Terminates.seq' (T_divmod L hL hT
    (M := fun r => r = lc tb 28 ∨ r = lc tb 13 ∨ Scr (tb + 64) 8 r) (fun r hr => Or.inr (Or.inr hr))
    (lc tb 28) (lc tb 13) (lc tb 9) Rs (Or.inl rfl) (Or.inr (Or.inl rfl))
    (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) (lc_ne hT) s3 hc3.R hc3.H (by rw [hc3.Rs]; exact hσ))
    (fun s4 hs4 => ?_) (B₂ := B ^ 40) ?_
  rotate_left
  · rw [hc3.Rs]
    have : s3.reg (lc tb 9) / gs n ≤ gK n := le_trans (Nat.div_le_self _ _) hv9
    have := hz.Bb_ge; have := hz.K_le_base
    omega
  obtain ⟨h4q, -, h4⟩ := hs4
  rw [hc3.Rs, h3v, detVal_ne hD0] at h4q
  have h4M : SP x w (MO tb) s3 s4 := h4.mono (fun q hq => by
    rcases hq with rfl | rfl | hq
    · exact Or.inr rfl
    · exact MB_MO _ (MB_lc hT (by norm_num) (by norm_num))
    · exact MB_MO _ (MB_cb (by norm_num) q hq))
  have hc4 : Ctx x w n d a wb tb s4 := hc3.sp (h4M.mono (MO_MP hT))
  have h04 : SP x w (MO tb) s s4 := (h02.trans (h3'.mono MB_MO)).trans h4M
  have h4c : s4.cat = s.cat := h04.2.1
  have h4o : s4.out = s.out := h04.2.2.1
  let Inv : St NR → Prop := fun s' => SPO x w (MO tb) s s' ∧ Ctx x w n d a wb tb s' ∧
    s'.reg (lc tb 28) = padicValInt 2 (DZ x s.cat n (pA n d a wb) 0 0 0) / gs n
  have hIset : ∀ (s' : St NR) (m v : ℕ), 4 ≤ m → m < 6 → v ≤ n → Inv s' → Inv (setReg s' (lc tb m) v) := by
    rintro s' m v hm hm' hv ⟨j1, j2, j3⟩
    have hset : SPO x w (MO tb) s' (setReg s' (lc tb m) v) :=
      (SP.set j1.2.2.1 j1.2.2.2 (MS_MO _ (MS_lc hT hm (by omega))) (by omega)).spo
    refine ⟨j1.trans hset, j2.spo (hset.mono (MO_MP hT)), ?_⟩
    rw [setReg_reg_ne _ _ (lc_ne (k := 28) (k' := m) hT (by norm_num) (by omega) (by omega))]
    exact j3
  refine (emitLoop (i := lc tb 4) (j := lc tb 5) (ni := RN) (nj := RN) (body := obody L R ent2 tb)
    Inv n (4 * B ^ 36) (fun k l => oBit x s.cat n d a wb k l) hNw (lc_ne hT)
    (lc_ne_rg hT (by norm_num) (by norm_num)) (lc_ne_rg hT (by norm_num) (by norm_num))
    (lc_ne_rg hT (by norm_num) (by norm_num)) (lc_ne_rg hT (by norm_num) (by norm_num))
    (fun s' v hv hJ => hIset s' 4 v (by norm_num) (by norm_num) hv hJ)
    (fun s' v hv hJ => hIset s' 5 v (by norm_num) (by norm_num) hv hJ) ?_ s4
    ⟨h04.spo, hc4, h4q⟩ hc4.RN hc4.RN).mono ?_ ?_
  · intro k l s' hk hl hJ hi hj _ _
    obtain ⟨j1, j2, j3⟩ := hJ
    have hcat : s'.cat = s.cat := j1.2.1
    refine (obody_spec L hL R ent2 E hE hR ent1 hO j2 (by rw [hi]; omega) (by rw [hj]; omega)
      (by rw [hcat]; exact hD0) (by rw [j3, hcat])).mono ?_ (by rw [hcat])
    rintro s'' ⟨h1, h2⟩
    have hc'' := j2.spo (h1.mono MB_MP)
    refine ⟨⟨j1.trans (h1.mono MB_MO), hc'', ?_⟩, by rw [h2, hi, hj, hcat], ?_, ?_, hc''.RN, hc''.RN⟩
    · rw [h1.reg (nMB_lc hT (Or.inr ⟨by norm_num, by norm_num⟩)), j3]
    · rw [h1.reg (nMB_lc hT (Or.inl (by norm_num))), hi]
    · rw [h1.reg (nMB_lc hT (Or.inl (by norm_num))), hj]
  · rintro s' ⟨⟨j1, -, -⟩, j2, -, -⟩
    exact ⟨j1, by rw [j2, h4o]⟩
  · have := loop2_cost hB16 hNB (le_refl (4 * B ^ 36))
    omega
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
theorem kG_ext {n d : ℕ} (G : SimpleGraph (Fin n)) (k k' : ℕ → ℕ → Bool)
    (h : ∀ a b, a < b → b < n + d → k a b = k' a b) : kG G d k = kG G d k' := by
  ext u v
  show (dummyAdj G d u v ∧ k (min u.val v.val) (max u.val v.val) = true) ↔
    (dummyAdj G d u v ∧ k' (min u.val v.val) (max u.val v.val) = true)
  constructor
  · rintro ⟨h1, h2⟩
    have hne : u.val ≠ v.val := fun e => dummyAdj_irrefl G d u (Fin.ext e ▸ h1)
    exact ⟨h1, by rw [← h _ _ (min_lt_max.2 hne) (max_lt u.2 v.2)]; exact h2⟩
  · rintro ⟨h1, h2⟩
    have hne : u.val ≠ v.val := fun e => dummyAdj_irrefl G d u (Fin.ext e ▸ h1)
    exact ⟨h1, by rw [h _ _ (min_lt_max.2 hne) (max_lt u.2 v.2)]; exact h2⟩
theorem del_nonadj {m : ℕ} (H : SimpleGraph (Fin m)) (p q : Fin m) (h : ¬ H.Adj p q) :
    H.deleteEdges {s(p, q)} = H := by
  ext u v
  rw [SimpleGraph.deleteEdges_adj]
  constructor
  · exact fun h' => h'.1
  · intro h'
    refine ⟨h', fun hm => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h h'
    · exact h h'.symm
theorem kG_del {n d : ℕ} (G : SimpleGraph (Fin n)) (k k' : ℕ → ℕ → Bool) (p q : ℕ) (hpq : p < q)
    (hq : q < n + d)
    (h : ∀ a b, a < b → b < n + d → k' a b = (k a b && !(decide (a = p ∧ b = q)))) :
    kG G d k' = (kG G d k).deleteEdges {s(⟨p, by omega⟩, ⟨q, hq⟩)} := by
  ext u v
  rw [SimpleGraph.deleteEdges_adj]
  show (dummyAdj G d u v ∧ k' (min u.val v.val) (max u.val v.val) = true) ↔
    (dummyAdj G d u v ∧ k (min u.val v.val) (max u.val v.val) = true) ∧ _
  rw [Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hne : u.val ≠ v.val := fun e => dummyAdj_irrefl G d u (Fin.ext e ▸ h1)
    rw [h _ _ (min_lt_max.2 hne) (max_lt u.2 v.2)] at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    refine ⟨⟨h1, h2.1⟩, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h2.2 ⟨min_eq_left hpq.le, max_eq_right hpq.le⟩
    · exact h2.2 ⟨min_eq_right hpq.le, max_eq_left hpq.le⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hne : u.val ≠ v.val := fun e => dummyAdj_irrefl G d u (Fin.ext e ▸ h1)
    refine ⟨h1, ?_⟩
    rw [h _ _ (min_lt_max.2 hne) (max_lt u.2 v.2)]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨h2, fun ⟨e1, e2⟩ => h3 ?_⟩
    rcases le_total u.val v.val with hl | hl
    · rw [min_eq_left hl] at e1; rw [max_eq_right hl] at e2
      exact Or.inl ⟨Fin.ext e1, Fin.ext e2⟩
    · rw [min_eq_right hl] at e1; rw [max_eq_left hl] at e2
      exact Or.inr ⟨Fin.ext e2, Fin.ext e1⟩
theorem srStep_ge {m : ℕ} (H : SimpleGraph (Fin m)) (p q : Fin m) (h : ¬ p < q) :
    srStep H (p, q) = H := by
  unfold srStep
  rw [if_neg (fun h' => h h'.1)]
theorem srStep_del {m : ℕ} (H : SimpleGraph (Fin m)) (p q : Fin m) (hpq : p < q)
    (hpm : ∃ S, IsPMPairs (H.deleteEdges {s(p, q)}) S) :
    srStep H (p, q) = H.deleteEdges {s(p, q)} := by
  unfold srStep
  by_cases hA : H.Adj p q
  · rw [if_pos ⟨hpq, hA, hpm⟩]
  · rw [if_neg (fun h' => hA h'.2.1), del_nonadj H p q hA]
theorem srStep_keep {m : ℕ} (H : SimpleGraph (Fin m)) (p q : Fin m)
    (hpm : ¬ ∃ S, IsPMPairs (H.deleteEdges {s(p, q)}) S) : srStep H (p, q) = H := by
  unfold srStep
  rw [if_neg (fun h' => hpm h'.2.2)]
theorem kG_all {n d : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ → ℕ → Bool)
    (h : ∀ a b, a < b → b < n + d → k a b = true) : kG G d k = dummyG G d := by
  rw [kG_ext G k (fun _ _ => true) h]
  ext u v
  show (dummyAdj G d u v ∧ true = true) ↔ dummyAdj G d u v
  simp
open Classical in
theorem kG_adj_lt {n d : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ → ℕ → Bool) (i j : ℕ) (hij : i < j)
    (hj : j < n + d) :
    (kG G d k).Adj ⟨i, by omega⟩ ⟨j, hj⟩ ↔
      (adjX (graphBits G) n d i j = true ∧ k i j = true) := by
  show (dummyAdj G d _ _ ∧ k (min i j) (max i j) = true) ↔ _
  rw [min_eq_left hij.le, max_eq_right hij.le, P1x.adjX_graphBits G d i j (by omega) hj,
    decide_eq_true_iff]
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def mA (n e : ℕ) : ℕ := gRC n + gS n * gBS n + 4 * gLg n + e * gBS n
def InFW (n i : ℕ) : Prop :=
  ∃ r, r < 2 * gS n ∧ blkA n r + 4 * gLg n ≤ i ∧ i < blkA n r + 8 * gLg n
def FreeOK (n : ℕ) (c0 c : List Bool) : Prop :=
  c.length = c0.length ∧ ∀ i, ¬ InFW n i → c.getD i false = c0.getD i false
theorem FreeOK.refl (n : ℕ) (c : List Bool) : FreeOK n c c := ⟨rfl, fun _ _ => rfl⟩
theorem FreeOK.trans {n : ℕ} {c0 c1 c2 : List Bool} (h1 : FreeOK n c0 c1) (h2 : FreeOK n c1 c2) :
    FreeOK n c0 c2 := ⟨h2.1.trans h1.1, fun i hi => (h2.2 i hi).trans (h1.2 i hi)⟩
theorem mA_fw {n e : ℕ} (he : e < gS n) : InFW n (mA n e) := by
  refine ⟨gS n + e, by omega, ?_, ?_⟩
  · unfold blkA mA; ring_nf; omega
  · have : 1 ≤ gLg n := by unfold gLg; omega
    unfold blkA mA; ring_nf; omega
theorem FreeOK.bitsSet_mA {n : ℕ} {c0 c : List Bool} (h : FreeOK n c0 c) {e : ℕ} (he : e < gS n)
    (v : ℕ) : FreeOK n c0 (bitsSet c (mA n e) 1 v) := by
  refine h.trans ⟨bitsSet_length _ _ _ _, fun i hi => ?_⟩
  rw [getD_bitsSet_out]
  by_contra hc
  exact hi (show i = mA n e by omega ▸ mA_fw he)
theorem lg_pos (n : ℕ) : 1 ≤ gLg n := by unfold gLg; omega
theorem gB_le_gBS (n : ℕ) (hn : 1 ≤ n) : gB n ≤ gBS n := by
  unfold gBS
  have : 1 ≤ gS n := by unfold gS gN2; nlinarith
  nlinarith
theorem mA_inj {n e e' : ℕ} (hn : 1 ≤ n) (h : mA n e = mA n e') : e = e' := by
  have hp : 0 < gBS n := by
    have h1 := gB_le_gBS n hn
    have h2 : 8 ≤ gB n := by unfold gB gLg; omega
    omega
  unfold mA at h
  have : e * gBS n = e' * gBS n := by omega
  exact Nat.eq_of_mul_eq_mul_right hp this
structure FC (x : List Bool) (w n d tb : ℕ) (s : St NR) : Prop where
  hT : TB tb
  hS : StdPre x w n s
  hdn : d ≤ n
  pDim : s.reg RDim = n + d
  pDd : s.reg RDd = d
  pSb : s.reg RSb = gRC n + 4 * gLg n
  pSt : s.reg RSt = gBS n
  pSw : s.reg RSw = 4 * gLg n
  pSp : s.reg RSp = 0
  pPe : s.reg RPe = 0
  pPy : s.reg RPy = 0
  pZf : s.reg RZf = 0
  pMf : s.reg RMf = 1
  pMb : s.reg RMb = gRC n + gS n * gBS n + 4 * gLg n
  pMst : s.reg RMst = gBS n
  one : s.reg (lc tb 23) = 1
def MF (tb : ℕ) (q : Reg) : Prop := Scr (tb + 4) 19 q ∨ Scr (tb + 64) 280 q
def GK (x : List Bool) (w : ℕ) (M : Reg → Prop) (s s' : St NR) : Prop :=
  Kp M s s' ∧ s'.cat.length = s.cat.length ∧ RegOK w s' ∧ HeadsOK x s'
theorem GK.trans {M : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : GK x w M s₁ s₂) (h₂ : GK x w M s₂ s₃) :
    GK x w M s₁ s₃ := ⟨Kp.trans h₁.1 h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2⟩
theorem GK.mono {M M' : Reg → Prop} {s s' : St NR} (h : GK x w M s s') (hM : ∀ q, M q → M' q) :
    GK x w M' s s' := ⟨h.1.mono hM, h.2⟩
theorem GK.reg {M : Reg → Prop} {s s' : St NR} (h : GK x w M s s') {q : Reg} (hq : ¬ M q) :
    s'.reg q = s.reg q := h.1 q hq
theorem SP.gk {M : Reg → Prop} {s s' : St NR} (h : SP x w M s s') : GK x w M s s' :=
  ⟨h.1, by rw [h.2.1], h.2.2.2⟩
theorem SPC.gk {M : Reg → Prop} {s s' : St NR} (h : SPC x w M s s') : GK x w M s s' :=
  ⟨h.1, h.2.1, h.2.2.2⟩
theorem SPO.gk {M : Reg → Prop} {s s' : St NR} (h : SPO x w M s s') : GK x w M s s' :=
  ⟨h.1, by rw [h.2.1], h.2.2⟩
theorem nMF_low {tb : ℕ} (h : TB tb) {q : Reg} (hq : q.val < 64) : ¬ MF tb q := by
  have := h.1; rintro (e | e) <;> (unfold Scr at e; omega)
theorem nMF_lc {tb k : ℕ} (h : TB tb) (hk : k < 4 ∨ (23 ≤ k ∧ k < 64)) : ¬ MF tb (lc tb k) := by
  rintro (e | e) <;> (unfold Scr at e; rw [lc_val h (by omega)] at e; omega)
theorem MF_lc {tb k : ℕ} (h : TB tb) (hk : 4 ≤ k) (hk' : k < 23) : MF tb (lc tb k) := by
  left; unfold Scr; rw [lc_val h (by omega)]; omega
theorem MF_cb {tb j : ℕ} (hj : j ≤ 280) (q : Reg) (hq : Scr (tb + 64) j q) : MF tb q := by
  right; unfold Scr at *; omega
theorem MF_MP {tb : ℕ} (q : Reg) (hq : MF tb q) : MP tb q := by
  right; right; right; rcases hq with e | e <;> (unfold Scr at *; omega)
theorem FC.gk {n d tb : ℕ} {s s' : St NR} (h : FC x w n d tb s) (h' : GK x w (MF tb) s s') :
    FC x w n d tb s' := by
  have e : ∀ q : Reg, q.val < 64 → s'.reg q = s.reg q := fun q hq => h'.1 q (nMF_low h.hT hq)
  exact ⟨h.hT, stdpre_of h.hS (fun q hq => e q (by omega)) h'.2.2.1 h'.2.2.2 h'.2.1, h.hdn,
    (e RDim (by decide)).trans h.pDim, (e RDd (by decide)).trans h.pDd,
    (e RSb (by decide)).trans h.pSb, (e RSt (by decide)).trans h.pSt,
    (e RSw (by decide)).trans h.pSw, (e RSp (by decide)).trans h.pSp,
    (e RPe (by decide)).trans h.pPe, (e RPy (by decide)).trans h.pPy,
    (e RZf (by decide)).trans h.pZf, (e RMf (by decide)).trans h.pMf,
    (e RMb (by decide)).trans h.pMb, (e RMst (by decide)).trans h.pMst,
    (h'.1 _ (nMF_lc h.hT (Or.inr ⟨by norm_num, by norm_num⟩))).trans h.one⟩
section
variable {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s)
include h
theorem FC.sz : Sz n x.length s.cat.length w := stdpre_sz h.hS
theorem FC.R : RegOK w s := h.hS.2.2.2.1
theorem FC.H : HeadsOK x s := h.hS.2.2.2.2.1
theorem FC.RN : s.reg RN = n := h.hS.2.2.1.1
theorem FC.RN2 : s.reg RN2 = gN2 n := h.hS.2.2.1.2.1
theorem FC.RS : s.reg RS = gS n := h.hS.2.2.1.2.2.1
theorem FC.n1 : 1 ≤ n := h.hS.1
theorem FC.cat_ge : gEB n ≤ s.cat.length := by
  have := h.hS.2.2.2.2.2.1; unfold gU at this; omega
theorem FC.N2 : n + d ≤ gN2 n := by have := h.hdn; unfold gN2; omega
theorem FC.keep (a b : ℕ) :
    keepM s.cat (gN2 n) (opar s) a b = s.cat.getD (mA n (min a b * gN2 n + max a b)) false := by
  unfold keepM mA
  simp only [opar, h.pMf, h.pMb, h.pMst]
  simp
end
theorem FC.oparOK {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) : OParOK n w (opar s) := by
  have hz := h.sz
  have hbw := hz.b_lt_w
  have hl := lg_pos n
  have hbb := gB_le_gBS n h.n1
  have hgB : gB n = 8 * gLg n := rfl
  have hdn := h.hdn
  refine ⟨by show s.reg RDim = n + s.reg RDd; rw [h.pDim, h.pDd],
    by show s.reg RDd ≤ n; rw [h.pDd]; exact hdn,
    by show s.reg RSw < w; rw [h.pSw]; omega,
    by show s.reg RSp ≤ 1; rw [h.pSp]; omega,
    by show s.reg RPe ≤ 1; rw [h.pPe]; omega,
    by show s.reg RZf ≤ 1; rw [h.pZf]; omega,
    by show s.reg RMf ≤ 1; rw [h.pMf],
    fun e he => ?_, fun _ e he => ?_,
    by show 2 ^ s.reg RSw ≤ 2 ^ gB n; rw [h.pSw]; exact Nat.pow_le_pow_right (by norm_num) (by omega),
    by show s.reg RPy ≤ 2 ^ gB n; rw [h.pPy]; exact Nat.zero_le _⟩
  · show s.reg RSb + e * s.reg RSt + s.reg RSw ≤ gEB n
    rw [h.pSb, h.pSt, h.pSw]
    have h3 := Nat.mul_le_mul_right (gBS n) (show e + 1 ≤ gS n from he)
    rw [add_mul, one_mul] at h3
    unfold gEB gRC; omega
  · show s.reg RMb + e * s.reg RMst < gEB n
    rw [h.pMb, h.pMst]
    have h3 := Nat.mul_le_mul_right (gBS n) (show e + 1 ≤ gS n from he)
    rw [add_mul, one_mul] at h3
    unfold gEB gRC; omega
theorem FC.srcDisj {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) : SrcDisjoint n (opar s) := by
  have hl := lg_pos n
  have hbb := gB_le_gBS n h.n1
  have hgB : gB n = 8 * gLg n := rfl
  refine ⟨by show s.reg RSw ≤ s.reg RSt; rw [h.pSw, h.pSt]; omega, fun _ e e' he he' => ?_⟩
  show ¬ (s.reg RSb + e * s.reg RSt ≤ s.reg RMb + e' * s.reg RMst ∧
    s.reg RMb + e' * s.reg RMst < s.reg RSb + e * s.reg RSt + s.reg RSw)
  rw [h.pSb, h.pSt, h.pSw, h.pMb, h.pMst]
  have h3 := Nat.mul_le_mul_right (gBS n) (show e + 1 ≤ gS n from he)
  rw [add_mul, one_mul] at h3
  omega
theorem FC.mA_nsrc {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) {e e' : ℕ} (he : e < gS n) :
    ¬ ((opar s).sb + e * (opar s).st ≤ mA n e' ∧ mA n e' < (opar s).sb + e * (opar s).st + (opar s).sw) := by
  have hl := lg_pos n
  have hbb := gB_le_gBS n h.n1
  have hgB : gB n = 8 * gLg n := rfl
  show ¬ (s.reg RSb + e * s.reg RSt ≤ mA n e' ∧ mA n e' < s.reg RSb + e * s.reg RSt + s.reg RSw)
  rw [h.pSb, h.pSt, h.pSw]
  have h3 := Nat.mul_le_mul_right (gBS n) (show e + 1 ≤ gS n from he)
  rw [add_mul, one_mul] at h3
  unfold mA
  omega
theorem FC.src_fw {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) {e i : ℕ} (he : e < gS n)
    (h1 : (opar s).sb + e * (opar s).st ≤ i) (h2 : i < (opar s).sb + e * (opar s).st + (opar s).sw) :
    InFW n i := by
  change s.reg RSb + e * s.reg RSt ≤ i at h1
  change i < s.reg RSb + e * s.reg RSt + s.reg RSw at h2
  rw [h.pSb, h.pSt] at h1; rw [h.pSb, h.pSt, h.pSw] at h2
  refine ⟨e, by omega, ?_, ?_⟩ <;> (unfold blkA; omega)
theorem FC.onlySrc {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) {c c' : List Bool}
    (ho : OnlySrc n (opar s) c c') : FreeOK n c c' :=
  ⟨ho.1, fun i hi => ho.2 i (fun e he hh => hi (h.src_fw he hh.1 hh.2))⟩
theorem FC.onlySrc_mA {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) {c c' : List Bool}
    (ho : OnlySrc n (opar s) c c') (e' : ℕ) : c'.getD (mA n e') false = c.getD (mA n e') false :=
  ho.2 _ (fun e he => h.mA_nsrc he)
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
section
variable (L : LibOps) (tb : ℕ)
def f2Setup : Prog NR :=
  .seq (.op (.clr (lc tb 23))) (.seq (.op (.inc (lc tb 23))) (.seq (.op (.clr (lc tb 11)))
  (.seq (L.mul RMb RS RBS (tb + 64))
  (.seq (.op (.add RMb RRC)) (.seq (.op (.add RMb R4Lg))
  (.seq (.op (.clr RMf)) (.seq (.op (.inc RMf)) (.seq (.op (.mov RMst RBS))
  (.seq (.op (.mov RSb RRC)) (.seq (.op (.add RSb R4Lg)) (.seq (.op (.mov RSt RBS))
  (.seq (.op (.mov RSw R4Lg)) (.op (.clr RSp))))))))))))))
def f2Init : Prog NR :=
  forC (lc tb 6) RS (.seq (L.mul (lc tb 21) (lc tb 6) RMst (tb + 64))
    (.seq (.op (.add (lc tb 21) RMb)) (L.writeBits (lc tb 21) (lc tb 23) (lc tb 23) (tb + 64))))
end
def MSU (tb : ℕ) (q : Reg) : Prop := ParamReg q ∨ MF tb q ∨ q = lc tb 23
theorem MF_MSU {tb : ℕ} (q : Reg) (h : MF tb q) : MSU tb q := Or.inr (Or.inl h)
theorem gl_RS {n : ℕ} {s : St NR} (h : Globals n s) : s.reg RS = gS n := h.2.2.1
theorem gl_RBS {n : ℕ} {s : St NR} (h : Globals n s) : s.reg RBS = gBS n := h.2.2.2.2.2.1
theorem gl_RRC {n : ℕ} {s : St NR} (h : Globals n s) : s.reg RRC = gRC n :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem gl_R4Lg {n : ℕ} {s : St NR} (h : Globals n s) : s.reg R4Lg = 4 * gLg n :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem pr_RMb : ParamReg RMb := by unfold ParamReg; decide
theorem pr_RMf : ParamReg RMf := by unfold ParamReg; decide
theorem pr_RMst : ParamReg RMst := by unfold ParamReg; decide
theorem pr_RSb : ParamReg RSb := by unfold ParamReg; decide
theorem pr_RSt : ParamReg RSt := by unfold ParamReg; decide
theorem pr_RSw : ParamReg RSw := by unfold ParamReg; decide
theorem pr_RSp : ParamReg RSp := by unfold ParamReg; decide
theorem nPR_lc {tb k : ℕ} (h : TB tb) (hk : k < 64) : ¬ ParamReg (lc tb k) := by
  unfold ParamReg; rw [lc_val h hk]; have := h.1; omega
theorem gEB_eq (n : ℕ) : gEB n = gRC n + 2 * (gS n * gBS n) := by unfold gEB gRC; ring
section
variable (L : LibOps) (hL : LibOK L)
include hL
theorem f2Setup_spec {n d tb : ℕ} {s : St NR} (hT : TB tb) (hS : StdPre x w n s) (hdn : d ≤ n)
    (hD : s.reg RDim = n + d) (hDd : s.reg RDd = d) (hPe : s.reg RPe = 0) (hPy : s.reg RPy = 0)
    (hZf : s.reg RZf = 0) :
    Terminates x w (f2Setup L tb) s (fun s' => FC x w n d tb s' ∧ SP x w (MSU tb) s s')
      (Bb x.length s.cat.length w n ^ 3) := by
  have hz := stdpre_sz hS
  have hG := hS.2.2.1
  have hR : RegOK w s := hS.2.2.2.1
  have hH : HeadsOK x s := hS.2.2.2.2.1
  have hB16 := hz.b16
  have hbw := hz.base_lt_w
  have hbl := hz.b_le_base
  have hcl := hz.le_base
  have hcat : gEB n ≤ s.cat.length := by have := hS.2.2.2.2.2.1; unfold gU at this; omega
  have hl := lg_pos n
  have hbb := gB_le_gBS n hS.1
  have hgB : gB n = 8 * gLg n := rfl
  have hE := gEB_eq n
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by have := hz.b_lt_w; omega)
  have hBw : w ≤ Bb x.length s.cat.length w n := hz.hw
  have hT1 := hT.1
  unfold f2Setup
  have hp1 := pow_step hB16 1 (l := 2)
  have hp2 := pow_step hB16 2 (l := 3)
  simp only [pow_one] at hp1
  refine (T_op_seq (T_op_seq (T_op_seq (B := 20 * (w + 2) + 10) ?_))).mono (fun _ h => h) (by omega)
  have e1 : ∀ s' : St NR, Op.sem x w (.inc (lc tb 23)) s' = setReg s' (lc tb 23) ((s'.reg (lc tb 23) + 1) % 2 ^ w) :=
    fun _ => rfl
  rw [sem_clr, e1, sem_clr]
  set s3 := setReg (setReg (setReg s (lc tb 23) 0) (lc tb 23)
    (((setReg s (lc tb 23) 0).reg (lc tb 23) + 1) % 2 ^ w)) (lc tb 11) 0 with hs3
  have h3one : s3.reg (lc tb 23) = 1 := by
    rw [hs3, setReg_reg_ne _ _ (lc_ne hT), setReg_reg_self, setReg_reg_self, zero_add,
      Nat.mod_eq_of_lt hw1]
  have h03 : SP x w (fun q => q = lc tb 23 ∨ q = lc tb 11) s s3 := by
    have a1 := SP.set (M := fun q => q = lc tb 23 ∨ q = lc tb 11) hR hH (Or.inl rfl) (Nat.two_pow_pos w)
    have a2 := SP.set (M := fun q => q = lc tb 23 ∨ q = lc tb 11) (hR.setReg (r := lc tb 23) (Nat.two_pow_pos w)) hH
      (Or.inl rfl) (Nat.mod_lt (((setReg s (lc tb 23) 0).reg (lc tb 23) + 1)) (Nat.two_pow_pos w))
    exact (a1.trans a2).trans (SP.set a2.2.2.2.1 hH (Or.inr rfl) (Nat.two_pow_pos w))
  have k3 : ∀ q : Reg, q.val < 64 → s3.reg q = s.reg q := fun q hq => h03.reg (by
    rintro (e | e) <;> (rw [e, lc_val hT (by norm_num)] at hq; omega))
  have hR3 : RegOK w s3 := h03.2.2.2.1
  have hH3 : HeadsOK x s3 := h03.2.2.2.2
  have hc3 : s3.cat = s.cat := h03.2.1
  have hG3 : ∀ q : Reg, q.val < 16 → s3.reg q = s.reg q := fun q hq => k3 q (by omega)
  have hRS : s3.reg RS = gS n := (k3 RS (by decide)).trans (gl_RS hG)
  have hRBS : s3.reg RBS = gBS n := (k3 RBS (by decide)).trans (gl_RBS hG)
  have hSB : gS n * gBS n ≤ gEB n := by rw [hE]; omega
  have hS1 : 1 ≤ gS n := by have := hS.1; unfold gS gN2; nlinarith
  have hBS1 : 1 ≤ gBS n := by have : 8 ≤ gB n := by unfold gB; omega
                              omega
  have hS2 : gS n ≤ gS n * gBS n := Nat.le_mul_of_pos_right _ hBS1
  have hBS2 : gBS n ≤ gS n * gBS n := Nat.le_mul_of_pos_left _ hS1
  refine Terminates.seq' (T_mul L hL hT (M := fun q => q = RMb ∨ Scr (tb + 64) 8 q)
    (fun q hq => Or.inr hq) RMb RS RBS (Or.inl rfl) (rg_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) (rg_nscr hT (by norm_num)) s3 hR3 hH3
    (hz.mul_ok (by rw [hRS]; omega) (by rw [hRBS]; omega)))
    (fun s4 hs4 => ?_) (B₂ := 10) le_rfl
  obtain ⟨h4v, h4⟩ := hs4
  rw [hRS, hRBS] at h4v
  have hR4 : RegOK w s4 := h4.2.2.2.1
  have hH4 : HeadsOK x s4 := h4.2.2.2.2
  have k4 : ∀ q : Reg, q.val < 64 → q ≠ RMb → s4.reg q = s.reg q := fun q hq hne => by
    rw [h4.reg (q := q) (by rintro (e | e); exact hne e; unfold Scr at e; omega)]; exact k3 q hq
  have hRRC : s4.reg RRC = gRC n := (k4 RRC (by decide) (by decide)).trans (gl_RRC hG)
  have hR4L : s4.reg R4Lg = 4 * gLg n := (k4 R4Lg (by decide) (by decide)).trans (gl_R4Lg hG)
  have hRBS4 : s4.reg RBS = gBS n := (k4 RBS (by decide) (by decide)).trans (gl_RBS hG)
  have h423 : s4.reg (lc tb 23) = 1 := by
    rw [h4.reg (q := lc tb 23) (by rintro (e | e); exact absurd e (lc_ne_rg hT (by norm_num) (by norm_num)); unfold Scr at e; rw [lc_val hT (by norm_num)] at e; omega)]
    exact h3one
  refine T_op_seq (B := 9) (T_op_seq (B := 8) (T_op_seq (B := 7) (T_op_seq (B := 6)
    (T_op_seq (B := 5) (T_op_seq (B := 4) (T_op_seq (B := 3) (T_op_seq (B := 2)
    (T_op_seq (B := 1) (T_op ?_)))))))))
  simp only [Op.sem]
  generalize hSdef : setReg _ RSp 0 = S
  have hK : ∀ q, ¬ ParamReg q → S.reg q = s4.reg q := by
    intro q hq
    have n1 : q ≠ RSp := fun e => hq (e ▸ pr_RSp)
    have n2 : q ≠ RSw := fun e => hq (e ▸ pr_RSw)
    have n3 : q ≠ RSt := fun e => hq (e ▸ pr_RSt)
    have n4 : q ≠ RSb := fun e => hq (e ▸ pr_RSb)
    have n5 : q ≠ RMst := fun e => hq (e ▸ pr_RMst)
    have n6 : q ≠ RMf := fun e => hq (e ▸ pr_RMf)
    have n7 : q ≠ RMb := fun e => hq (e ▸ pr_RMb)
    rw [← hSdef]
    simp only [setReg_reg', n1, n2, n3, n4, n5, n6, n7, if_false]
  have hNM : ∀ q : Reg, q.val < 64 → ¬ ParamReg q → S.reg q = s.reg q := fun q hq hp => by
    rw [hK q hp]; exact k4 q hq (fun e => hp (e ▸ pr_RMb))
  have hbig : gS n * gBS n + gRC n + 4 * gLg n < 2 ^ w := by
    have : gB n ≤ gEB n := by rw [hE]; omega
    omega
  have vSp : S.reg RSp = 0 := by rw [← hSdef]; simp
  have vSw : S.reg RSw = 4 * gLg n := by
    rw [← hSdef]; simp (config := {decide := true}) only [setReg_reg', RSp, RSw, if_false, if_true]
    exact hR4L
  have vSt : S.reg RSt = gBS n := by
    rw [← hSdef]; simp (config := {decide := true}) only [setReg_reg', RSp, RSw, RSt, if_false, if_true]
    exact hRBS4
  have vSb : S.reg RSb = gRC n + 4 * gLg n := by
    rw [← hSdef]
    simp (config := {decide := true}) only [setReg_reg', RSp, RSw, RSt, RSb, RRC, R4Lg, if_false, if_true]
    rw [show s4.reg (rg 13) = gRC n from hRRC, show s4.reg (rg 14) = 4 * gLg n from hR4L]
    exact Nat.mod_eq_of_lt (by omega)
  have vMst : S.reg RMst = gBS n := by
    rw [← hSdef]
    simp (config := {decide := true}) only [setReg_reg', RSp, RSw, RSt, RSb, RMst, if_false, if_true]
    exact hRBS4
  have vMf : S.reg RMf = 1 := by
    rw [← hSdef]
    simp (config := {decide := true}) only [setReg_reg', RSp, RSw, RSt, RSb, RMst, RMf, if_false, if_true]
    exact Nat.mod_eq_of_lt hw1
  have vMb : S.reg RMb = gRC n + gS n * gBS n + 4 * gLg n := by
    rw [← hSdef]
    simp (config := {decide := true}) only [setReg_reg', RSp, RSw, RSt, RSb, RMst, RMf, RMb, RRC, R4Lg,
      if_false, if_true]
    rw [show s4.reg (rg 28) = gS n * gBS n from h4v, show s4.reg (rg 13) = gRC n from hRRC,
      show s4.reg (rg 14) = 4 * gLg n from hR4L]
    have m1 : (gS n * gBS n + gRC n) % 2 ^ w = gS n * gBS n + gRC n := Nat.mod_eq_of_lt (by omega)
    rw [m1]
    have m2 : (gS n * gBS n + gRC n + 4 * gLg n) % 2 ^ w = gS n * gBS n + gRC n + 4 * gLg n :=
      Nat.mod_eq_of_lt hbig
    rw [m2]
    omega
  have vX : ∀ X : Reg, X.val < 64 → X ≠ RSp → X ≠ RSw → X ≠ RSt → X ≠ RSb → X ≠ RMst → X ≠ RMf → X ≠ RMb →
      S.reg X = s.reg X := by
    intro X hX n1 n2 n3 n4 n5 n6 n7
    rw [← hSdef]; simp only [setReg_reg', n1, n2, n3, n4, n5, n6, n7, if_false]
    exact k4 X hX n7
  have hRS' : RegOK w S := by
    intro q
    by_cases e1 : q = RSp
    · rw [e1, vSp]; exact Nat.two_pow_pos w
    by_cases e2 : q = RSw
    · rw [e2, vSw]; omega
    by_cases e3 : q = RSt
    · rw [e3, vSt]; omega
    by_cases e4 : q = RSb
    · rw [e4, vSb]; omega
    by_cases e5 : q = RMst
    · rw [e5, vMst]; omega
    by_cases e6 : q = RMf
    · rw [e6, vMf]; exact hw1
    by_cases e7 : q = RMb
    · rw [e7, vMb]; omega
    rw [← hSdef]; simp only [setReg_reg', e1, e2, e3, e4, e5, e6, e7, if_false]
    exact hR4 q
  have hHS : HeadsOK x S := by rw [← hSdef]; exact hH4
  have hcS : S.cat = s.cat := by rw [← hSdef]; exact h4.2.1.trans hc3
  have hoS : S.out = s.out := by rw [← hSdef]; exact h4.2.2.1.trans h03.2.2.1
  refine ⟨⟨hT, stdpre_of hS (fun q hq => hNM q (by omega) (by unfold ParamReg; omega)) hRS' hHS
    (by rw [hcS]), hdn, ?_, ?_, vSb, vSt, vSw, vSp, ?_, ?_, ?_, vMf, vMb, vMst, ?_⟩,
    ⟨fun q hq => ?_, hcS, hoS, hRS', hHS⟩⟩
  · rw [vX RDim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hD
  · rw [vX RDd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hDd
  · rw [vX RPe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hPe
  · rw [vX RPy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hPy
  · rw [vX RZf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hZf
  · rw [hK _ (nPR_lc hT (by norm_num))]; exact h423
  · have hp : ¬ ParamReg q := fun h => hq (Or.inl h)
    have hm : ¬ MF tb q := fun h => hq (Or.inr (Or.inl h))
    have h23 : q ≠ lc tb 23 := fun h => hq (Or.inr (Or.inr h))
    rw [hK q hp, h4.reg (q := q) (by rintro (e | e); exact hp (e ▸ pr_RMb); exact hm (MF_cb (by norm_num) q e)),
      h03.reg (q := q) (by rintro (e | e); exact h23 e; exact hm (e ▸ MF_lc hT (by norm_num) (by norm_num)))]
theorem f2Init_spec {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) :
    Terminates x w (f2Init L tb) s
      (fun s' => FC x w n d tb s' ∧ GK x w (MF tb) s s' ∧ FreeOK n s.cat s'.cat ∧ s'.out = s.out ∧
        ∀ e, e < gS n → s'.cat.getD (mA n e) false = true)
      (Bb x.length s.cat.length w n ^ 3) := by
  have hT := h.hT
  have hz := h.sz
  have hB16 := hz.b16
  have hbw := hz.base_lt_w
  have hBg := hz.Bb_ge
  have hcat := h.cat_ge
  have hl := lg_pos n
  have hbb := gB_le_gBS n h.n1
  have hE := gEB_eq n
  have hS1 : 1 ≤ gS n := by have := h.n1; unfold gS gN2; nlinarith
  have hBS1 : 1 ≤ gBS n := by
    have : 8 ≤ gB n := by unfold gB; omega
    omega
  have hS2 : gS n ≤ gS n * gBS n := Nat.le_mul_of_pos_right _ hBS1
  have hBS2 : gBS n ≤ gS n * gBS n := Nat.le_mul_of_pos_left _ hS1
  have hbw' := hz.b_lt_w
  have hgB : gB n = 8 * gLg n := rfl
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  have hp1 := pow_step hB16 1 (l := 2)
  have hp2 := pow_step hB16 2 (l := 3)
  simp only [pow_one] at hp1
  have hzS := hz.hS
  have hzb := hz.hb
  have hSB : gS n + 1 ≤ B := by omega
  let I : ℕ → St NR → Prop := fun k s' => FC x w n d tb s' ∧ GK x w (MF tb) s s' ∧
    FreeOK n s.cat s'.cat ∧ s'.out = s.out ∧ ∀ e, e < k → s'.cat.getD (mA n e) false = true
  have hIset : ∀ k (s' : St NR) (v : ℕ), v ≤ gS n → I k s' → I k (setReg s' (lc tb 6) v) := by
    rintro k s' v hv ⟨j1, j2, j3, j4, j5⟩
    have hset : GK x w (MF tb) s' (setReg s' (lc tb 6) v) :=
      (SP.set j1.R j1.H (MF_lc hT (by norm_num) (by norm_num)) (by omega)).gk
    exact ⟨j1.gk hset, j2.trans hset, j3, j4, j5⟩
  unfold f2Init
  refine (forC_spec (i := lc tb 6) (n := RS) I (gS n) (50 * B) (by omega)
    (lc_ne_rg hT (by norm_num) (by norm_num)) (fun k s' hk hI hi hn => ?_) s
    (hIset 0 s 0 (by omega) ⟨h, ⟨Kp.refl _ _, rfl, h.R, h.H⟩, FreeOK.refl _ _, rfl,
      fun e he => absurd he (by omega)⟩) h.RS).mono (fun s' hs' => ?_) ?_
  rotate_left
  · exact ⟨hs'.1.1, hs'.1.2.1, hs'.1.2.2.1, hs'.1.2.2.2.1, hs'.1.2.2.2.2⟩
  · have e1 : (gS n + 1) * (50 * B + 2) + 1 ≤ B * (50 * B + 2) + 1 := by gcongr
    have e2 : B * (50 * B + 2) + 1 ≤ 53 * (B * B) := by nlinarith
    have e3 : B * B = B ^ 2 := by ring
    have e4 : 256 ≤ B := by
      have : 2 ^ 8 ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by rw [hgB]; omega)
      omega
    have e5 : 256 * B ^ 2 ≤ B * B ^ 2 := Nat.mul_le_mul_right _ e4
    have e6 : B ^ 3 = B * B ^ 2 := by ring
    omega
  obtain ⟨j1, j2, j3, j4, j5⟩ := hI
  have hcl : s'.cat.length = C := j3.1
  have hm1 : s'.reg RMst = gBS n := j1.pMst
  refine Terminates.seq' (T_mul L hL hT (M := fun q => q = lc tb 21 ∨ Scr (tb + 64) 8 q)
    (fun q hq => Or.inr hq) (lc tb 21) (lc tb 6) RMst (Or.inl rfl) (lc_nscr hT (by norm_num))
    (lc_nscr hT (by norm_num)) (rg_nscr hT (by norm_num)) s' j1.R j1.H
    (hz.mul_ok (by rw [hi]; omega) (by rw [hm1]; omega)))
    (fun s2 hs2 => ?_) (B₂ := 1 + 10 * (C + C + 3)) (by omega)
  obtain ⟨h2v, h2⟩ := hs2
  rw [hi, hm1] at h2v
  have h2M : GK x w (MF tb) s' s2 := h2.gk.mono (fun q hq => by
    rcases hq with rfl | hq
    · exact MF_lc hT (by norm_num) (by norm_num)
    · exact MF_cb (by norm_num) q hq)
  have hc2 : FC x w n d tb s2 := j1.gk h2M
  have h2a : s2.reg RMb = gRC n + gS n * gBS n + 4 * gLg n := hc2.pMb
  have hmA : mA n k < gEB n := by
    have h3 := Nat.mul_le_mul_right (gBS n) (show k + 1 ≤ gS n from hk)
    rw [add_mul, one_mul] at h3
    unfold mA; omega
  have hadd : s2.reg (lc tb 21) + s2.reg RMb = mA n k := by rw [h2v, h2a]; unfold mA; ring
  refine T_op_seq (B := 10 * (C + C + 3)) ?_ |>.mono (fun _ h => h) (by omega)
  rw [sem_add s2 (lc tb 21) RMb (by rw [hadd]; omega)]
  set s3 := setReg s2 (lc tb 21) (s2.reg (lc tb 21) + s2.reg RMb) with hs3
  have h3v : s3.reg (lc tb 21) = mA n k := by rw [hs3, setReg_reg_self, hadd]
  have h23 : GK x w (MF tb) s2 s3 :=
    (SP.set hc2.R hc2.H (MF_lc hT (by norm_num) (by norm_num)) (by rw [hadd]; omega)).gk
  have hc3 : FC x w n d tb s3 := hc2.gk h23
  have h3c : s3.cat = s'.cat := by rw [hs3]; exact h2.2.1
  have h3o : s3.out = s'.out := by rw [hs3]; exact h2.2.2.1
  have h3one : s3.reg (lc tb 23) = 1 := hc3.one
  refine (T_writeBits L hL hT (M := fun q => Scr (tb + 64) 8 q) (fun q hq => hq)
    (lc tb 21) (lc tb 23) (lc tb 23) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
    (lc_nscr hT (by norm_num)) s3 hc3.R hc3.H (by rw [h3one]; omega)
    (by rw [h3v, h3one, h3c, hcl]; omega)).mono ?_ ?_
  · rintro s4 ⟨h4c, h4k, h4o, h4R, h4H⟩
    rw [h3v, h3one, h3c] at h4c
    have h34 : GK x w (MF tb) s3 s4 :=
      ⟨h4k.mono (fun q hq => MF_cb (by norm_num) q hq), by rw [h4c, bitsSet_length, h3c], h4R, h4H⟩
    have hc4 : FC x w n d tb s4 := hc3.gk h34
    have h0 : GK x w (MF tb) s s4 := ((j2.trans h2M).trans h23).trans h34
    have hfo : FreeOK n s.cat s4.cat := by rw [h4c]; exact j3.bitsSet_mA hk 1
    have h4i : s4.reg (lc tb 6) = k := by
      rw [h4k _ (lc_nscr hT (by norm_num)), hs3, setReg_reg_ne _ _ (lc_ne hT),
        h2.reg (q := lc tb 6) (by rintro (e | e); exact absurd e (lc_ne hT); exact lc_nscr hT (by norm_num) e), hi]
    refine ⟨hIset (k + 1) s4 (k + 1) (by omega) ⟨hc4, h0, hfo, by rw [h4o, h3o, j4], fun e he => ?_⟩,
      h4i, hc4.RS⟩
    rw [h4c]
    by_cases hek : e = k
    · subst hek
      rw [getD_bitsSet, if_pos ⟨le_refl _, by omega, by rw [hcl]; omega⟩, Nat.sub_self]
      decide
    · have hne : mA n e ≠ mA n k := fun h' => hek (mA_inj h.n1 h')
      rw [getD_bitsSet_out (by omega)]
      exact j5 e (by omega)
  · have := hc3.H.2
    rw [h3c, hcl] at this
    rw [h3v, h3one]
    omega
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
section
variable (L : LibOps) (I : ImpOps) (tb : ℕ)
def f2Addr : Prog NR :=
  .seq (L.mul (lc tb 21) (lc tb 4) RN2 (tb + 64)) (.seq (.op (.add (lc tb 21) (lc tb 5)))
    (.seq (L.mul (lc tb 21) (lc tb 21) RMst (tb + 64)) (.op (.add (lc tb 21) RMb))))
def f2Pair : Prog NR :=
  .seq (f2Addr L tb) (.seq (.op (.clr (lc tb 11)))
    (.seq (L.writeBits (lc tb 21) (lc tb 23) (lc tb 11) (tb + 64))
    (.seq (I.gls (lc tb 12) (tb + 64))
      (.ite (.lt (lc tb 12) RDim) (L.writeBits (lc tb 21) (lc tb 23) (lc tb 23) (tb + 64))
        (.ite (.lt RDim (lc tb 12)) (L.writeBits (lc tb 21) (lc tb 23) (lc tb 23) (tb + 64))
          .skip)))))
def f2Body : Prog NR := .ite (.lt (lc tb 4) (lc tb 5)) (f2Pair L I tb) .skip
def f2Loop : Prog NR := forC (lc tb 4) RDim (forC (lc tb 5) RDim (f2Body L I tb))
end
def MA0 (tb : ℕ) (q : Reg) : Prop := q = lc tb 21 ∨ Scr (tb + 64) 8 q
def MPr (tb : ℕ) (q : Reg) : Prop :=
  q = lc tb 11 ∨ q = lc tb 12 ∨ q = lc tb 21 ∨ Scr (tb + 64) 280 q
theorem nMA0_rg {tb m : ℕ} (hT : TB tb) (hm : m < 64) : ¬ MA0 tb (rg m) := by
  rintro (e | e)
  · exact lc_ne_rg hT (by norm_num) hm e.symm
  · exact rg_nscr hT hm e
theorem nMA0_lc {tb k : ℕ} (hT : TB tb) (hk : k < 64) (hk' : k ≠ 21) : ¬ MA0 tb (lc tb k) := by
  rintro (e | e)
  · exact hk' ((lc_eq_iff hT hk (by norm_num)).1 e)
  · exact lc_nscr hT hk e
theorem MA0_MPr {tb : ℕ} (q : Reg) (h : MA0 tb q) : MPr tb q := by
  rcases h with e | e
  · exact Or.inr (Or.inr (Or.inl e))
  · right; right; right; unfold Scr at e ⊢; omega
theorem MPr_MF {tb : ℕ} (hT : TB tb) (q : Reg) (h : MPr tb q) : MF tb q := by
  rcases h with e | e | e | e
  · exact e ▸ MF_lc hT (by norm_num) (by norm_num)
  · exact e ▸ MF_lc hT (by norm_num) (by norm_num)
  · exact e ▸ MF_lc hT (by norm_num) (by norm_num)
  · exact MF_cb le_rfl q e
theorem nMPr_lc {tb k : ℕ} (hT : TB tb) (hk : k < 64) (h11 : k ≠ 11) (h12 : k ≠ 12) (h21 : k ≠ 21) :
    ¬ MPr tb (lc tb k) := by
  rintro (e | e | e | e)
  · exact h11 ((lc_eq_iff hT hk (by norm_num)).1 e)
  · exact h12 ((lc_eq_iff hT hk (by norm_num)).1 e)
  · exact h21 ((lc_eq_iff hT hk (by norm_num)).1 e)
  · exact lc_nscr hT hk e
theorem nMPr_rg {tb m : ℕ} (hT : TB tb) (hm : m < 64) : ¬ MPr tb (rg m) := by
  rintro (e | e | e | e)
  · exact lc_ne_rg hT (by norm_num) hm e.symm
  · exact lc_ne_rg hT (by norm_num) hm e.symm
  · exact lc_ne_rg hT (by norm_num) hm e.symm
  · exact rg_nscr hT hm e
theorem p2_pair_inj {N a b p q : ℕ} (hb : b < N) (hq : q < N) (h : a * N + b = p * N + q) :
    a = p ∧ b = q := by
  have hN : 0 < N := by omega
  have h1 : (a * N + b) % N = (p * N + q) % N := by rw [h]
  have h2 : (a * N + b) / N = (p * N + q) / N := by rw [h]
  rw [Nat.mul_comm a, Nat.mul_comm p, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hq] at h1
  rw [Nat.mul_comm a, Nat.mul_comm p, Nat.mul_add_div hN, Nat.mul_add_div hN, Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hq] at h2
  omega
theorem p2_pair_lt {N a b : ℕ} (ha : a < N) (hb : b < N) : a * N + b < N * N := by
  have := Nat.mul_le_mul_right N (show a + 1 ≤ N by omega)
  rw [add_mul, one_mul] at this
  omega
section
variable (L : LibOps) (hL : LibOK L)
include hL
theorem f2Addr_spec {n d tb : ℕ} {s : St NR} (h : FC x w n d tb s) {p q : ℕ}
    (hp : s.reg (lc tb 4) = p) (hq : s.reg (lc tb 5) = q) (hpN : p < gN2 n) (hqN : q < gN2 n) :
    Terminates x w (f2Addr L tb) s
      (fun s' => s'.reg (lc tb 21) = mA n (p * gN2 n + q) ∧ SP x w (MA0 tb) s s')
      (Bb x.length s.cat.length w n ^ 2) := by
  have hT := h.hT
  have hz := h.sz
  have hB16 := hz.b16
  have hbw := hz.base_lt_w
  have hcat := h.cat_ge
  have hl := lg_pos n
  have hbb := gB_le_gBS n h.n1
  have hE := gEB_eq n
  have hzS := hz.hS
  have hzb := hz.hb
  have hzN := hz.hN2
  have hgB : gB n = 8 * gLg n := rfl
  have hS1 : 1 ≤ gS n := by have := h.n1; unfold gS gN2; nlinarith
  have hBS1 : 1 ≤ gBS n := by
    have : 8 ≤ gB n := by unfold gB; omega
    omega
  have hBS2 : gBS n ≤ gS n * gBS n := Nat.le_mul_of_pos_left _ hS1
  have he : p * gN2 n + q < gS n := by unfold gS; exact p2_pair_lt hpN hqN
  have hmA : mA n (p * gN2 n + q) < gEB n := by
    have h3 := Nat.mul_le_mul_right (gBS n) (show p * gN2 n + q + 1 ≤ gS n from he)
    rw [add_mul, one_mul] at h3
    unfold mA; omega
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  have hwB : w ≤ B := hz.hw
  have e4 : 256 ≤ B := by
    have : 2 ^ 8 ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by rw [hgB]; omega)
    omega
  have e5 : 256 * B ≤ B * B := Nat.mul_le_mul_right _ e4
  have e6 : B ^ 2 = B * B := by ring
  have hRN2 : s.reg RN2 = gN2 n := h.RN2
  have hRMst : s.reg RMst = gBS n := h.pMst
  have hRMb : s.reg RMb = gRC n + gS n * gBS n + 4 * gLg n := h.pMb
  have hMA : ∀ q, Scr (tb + 64) 8 q → MA0 tb q := fun q hq => Or.inr hq
  refine Terminates.seq' (T_mul L hL hT (M := MA0 tb) hMA (lc tb 21) (lc tb 4) RN2 (Or.inl rfl)
    (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num)) (rg_nscr hT (by norm_num)) s h.R h.H
    (hz.mul_ok (by rw [hp]; omega) (by rw [hRN2]; omega)))
    (fun s1 hs1 => ?_) (B₂ := 20 * (w + 2) + 2) (by omega)
  obtain ⟨h1v, h1⟩ := hs1
  rw [hp, hRN2] at h1v
  have h1q : s1.reg (lc tb 5) = q := by rw [h1.reg (nMA0_lc hT (by norm_num) (by norm_num)), hq]
  refine T_op_seq (B := 20 * (w + 2) + 1) ?_ |>.mono (fun _ h => h) (by omega)
  have hv2 : s1.reg (lc tb 21) + s1.reg (lc tb 5) = p * gN2 n + q := by rw [h1v, h1q]
  rw [sem_add s1 (lc tb 21) (lc tb 5) (by rw [hv2]; omega)]
  set s2 := setReg s1 (lc tb 21) (s1.reg (lc tb 21) + s1.reg (lc tb 5)) with hs2
  have h12 : SP x w (MA0 tb) s1 s2 := SP.set h1.2.2.2.1 h1.2.2.2.2 (Or.inl rfl) (by rw [hv2]; omega)
  have h2v : s2.reg (lc tb 21) = p * gN2 n + q := by rw [hs2, setReg_reg_self, hv2]
  have h02 := h1.trans h12
  have h2m : s2.reg RMst = gBS n := by rw [h02.reg (q := RMst) (nMA0_rg hT (by norm_num)), hRMst]
  refine Terminates.seq' (T_mul L hL hT (M := MA0 tb) hMA (lc tb 21) (lc tb 21) RMst (Or.inl rfl)
    (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num)) (rg_nscr hT (by norm_num)) s2
    h02.2.2.2.1 h02.2.2.2.2 (hz.mul_ok (by rw [h2v]; omega) (by rw [h2m]; omega)))
    (fun s3 hs3 => ?_) (B₂ := 1) (by omega)
  obtain ⟨h3v, h23⟩ := hs3
  rw [h2v, h2m] at h3v
  have h03 := h02.trans h23
  have h3b : s3.reg RMb = gRC n + gS n * gBS n + 4 * gLg n := by
    rw [h03.reg (q := RMb) (nMA0_rg hT (by norm_num)), hRMb]
  have hv4 : s3.reg (lc tb 21) + s3.reg RMb = mA n (p * gN2 n + q) := by
    rw [h3v, h3b]; unfold mA; ring
  refine T_op ?_
  rw [sem_add s3 (lc tb 21) RMb (by rw [hv4]; omega)]
  refine ⟨by rw [setReg_reg_self, hv4], h03.trans ?_⟩
  exact SP.set h03.2.2.2.1 h03.2.2.2.2 (Or.inl rfl) (by rw [hv4]; omega)
end
end CatalyticMatching.Impl.P2
end


