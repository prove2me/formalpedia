-- Prove2me | Definitions.hex_6f.hex_86.Def_DetPermanentApprox_P_05_ramoptB
-- name    : DetPermanentApprox_P_05_ramoptB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:42:40.204796+00:00
-- url     : https://prove2.me/theorems/6f8660f8-36b3-4c6c-a5ea-842424b50f31
-- title:
--   Phase B on the real RAM, part 2: one round of the subgradient method
-- statement:
--   Verified real-RAM programs for the parts of one round of phase B (`DetPermanentApprox_Alg_Optimize`): correction scan and correction gradient, rounding and clipped update, recording of values, and the runtime computation of the parameters (box radius, gradient precision, step size, number of rounds).
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_f4.hex_ea.Def_DetPermanentApprox_Alg_Optimize
import Definitions.hex_ea.hex_85.Def_DetPermanentApprox_P_04_ramoptA

-- ===== Sol_RAMOPT_corr =====
section

/-!
RAMOPT: gradient in the correction branch. With `V` = pointer 225 and `d_V` = register 221:
1. `bPass`: `B[k] := if k = V then X[k] / d_V else 0` (`k < 2n`);
2. `degProg aC aCT aX aB aG`: `G[i] = Σ_j (C i j x_i) B[n+j]`, `G[n+j] = Σ_i (C i j x_{n+j}) B[i]`;
3. `fixPass`: `G[V] := 1`.
Pointers: 201 = `2n`, counter 222, walks 226, 227, 228. Registers 247, 248.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

noncomputable section

/-- `if ptrs q = ptrs q' then A else B`. -/
def eqSel (q q' : ℕ) (A B : Stmt) : Stmt := ifple q q' (ifple q' q A B) B

theorem Triple.eqSel {G : St → Prop} {q q' : ℕ} {A B : Stmt} {P Q : St → Prop} {c : ℕ}
    (hA : Triple G A (fun σ => P σ ∧ σ.ptrs q = σ.ptrs q') Q c)
    (hB : Triple G B (fun σ => P σ ∧ σ.ptrs q ≠ σ.ptrs q') Q c) :
    Triple G (eqSel q q' A B) P Q (c + 2 + 2) := by
  refine Triple.ifple (Triple.ifple ?_ ?_) ?_
  · exact hA.conseq (fun σ ⟨⟨h, h1⟩, h2⟩ => ⟨h, le_antisymm h1 h2⟩) (fun _ h => h) le_rfl
  · exact hB.conseq (fun σ ⟨⟨h, _⟩, h2⟩ => ⟨h, fun e => h2 (e ▸ le_rfl)⟩) (fun _ h => h) le_rfl
  · exact hB.conseq (fun σ ⟨h, h1⟩ => ⟨h, fun e => h1 (e ▸ le_rfl)⟩) (fun _ h => h) (by omega)

def bBody : Stmt :=
  seqs [ops [.load 247 226, .div 247 247 221], eqSel 222 225 (ops [.const 248 0]) (ops [.const 247 0])]

def bPass (aX aB : ℕ) : Stmt :=
  seqs [ops [.pset 226 (addr aX 0), .pset 227 (addr aB 0)], mapLoop 222 201 [226, 227] 227 247 bBody]

def fBody : Stmt :=
  seqs [ops [.load 247 228], eqSel 222 225 (ops [.const 247 1]) (ops [.const 248 0])]

def fixPass (aG : ℕ) : Stmt :=
  seqs [ops [.pset 228 (addr aG 0)], mapLoop 222 201 [228] 228 247 fBody]

def CorrRegs (r : ℕ) : Prop := r = 247 ∨ r = 248

/-- Values of the masked vector. -/
def bVal (m : ℤ → ℝ) (aX : ℕ) (V : ℕ) (dv : ℝ) (k : ℕ) : ℝ :=
  if k = V then m (addr aX k) / dv else 0

theorem bPass_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {aX aB N PB V : ℕ} {dv : ℝ}
    (hX : aX < 64) (hB : aB < 64) (hXB : aX ≠ aB) (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hN : σ0.ptrs 201 = N) (hV : σ0.ptrs 225 = V) (hdv : σ0.regs 221 = dv) (hdv0 : dv ≠ 0)
    (hPB : 64 * N + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hR : ∀ k < N, okR (σ0.mem (addr aX k)) ∧ okR (σ0.mem (addr aX k) / dv)) (hR0 : okR 0) :
    Triple (RegBound okR okP) (bPass aX aB) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ CorrRegs r → σ.regs r = σ0.regs r) ∧
        (∀ q, q ≠ 222 → q ≠ 226 → q ≠ 227 → σ.ptrs q = σ0.ptrs q) ∧
        σ.mem = updMany σ0.mem aB 0 (bVal σ0.mem aX V dv) N)
      (2 + (N * ((2 + (1 + 2 + 2)) + 64 * 2 + 4) + 2) + 0) := by
  have hPa : ∀ k : ℕ, k < 64 → okP (addr k 0) := fun k hk => hP _ (by unfold addr; omega)
    (by unfold addr; omega)
  set y1 : St := ⟨σ0.regs, update (update σ0.ptrs 226 (addr aX 0)) 227 (addr aB 0), σ0.mem⟩ with hy1
  have t1 : Triple (RegBound okR okP) (ops [.pset 226 (addr aX 0), .pset 227 (addr aB 0)])
      (· = σ0) (· = y1) 2 := by
    refine Triple.ops fun σ hσ => ?_
    rw [hσ]
    have hok : OpsOK okR okP [.pset 226 (addr aX 0), .pset 227 (addr aB 0)] σ0 := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact ⟨hPa _ hX, hPa _ hB⟩
    exact ⟨hσ0, hok, by simp [hy1, runOps]⟩
  have hy1b : RegBound okR okP y1 := (hσ0.setPtr (hPa _ hX)).setPtr (hPa _ hB)
  have t2 := mapLoop_spec (okR := okR) (okP := okP) (cnt := 222) (hi := 201) (pout := 227) (rv := 247)
    (ps := [226, 227]) (N := N) (cb := 2 + (1 + 2 + 2)) (WB := CorrRegs)
    (body := bBody) (kout := aB) (o := 0) (f := bVal σ0.mem aX V dv) y1 (by simp) (by simp)
    (by simp) (by simp) (by omega) (Or.inl rfl) hy1b (by simp [hy1, hN]) (by simp [hy1])
    (fun j hj => hP j (by omega) (by omega))
    (fun q hq j hj => by
      simp at hq; rcases hq with rfl | rfl <;> simp [hy1] <;> apply hP <;> unfold addr <;> omega)
    (fun z hz σ1 hσ1 => ?_)
  · refine (t1.seqs_cons (t2.seqs_cons (Triple.seqs_nil fun x h => h.1))).conseq (fun _ h => h)
      (fun σ hσ => ?_) le_rfl
    obtain ⟨hb, hr, _, hq, ho, hm⟩ := hσ
    refine ⟨hb, fun r hr' => hr r hr', fun q h1 h2 h3 => ?_, hm⟩
    rw [ho q (by simp; omega) h1]; simp [hy1, h2, h3]
  · obtain ⟨hb, hr, hc, hq, ho, hm⟩ := hσ1
    have h226 : σ1.ptrs 226 = addr aX z := by
      rw [hq 226 (by simp)]; simpa [hy1] using addr_add aX 0 z
    have h221 : σ1.regs 221 = dv := by rw [hr 221 (by simp [CorrRegs])]; exact hdv
    have h225 : σ1.ptrs 225 = V := by rw [ho 225 (by simp) (by omega)]; simpa [hy1] using hV
    have hxz : σ1.mem (σ1.ptrs 226) = σ0.mem (addr aX z) := by
      rw [h226, hm]; simp only [hy1]; exact updMany_other_array hB hX hXB
    have hz' := hR z hz
    have ta : Triple (RegBound okR okP) (ops [.load 247 226, .div 247 247 221]) (· = σ1)
        (fun σ => RegBound okR okP σ ∧ Fr σ1 σ CorrRegs ∧ σ.regs 247 = σ0.mem (addr aX z) / dv) 2 := by
      refine Triple.ops fun σ hσ => ?_
      rw [hσ]
      have hok : OpsOK okR okP [.load 247 226, .div 247 247 221] σ1 := by
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hxz, h221]; exact ⟨hz'.2, hdv0⟩
      refine ⟨hb, hok, RegBound.run_ops _ hb hok, Fr.run_ops _ (by simp [RegWrite, CorrRegs])
        (Fr.refl σ1 _), by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hxz, h221]⟩
    have tb : Triple (RegBound okR okP) (eqSel 222 225 (ops [.const 248 0]) (ops [.const 247 0]))
        (fun σ => RegBound okR okP σ ∧ Fr σ1 σ CorrRegs ∧ σ.regs 247 = σ0.mem (addr aX z) / dv)
        (fun σ => RegBound okR okP σ ∧ Fr σ1 σ CorrRegs ∧ σ.regs 247 = bVal σ0.mem aX V dv z)
        (1 + 2 + 2) := by
      have hpz : ∀ σ, Fr σ1 σ CorrRegs → σ.ptrs 222 = z ∧ σ.ptrs 225 = V := fun σ hf =>
        ⟨by rw [hf.1, hc], by rw [hf.1, h225]⟩
      refine Triple.eqSel ?_ ?_
      · refine Triple.ops fun σ ⟨⟨hb', hf, h247⟩, he⟩ => ?_
        have hok : OpsOK okR okP [.const 248 0] σ := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hR0
        obtain ⟨p1, p2⟩ := hpz σ hf
        have hzV : z = V := by rw [p1, p2] at he; exact_mod_cast he
        refine ⟨hb', hok, RegBound.run_ops _ hb' hok, Fr.run_ops _ (by simp [RegWrite, CorrRegs]) hf,
          ?_⟩
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h247]; simp [bVal, hzV]
      · refine Triple.ops fun σ ⟨⟨hb', hf, h247⟩, he⟩ => ?_
        have hok : OpsOK okR okP [.const 247 0] σ := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hR0
        obtain ⟨p1, p2⟩ := hpz σ hf
        have hzV : z ≠ V := fun h => he (by rw [p1, p2, h])
        refine ⟨hb', hok, RegBound.run_ops _ hb' hok, Fr.run_ops _ (by simp [RegWrite, CorrRegs]) hf,
          ?_⟩
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; simp [bVal, hzV]
    exact ta.seqs_cons (tb.seqs_cons (Triple.seqs_nil fun x h => h.1)) |>.conseq (fun _ h => h)
      (fun _ h => h) le_rfl

def fixVal (m : ℤ → ℝ) (aG V : ℕ) (k : ℕ) : ℝ := if k = V then 1 else m (addr aG k)

theorem fixPass_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {aG N PB V : ℕ}
    (hG : aG < 64) (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hN : σ0.ptrs 201 = N) (hV : σ0.ptrs 225 = V)
    (hPB : 64 * N + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hR0 : okR 0) (hR1 : okR 1) :
    Triple (RegBound okR okP) (fixPass aG) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ CorrRegs r → σ.regs r = σ0.regs r) ∧
        (∀ q, q ≠ 222 → q ≠ 228 → σ.ptrs q = σ0.ptrs q) ∧
        σ.mem = updMany σ0.mem aG 0 (fixVal σ0.mem aG V) N)
      (1 + (N * ((1 + (1 + 2 + 2)) + 64 * 1 + 4) + 2) + 0) := by
  have hPa : ∀ k : ℕ, k < 64 → okP (addr k 0) := fun k hk => hP _ (by unfold addr; omega)
    (by unfold addr; omega)
  set y1 : St := ⟨σ0.regs, update σ0.ptrs 228 (addr aG 0), σ0.mem⟩ with hy1
  have t1 : Triple (RegBound okR okP) (ops [.pset 228 (addr aG 0)]) (· = σ0) (· = y1) 1 := by
    refine Triple.ops fun σ hσ => ?_
    rw [hσ]
    have hok : OpsOK okR okP [.pset 228 (addr aG 0)] σ0 := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hPa _ hG
    exact ⟨hσ0, hok, by simp [hy1, runOps]⟩
  have hy1b : RegBound okR okP y1 := hσ0.setPtr (hPa _ hG)
  have t2 := mapLoop_spec (okR := okR) (okP := okP) (cnt := 222) (hi := 201) (pout := 228) (rv := 247)
    (ps := [228]) (N := N) (cb := 1 + (1 + 2 + 2)) (WB := CorrRegs)
    (body := fBody) (kout := aG) (o := 0) (f := fixVal σ0.mem aG V) y1 (by simp) (by simp)
    (by simp) (by simp) (by omega) (Or.inl rfl) hy1b (by simp [hy1, hN]) (by simp [hy1])
    (fun j hj => hP j (by omega) (by omega))
    (fun q hq j hj => by
      simp at hq; subst hq; simp [hy1]; apply hP <;> unfold addr <;> omega)
    (fun z hz σ1 hσ1 => ?_)
  · refine (t1.seqs_cons (t2.seqs_cons (Triple.seqs_nil fun x h => h.1))).conseq (fun _ h => h)
      (fun σ hσ => ?_) le_rfl
    obtain ⟨hb, hr, _, hq, ho, hm⟩ := hσ
    refine ⟨hb, fun r hr' => hr r hr', fun q h1 h2 => ?_, hm⟩
    rw [ho q (by simp; omega) h1]; simp [hy1, h2]
  · obtain ⟨hb, hr, hc, hq, ho, hm⟩ := hσ1
    have h228 : σ1.ptrs 228 = addr aG z := by
      rw [hq 228 (by simp)]; simpa [hy1] using addr_add aG 0 z
    have h225 : σ1.ptrs 225 = V := by rw [ho 225 (by simp) (by omega)]; simpa [hy1] using hV
    have hgz : σ1.mem (σ1.ptrs 228) = σ0.mem (addr aG z) := by
      rw [h228, hm]; simp only [hy1]
      have := updMany_of_not (m := σ0.mem) (k := aG) (o := 0) (f := fixVal σ0.mem aG V) (z := z)
        (a := addr aG z) (fun z' hz' => addr_ne_of_ne_i (by omega))
      simpa using this
    have ta : Triple (RegBound okR okP) (ops [.load 247 228]) (· = σ1)
        (fun σ => RegBound okR okP σ ∧ Fr σ1 σ CorrRegs ∧ σ.regs 247 = σ0.mem (addr aG z)) 1 := by
      refine Triple.ops fun σ hσ => ?_
      rw [hσ]
      have hok : OpsOK okR okP [.load 247 228] σ1 := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]
      refine ⟨hb, hok, RegBound.run_ops _ hb hok, Fr.run_ops _ (by simp [RegWrite, CorrRegs])
        (Fr.refl σ1 _), by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hgz]⟩
    have tb : Triple (RegBound okR okP) (eqSel 222 225 (ops [.const 247 1]) (ops [.const 248 0]))
        (fun σ => RegBound okR okP σ ∧ Fr σ1 σ CorrRegs ∧ σ.regs 247 = σ0.mem (addr aG z))
        (fun σ => RegBound okR okP σ ∧ Fr σ1 σ CorrRegs ∧ σ.regs 247 = fixVal σ0.mem aG V z)
        (1 + 2 + 2) := by
      have hpz : ∀ σ, Fr σ1 σ CorrRegs → σ.ptrs 222 = z ∧ σ.ptrs 225 = V := fun σ hf =>
        ⟨by rw [hf.1, hc], by rw [hf.1, h225]⟩
      refine Triple.eqSel ?_ ?_
      · refine Triple.ops fun σ ⟨⟨hb', hf, h247⟩, he⟩ => ?_
        have hok : OpsOK okR okP [.const 247 1] σ := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hR1
        obtain ⟨p1, p2⟩ := hpz σ hf
        have hzV : z = V := by rw [p1, p2] at he; exact_mod_cast he
        refine ⟨hb', hok, RegBound.run_ops _ hb' hok, Fr.run_ops _ (by simp [RegWrite, CorrRegs]) hf,
          ?_⟩
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; simp [fixVal, hzV]
      · refine Triple.ops fun σ ⟨⟨hb', hf, h247⟩, he⟩ => ?_
        have hok : OpsOK okR okP [.const 248 0] σ := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hR0
        obtain ⟨p1, p2⟩ := hpz σ hf
        have hzV : z ≠ V := fun h => he (by rw [p1, p2, h])
        refine ⟨hb', hok, RegBound.run_ops _ hb' hok, Fr.run_ops _ (by simp [RegWrite, CorrRegs]) hf,
          ?_⟩
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h247]; simp [fixVal, hzV]
    exact ta.seqs_cons (tb.seqs_cons (Triple.seqs_nil fun x h => h.1)) |>.conseq (fun _ h => h)
      (fun _ h => h) le_rfl

theorem rowPart_congr {m m' : ℕ → ℕ → ℝ} {av av' bv bv' : ℕ → ℝ} {i j n : ℕ} (hj : j ≤ n)
    (hm : ∀ j' < n, m i j' = m' i j') (ha : av i = av' i) (hb : ∀ j' < n, bv j' = bv' j') :
    rowPart m av bv i j = rowPart m' av' bv' i j :=
  Finset.sum_congr rfl fun j' hj' => by
    simp only [Finset.mem_range] at hj'; rw [hm j' (by omega), ha, hb j' (by omega)]

theorem updMany_congr {m : ℤ → ℝ} {k o N : ℕ} {f f' : ℕ → ℝ} (h : ∀ z < N, f z = f' z) :
    updMany m k o f N = updMany m k o f' N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [updMany]; rw [ih fun z hz => h z (by omega), h N (by omega)]

/-- Value of a two-block `updMany` at index `k < 2n`. -/
theorem updMany_two {m : ℤ → ℝ} {aG n : ℕ} {f1 f2 : ℕ → ℝ} {k : ℕ} (hk : k < 2 * n) :
    updMany (updMany m aG 0 f1 n) aG n f2 n (addr aG k) = if k < n then f1 k else f2 (k - n) := by
  split_ifs with h
  · rw [updMany_of_not fun z' _ => addr_ne_of_ne_i (by omega)]
    simpa using updMany_addr (m := m) (k := aG) (o := 0) (f := f1) (z := n) (z' := k) h
  · have := updMany_addr (m := updMany m aG 0 f1 n) (k := aG) (o := n) (f := f2) (z := n)
      (z' := k - n) (by omega)
    rwa [show n + (k - n) = k by omega] at this

theorem updMany_frame {m : ℤ → ℝ} {k o z : ℕ} {f : ℕ → ℝ} {a : ℤ} (h : ∀ i, a ≠ addr k i) :
    updMany m k o f z a = m a := updMany_of_not fun z' _ => h _

/-- The correction-branch gradient computed by `corrProg`. -/
def gradCorr (m : ℤ → ℝ) (aC aCT aX n V : ℕ) (dv : ℝ) (k : ℕ) : ℝ :=
  if k = V then 1 else if k < n then
    rowPart (fun i j => m (addr aC (i * n + j))) (fun i => m (addr aX (0 + i)))
      (fun j => bVal m aX V dv (n + j)) k n
  else rowPart (fun i j => m (addr aCT (i * n + j))) (fun i => m (addr aX (n + i)))
      (fun j => bVal m aX V dv (0 + j)) (k - n) n

def corrProg (aC aCT aX aB aG : ℕ) : Stmt :=
  seqs [bPass aX aB, degProg aC aCT aX aB aG, fixPass aG]

def corrCost (n : ℕ) : ℕ :=
  (2 + (2 * n * ((2 + (1 + 2 + 2)) + 64 * 2 + 4) + 2) + 0) + degCost n +
    (1 + (2 * n * ((1 + (1 + 2 + 2)) + 64 * 1 + 4) + 2) + 0)

theorem corrProg_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {aC aCT aX aB aG n PB V : ℕ} {dv : ℝ}
    (hC : aC < 64) (hCT : aCT < 64) (hX : aX < 64) (hB : aB < 64) (hG : aG < 64)
    (hXB : aX ≠ aB) (hGC : aG ≠ aC) (hGCT : aG ≠ aCT) (hGX : aG ≠ aX) (hGB : aG ≠ aB)
    (hBC : aB ≠ aC) (hBCT : aB ≠ aCT)
    (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hp200 : σ0.ptrs 200 = n) (hp201 : σ0.ptrs 201 = 2 * n) (hV : σ0.ptrs 225 = V)
    (hdv : σ0.regs 221 = dv) (hdv0 : dv ≠ 0)
    (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hRb : ∀ k < 2 * n, okR (σ0.mem (addr aX k)) ∧ okR (σ0.mem (addr aX k) / dv))
    (hR1 : ∀ i < n, ∀ j < n,
      okR (σ0.mem (addr aC (i * n + j)) * σ0.mem (addr aX (0 + i))) ∧
      okR (σ0.mem (addr aC (i * n + j)) * σ0.mem (addr aX (0 + i)) * bVal σ0.mem aX V dv (n + j)) ∧
      okR (rowPart (fun i j => σ0.mem (addr aC (i * n + j))) (fun i => σ0.mem (addr aX (0 + i)))
        (fun j => bVal σ0.mem aX V dv (n + j)) i (j + 1)))
    (hR2 : ∀ i < n, ∀ j < n,
      okR (σ0.mem (addr aCT (i * n + j)) * σ0.mem (addr aX (n + i))) ∧
      okR (σ0.mem (addr aCT (i * n + j)) * σ0.mem (addr aX (n + i)) * bVal σ0.mem aX V dv (0 + j)) ∧
      okR (rowPart (fun i j => σ0.mem (addr aCT (i * n + j))) (fun i => σ0.mem (addr aX (n + i)))
        (fun j => bVal σ0.mem aX V dv (0 + j)) i (j + 1)))
    (hR0 : okR 0) (hR1' : okR 1) :
    Triple (RegBound okR okP) (corrProg aC aCT aX aB aG) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ (CorrRegs r ∨ RowFoldRegs r) → σ.regs r = σ0.regs r) ∧
        (∀ q, ¬ (RowFoldPtrs q ∨ q = 215 ∨ q = 222 ∨ q = 226 ∨ q = 227 ∨ q = 228) →
          σ.ptrs q = σ0.ptrs q) ∧
        (∀ a, (∀ i, a ≠ addr aB i) → (∀ i, a ≠ addr aG i) → σ.mem a = σ0.mem a) ∧
        ∀ k < 2 * n, σ.mem (addr aG k) = gradCorr σ0.mem aC aCT aX n V dv k)
      (corrCost n) := by
  set m1 := updMany σ0.mem aB 0 (bVal σ0.mem aX V dv) (2 * n) with hm1
  have hm1o : ∀ k i, k < 64 → k ≠ aB → m1 (addr k i) = σ0.mem (addr k i) := fun k i hk hne =>
    updMany_other_array hB hk hne
  have hm1b : ∀ i, i < 2 * n → m1 (addr aB i) = bVal σ0.mem aX V dv i := fun i hi => by
    simpa using updMany_addr (m := σ0.mem) (k := aB) (o := 0) (f := bVal σ0.mem aX V dv) hi
  have ta := bPass_spec (okR := okR) (okP := okP) (aX := aX) (aB := aB) (N := 2 * n) (PB := PB)
    hX hB hXB σ0 hσ0 hp201 hV hdv hdv0 (by omega) hP hRb hR0
  have tb : Triple (RegBound okR okP) (degProg aC aCT aX aB aG)
      (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ CorrRegs r → σ.regs r = σ0.regs r) ∧
        (∀ q, q ≠ 222 → q ≠ 226 → q ≠ 227 → σ.ptrs q = σ0.ptrs q) ∧ σ.mem = m1)
      (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ (CorrRegs r ∨ RowFoldRegs r) → σ.regs r = σ0.regs r) ∧
        (∀ q, ¬ (RowFoldPtrs q ∨ q = 215 ∨ q = 222 ∨ q = 226 ∨ q = 227) → σ.ptrs q = σ0.ptrs q) ∧
        σ.mem = updMany (updMany m1 aG 0
          (fun i => rowPart (fun i j => σ0.mem (addr aC (i * n + j)))
            (fun i => σ0.mem (addr aX (0 + i))) (fun j => bVal σ0.mem aX V dv (n + j)) i n) n) aG n
          (fun i => rowPart (fun i j => σ0.mem (addr aCT (i * n + j)))
            (fun i => σ0.mem (addr aX (n + i))) (fun j => bVal σ0.mem aX V dv (0 + j)) i n) n)
      (degCost n) := by
    refine Triple.ghost (fun σ' ⟨hb, hr, hp, hm⟩ => ?_) (fun _ _ _ h => h)
    have hmv : ∀ k i, k < 64 → k ≠ aB → σ'.mem (addr k i) = σ0.mem (addr k i) := fun k i hk hne => by
      rw [hm]; exact hm1o k i hk hne
    have hmb : ∀ i, i < 2 * n → σ'.mem (addr aB i) = bVal σ0.mem aX V dv i := fun i hi => by
      rw [hm]; exact hm1b i hi
    have hrp1 : ∀ i j, j ≤ n →
        rowPart (fun i j => σ'.mem (addr aC (i * n + j))) (fun i => σ'.mem (addr aX (0 + i)))
          (fun j => σ'.mem (addr aB (n + j))) i j =
        rowPart (fun i j => σ0.mem (addr aC (i * n + j))) (fun i => σ0.mem (addr aX (0 + i)))
          (fun j => bVal σ0.mem aX V dv (n + j)) i j := fun i j hj =>
      rowPart_congr hj (fun j' _ => hmv _ _ hC hBC.symm) (hmv _ _ hX hXB)
        (fun j' hj' => hmb _ (by omega))
    have hrp2 : ∀ i j, j ≤ n →
        rowPart (fun i j => σ'.mem (addr aCT (i * n + j))) (fun i => σ'.mem (addr aX (n + i)))
          (fun j => σ'.mem (addr aB (0 + j))) i j =
        rowPart (fun i j => σ0.mem (addr aCT (i * n + j))) (fun i => σ0.mem (addr aX (n + i)))
          (fun j => bVal σ0.mem aX V dv (0 + j)) i j := fun i j hj =>
      rowPart_congr hj (fun j' _ => hmv _ _ hCT hBCT.symm) (hmv _ _ hX hXB)
        (fun j' hj' => hmb _ (by omega))
    refine (degProg_spec (aC := aC) (aCT := aCT) (aA := aX) (aB := aB) (aD := aG) (n := n) (PB := PB)
      hC hCT hX hB hG hGC hGCT hGX hGB σ' hb (by rw [hp 200 (by omega) (by omega) (by omega)]; exact hp200)
      hPB hP ?_ ?_ hR0).conseq (fun _ h => h) (fun σ hσ => ?_) le_rfl
    · intro i hi j hj
      rw [hmv _ _ hC hBC.symm, hmv _ _ hX hXB, hmb (n + j) (by omega), hrp1 i (j + 1) (by omega)]
      exact hR1 i hi j hj
    · intro i hi j hj
      rw [hmv _ _ hCT hBCT.symm, hmv _ _ hX hXB, hmb (0 + j) (by omega), hrp2 i (j + 1) (by omega)]
      exact hR2 i hi j hj
    · obtain ⟨hb2, hr2, hp2, hm2⟩ := hσ
      refine ⟨hb2, fun r hr' => ?_, fun q hq => ?_, ?_⟩
      · rw [hr2 r (fun h => hr' (Or.inr h)), hr r (fun h => hr' (Or.inl h))]
      · rw [hp2 q (by tauto), hp q (by tauto) (by tauto) (by tauto)]
      · rw [hm2]
        rw [updMany_congr (fun i _ => hrp1 i n le_rfl), updMany_congr (fun i _ => hrp2 i n le_rfl), hm]
  have tc : Triple (RegBound okR okP) (fixPass aG)
      (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ (CorrRegs r ∨ RowFoldRegs r) → σ.regs r = σ0.regs r) ∧
        (∀ q, ¬ (RowFoldPtrs q ∨ q = 215 ∨ q = 222 ∨ q = 226 ∨ q = 227) → σ.ptrs q = σ0.ptrs q) ∧
        σ.mem = updMany (updMany m1 aG 0
          (fun i => rowPart (fun i j => σ0.mem (addr aC (i * n + j)))
            (fun i => σ0.mem (addr aX (0 + i))) (fun j => bVal σ0.mem aX V dv (n + j)) i n) n) aG n
          (fun i => rowPart (fun i j => σ0.mem (addr aCT (i * n + j)))
            (fun i => σ0.mem (addr aX (n + i))) (fun j => bVal σ0.mem aX V dv (0 + j)) i n) n)
      (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ (CorrRegs r ∨ RowFoldRegs r) → σ.regs r = σ0.regs r) ∧
        (∀ q, ¬ (RowFoldPtrs q ∨ q = 215 ∨ q = 222 ∨ q = 226 ∨ q = 227 ∨ q = 228) →
          σ.ptrs q = σ0.ptrs q) ∧
        (∀ a, (∀ i, a ≠ addr aB i) → (∀ i, a ≠ addr aG i) → σ.mem a = σ0.mem a) ∧
        ∀ k < 2 * n, σ.mem (addr aG k) = gradCorr σ0.mem aC aCT aX n V dv k)
      (1 + (2 * n * ((1 + (1 + 2 + 2)) + 64 * 1 + 4) + 2) + 0) := by
    refine Triple.ghost (fun σ' ⟨hb, hr, hp, hm⟩ => ?_) (fun _ _ _ h => h)
    have h201 : σ'.ptrs 201 = 2 * n := by
      rw [hp 201 (by simp [RowFoldPtrs])]; exact_mod_cast hp201
    have h225 : σ'.ptrs 225 = V := by rw [hp 225 (by simp [RowFoldPtrs])]; exact hV
    refine (fixPass_spec (aG := aG) (N := 2 * n) (PB := PB) hG σ' hb h201 h225 (by omega) hP hR0 hR1'
      ).conseq (fun _ h => h) (fun σ hσ => ?_) le_rfl
    obtain ⟨hb2, hr2, hp2, hm2⟩ := hσ
    refine ⟨hb2, fun r hr' => ?_, fun q hq => ?_, fun a ha1 ha2 => ?_, fun k hk => ?_⟩
    · rw [hr2 r (fun h => hr' (Or.inl h)), hr r hr']
    · rw [hp2 q (by tauto) (by tauto), hp q (by tauto)]
    · rw [hm2, updMany_frame ha2, hm, updMany_frame ha2, updMany_frame ha2, hm1, updMany_frame ha1]
    · rw [hm2]
      have := updMany_addr (m := σ'.mem) (k := aG) (o := 0) (f := fixVal σ'.mem aG V) hk
      rw [zero_add] at this
      rw [this, fixVal, hm, updMany_two hk, gradCorr]
  exact (ta.seqs_cons (tb.seqs_cons (tc.seqs_cons (Triple.seqs_nil fun x h => h.1)))).conseq
    (fun _ h => h) (fun _ h => h) (by unfold corrCost; omega)

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_math =====
section

/-!
RAMOPT: links between the array contents computed by the RAM passes and the exact rational
quantities of `DetPermanentApprox.Alg` (`degreeQ`, `correction`, `gradientQ`).
Vertex index `k < 2n`: rows `k < n`, columns `n + j`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main

noncomputable section

/-- Vertex with index `k < 2n`. -/
def vtx (n k : ℕ) (hk : k < 2 * n) : Vertex n :=
  if h : k < n then Sum.inl ⟨k, h⟩ else Sum.inr ⟨k - n, by omega⟩

theorem vtx_inj {n k k' : ℕ} {hk : k < 2 * n} {hk' : k' < 2 * n} (h : vtx n k hk = vtx n k' hk') :
    k = k' := by
  unfold vtx at h
  split_ifs at h <;> (try simp at h) <;> (try omega)

theorem vertexList_length (n : ℕ) : (Alg.vertexList n).length = 2 * n := by
  simp [Alg.vertexList]; ring

theorem vertexList_get (n k : ℕ) (hk : k < (Alg.vertexList n).length) :
    (Alg.vertexList n)[k] = vtx n k (by rw [vertexList_length] at hk; exact hk) := by
  have hk' : k < 2 * n := by rw [vertexList_length] at hk; exact hk
  unfold vtx
  split_ifs with h
  · simp [Alg.vertexList, List.getElem_append, h]
  · simp [Alg.vertexList, List.getElem_append, h]

/-- `x` stored in array `aX`. -/
def XRep (n aX : ℕ) (x : Vertex n → ℚ) (m : ℤ → ℝ) : Prop :=
  ∀ k (hk : k < 2 * n), m (addr aX k) = (x (vtx n k hk) : ℝ)

/-- `C` stored row-major in `aC` and transposed in `aCT`. -/
def CRep (n aC aCT : ℕ) (C : Matrix (Fin n) (Fin n) ℚ) (m : ℤ → ℝ) : Prop :=
  ∀ i j : Fin n, m (addr aC (i * n + j)) = (C i j : ℝ) ∧ m (addr aCT (j * n + i)) = (C i j : ℝ)

theorem XRep.row {n aX : ℕ} {x : Vertex n → ℚ} {m : ℤ → ℝ} (h : XRep n aX x m) (i : Fin n) :
    m (addr aX i) = (x (Sum.inl i) : ℝ) := by
  rw [h i (by omega)]; simp [vtx]

theorem XRep.col {n aX : ℕ} {x : Vertex n → ℚ} {m : ℤ → ℝ} (h : XRep n aX x m) (j : Fin n) :
    m (addr aX (n + j)) = (x (Sum.inr j) : ℝ) := by
  rw [h (n + j) (by omega)]; simp [vtx]

theorem deg_row {n aC aCT aX : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} {x : Vertex n → ℚ} {m : ℤ → ℝ}
    (hC : CRep n aC aCT C m) (hX : XRep n aX x m) (i : Fin n) :
    rowPart (fun i j => m (addr aC (i * n + j))) (fun i => m (addr aX (0 + i)))
      (fun j => m (addr aX (n + j))) i n = (Alg.degreeQ C x (Sum.inl i) : ℝ) := by
  unfold rowPart Alg.degreeQ
  rw [← Fin.sum_univ_eq_sum_range]; push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hC i j).1, zero_add, hX.row i, hX.col j]

theorem deg_col {n aC aCT aX : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} {x : Vertex n → ℚ} {m : ℤ → ℝ}
    (hC : CRep n aC aCT C m) (hX : XRep n aX x m) (j : Fin n) :
    rowPart (fun i j => m (addr aCT (i * n + j))) (fun i => m (addr aX (n + i)))
      (fun j => m (addr aX (0 + j))) j n = (Alg.degreeQ C x (Sum.inr j) : ℝ) := by
  unfold rowPart Alg.degreeQ
  rw [← Fin.sum_univ_eq_sum_range]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hC i j).2, zero_add, hX.row i, hX.col j]; ring

/-- Degree at vertex index `k`. -/
theorem deg_val {n aC aCT aX : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} {x : Vertex n → ℚ} {m : ℤ → ℝ}
    (hC : CRep n aC aCT C m) (hX : XRep n aX x m) (k : ℕ) (hk : k < 2 * n) :
    (if k < n then rowPart (fun i j => m (addr aC (i * n + j))) (fun i => m (addr aX (0 + i)))
      (fun j => m (addr aX (n + j))) k n
    else rowPart (fun i j => m (addr aCT (i * n + j))) (fun i => m (addr aX (n + i)))
      (fun j => m (addr aX (0 + j))) (k - n) n) = (Alg.degreeQ C x (vtx n k hk) : ℝ) := by
  unfold vtx
  split_ifs with h
  · exact deg_row hC hX ⟨k, h⟩
  · exact deg_col hC hX ⟨k - n, by omega⟩

/-- The scan finds no vertex: no correction. -/
theorem correction_none {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (x : Vertex n → ℚ)
    (h : ∀ v (hv : v < 2 * n),
      ¬ ((3 * degreeCutoff s / 8 : ℚ) : ℝ) < (Alg.degreeQ C x (vtx n v hv) : ℝ)) :
    Alg.correction C s x = none := by
  unfold Alg.correction
  rw [List.find?_eq_none]
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  rw [vertexList_get]
  have := h k (by rw [vertexList_length] at hk; exact hk)
  simp only [decide_eq_true_eq]
  exact fun h' => this (by exact_mod_cast h')

/-- The scan finds `v` (the first index with large degree): correction at `vtx v`. -/
theorem correction_some {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (x : Vertex n → ℚ)
    (v : ℕ) (hv : v < 2 * n)
    (h1 : ((3 * degreeCutoff s / 8 : ℚ) : ℝ) < (Alg.degreeQ C x (vtx n v hv) : ℝ))
    (h2 : ∀ v' (hv' : v' < v),
      ¬ ((3 * degreeCutoff s / 8 : ℚ) : ℝ) < (Alg.degreeQ C x (vtx n v' (by omega)) : ℝ)) :
    Alg.correction C s x = some (vtx n v hv) := by
  unfold Alg.correction
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp only [decide_eq_true_eq]; exact_mod_cast h1, v, by rw [vertexList_length]; exact hv,
    by rw [vertexList_get], fun j hj => ?_⟩
  rw [vertexList_get]
  have := h2 j hj
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun h' => this (by exact_mod_cast h')

/-- The correction-branch gradient computed by `corrProg` is `gradientQ`. -/
theorem gradCorr_eq {n aC aCT aX : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} {s : ℕ} {x : Vertex n → ℚ}
    {m : ℤ → ℝ} (hC : CRep n aC aCT C m) (hX : XRep n aX x m) (v : ℕ) (hv : v < 2 * n)
    (hcorr : Alg.correction C s x = some (vtx n v hv)) (k : ℕ) (hk : k < 2 * n) :
    gradCorr m aC aCT aX n v (Alg.degreeQ C x (vtx n v hv) : ℝ) k =
      (Alg.gradientQ C s x (vtx n k hk) : ℝ) := by
  unfold Alg.gradientQ
  rw [hcorr]
  simp only
  by_cases hkv : k = v
  · subst hkv; simp [gradCorr]
  · have hne : vtx n k hk ≠ vtx n v hv := fun h => hkv (vtx_inj h)
    rw [if_neg hne]
    unfold gradCorr
    rw [if_neg hkv]
    set dv := Alg.degreeQ C x (vtx n v hv)
    split_ifs with hkn
    · -- row vertex `k`
      unfold rowPart
      by_cases hvn : v < n
      · rw [Finset.sum_eq_zero fun j hj => by
          simp only [Finset.mem_range] at hj; simp only [bVal]; rw [if_neg (by omega)]; ring]
        have h1 : vtx n v hv = Sum.inl ⟨v, hvn⟩ := by simp [vtx, hvn]
        have h2 : vtx n k hk = Sum.inl ⟨k, hkn⟩ := by simp [vtx, hkn]
        rw [h1, h2]; simp [Alg.pairWeight]
      · rw [Finset.sum_eq_single_of_mem (v - n) (by simp; omega) fun j hj hjv => by
          simp only [bVal]; rw [if_neg (by omega)]; ring]
        have h1 : vtx n v hv = Sum.inr ⟨v - n, by omega⟩ := by simp [vtx, hvn]
        have h2 : vtx n k hk = Sum.inl ⟨k, hkn⟩ := by simp [vtx, hkn]
        simp only [bVal, show n + (v - n) = v by omega, if_true]
        have hc := (hC ⟨k, hkn⟩ ⟨v - n, by omega⟩).1
        have hxk := hX.row ⟨k, hkn⟩
        simp only at hc hxk
        rw [h1, h2, hc, zero_add, hxk]
        have := hX.col ⟨v - n, by omega⟩
        simp only [show n + (v - n) = v by omega] at this
        rw [this]; simp only [Alg.pairWeight]; push_cast; ring
    · -- column vertex `k`
      unfold rowPart
      by_cases hvn : v < n
      · rw [Finset.sum_eq_single_of_mem v (by simp; omega) fun j hj hjv => by
          simp only [bVal]; rw [if_neg (by omega)]; ring]
        have h1 : vtx n v hv = Sum.inl ⟨v, hvn⟩ := by simp [vtx, hvn]
        have h2 : vtx n k hk = Sum.inr ⟨k - n, by omega⟩ := by simp [vtx, hkn]
        simp only [bVal, zero_add, if_true]
        have hc := (hC ⟨v, hvn⟩ ⟨k - n, by omega⟩).2
        have hxv := hX.row ⟨v, hvn⟩
        simp only at hc hxv
        rw [h1, h2, hc, hxv]
        have := hX.col ⟨k - n, by omega⟩
        simp only at this
        rw [this]; simp only [Alg.pairWeight]; push_cast; ring
      · rw [Finset.sum_eq_zero fun j hj => by
          simp only [Finset.mem_range] at hj; simp only [bVal]; rw [if_neg (by omega)]; ring]
        have h1 : vtx n v hv = Sum.inr ⟨v - n, by omega⟩ := by simp [vtx, hvn]
        have h2 : vtx n k hk = Sum.inr ⟨k - n, by omega⟩ := by simp [vtx, hkn]
        rw [h1, h2]; simp [Alg.pairWeight]

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_update =====
section

/-!
RAMOPT: the rounding + multiplicative-update pass of one round of `optimize`:
for every vertex index `z < N` (`N = 2n`), in place,
`X[z] := min hi (max lo (X[z] * (1 - h * (⌊G[z] * P2⌋ / P2))))`.
Registers: 209 = `P2 = 2^gradPrec`, 210 = `h = 1/2^stepExp`, 211 = `hi = 2^(2 boxInt)`,
212 = `lo = 1/2^(2 boxInt)`. Pointers: 201 = `N`, 220 walks `X`, 221 walks `G`, counter 222.
Scratch registers 236–243 and 290–297.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

noncomputable section

def updBody : Stmt :=
  seqs [ops [.load 236 221, .mul 237 236 209], floorInt 237 238 290,
    ops [.div 239 238 209, .mul 239 210 239, .const 240 1, .sub 239 240 239, .load 241 220,
      .mul 241 241 239, .sub 242 212 241],
    selProg 242 241 243 212, ops [.sub 242 241 211], selProg 242 241 243 211]

def updPass : Stmt := mapLoop 222 201 [220, 221] 220 241 updBody

/-- Scratch registers of the update pass. -/
def UpdRegs (r : ℕ) : Prop := (236 ≤ r ∧ r ≤ 243) ∨ (290 ≤ r ∧ r ≤ 297)

/-- Real value written by the update pass. -/
def updF (P2 h hi lo xv g : ℝ) : ℝ :=
  min hi (max lo (xv * (1 - h * (((⌊g * P2⌋ : ℤ) : ℝ) / P2))))

/-- Values written by one iteration of the update pass. -/
def updList (P2 h hi lo xv g : ℝ) : List ℝ :=
  let gr := ((⌊g * P2⌋ : ℤ) : ℝ) / P2
  let q := xv * (1 - h * gr)
  [g, g * P2, gr, h * gr, 1, 1 - h * gr, xv, q, lo - q, 0, lo, hi, max lo q, max lo q - hi,
    updF P2 h hi lo xv g]

def UpdVals (P2 h hi lo xv g : ℝ) : Set ℝ :=
  FloorIntVals (g * P2) ∪ {v | v ∈ updList P2 h hi lo xv g}

/-- Per-iteration cost bound, given `|g * P2| ≤ GB`. -/
def updCB (GB : ℝ) : ℕ := 15 * Nat.size ⌊GB⌋₊ + 50

theorem updBody_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {P2 h hi lo xv g GB : ℝ}
    (hP2 : P2 ≠ 0) (hg : |g * P2| ≤ GB) (hR : ∀ v ∈ UpdVals P2 h hi lo xv g, okR v) (σ1 : St)
    (hσ1 : RegBound okR okP σ1) (h209 : σ1.regs 209 = P2) (h210 : σ1.regs 210 = h)
    (h211 : σ1.regs 211 = hi) (h212 : σ1.regs 212 = lo) (hx : σ1.mem (σ1.ptrs 220) = xv)
    (hgm : σ1.mem (σ1.ptrs 221) = g) :
    Triple (RegBound okR okP) updBody (· = σ1)
      (fun σ => RegBound okR okP σ ∧ Fr σ1 σ UpdRegs ∧ σ.regs 241 = updF P2 h hi lo xv g)
      (updCB GB) := by
  have hRl : ∀ v ∈ updList P2 h hi lo xv g, okR v := fun v hv => hR v (Or.inr hv)
  have hRf : ∀ v ∈ FloorIntVals (g * P2), okR v := fun v hv => hR v (Or.inl hv)
  set gr := ((⌊g * P2⌋ : ℤ) : ℝ) / P2 with hgr
  set q := xv * (1 - h * gr) with hq
  let S := Stg okR okP σ1 UpdRegs
  let L0 : List (ℕ × ℝ) := [(209, P2), (210, h), (211, hi), (212, lo)]
  let L1 : List (ℕ × ℝ) := (237, g * P2) :: L0
  let L2 : List (ℕ × ℝ) := (238, ((⌊g * P2⌋ : ℤ) : ℝ)) :: L0
  let L3 : List (ℕ × ℝ) := (241, q) :: (242, lo - q) :: L0
  let L4 : List (ℕ × ℝ) := (241, max lo q) :: L0
  let L5 : List (ℕ × ℝ) := (241, max lo q) :: (242, max lo q - hi) :: L0
  let L6 : List (ℕ × ℝ) := [(241, updF P2 h hi lo xv g)]
  have t1 : Triple (RegBound okR okP) (ops [.load 236 221, .mul 237 236 209]) (S L0) (S L1) 2 := by
    refine stage_ops _ _ _ (by simp [RegWrite, UpdRegs]) fun x ⟨_, hf, hl⟩ => ?_
    simp only [L0, L1, Live_cons, Live_nil, and_true] at hl ⊢
    obtain ⟨h0, h1, h2, h3⟩ := hl
    have hg' : x.mem (x.ptrs 221) = g := by rw [hf.1, hf.2.1]; exact hgm
    constructor
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hg', h0]
      exact hRl _ (by simp [updList])
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hg', h0, h1, h2, h3]
  have t2 : Triple (RegBound okR okP) (floorInt 237 238 290) (S L1) (S L2)
      (15 * Nat.size ⌊|g * P2|⌋₊ + 30) := by
    refine stage_call _ L1 L2 _ _ _ (fun σ' h' => floorInt_spec (by omega) (by omega) (by omega)
      hRf σ' h'.1 h'.2.2.1) (fun r hr => by simp only [UpdRegs]; omega)
      (fun σ' σ hl hf hpost => ?_)
    have := Live.of_fr hl hf (List.forall_iff_forall_mem.1 (by simp only [L1, L0, List.Forall]; omega))
    simp only [L1, L2, L0, Live_cons, Live_nil, and_true] at this ⊢
    exact ⟨hpost, this.2⟩
  have t3 : Triple (RegBound okR okP) (ops [.div 239 238 209, .mul 239 210 239, .const 240 1,
      .sub 239 240 239, .load 241 220, .mul 241 241 239, .sub 242 212 241]) (S L2) (S L3) 7 := by
    refine stage_ops _ _ _ (by simp [RegWrite, UpdRegs]) fun x ⟨_, hf, hl⟩ => ?_
    simp only [L3, L2, L0, Live_cons, Live_nil, and_true] at hl ⊢
    obtain ⟨h8, h0, h1, h2, h3⟩ := hl
    have hx' : x.mem (x.ptrs 220) = xv := by rw [hf.1, hf.2.1]; exact hx
    constructor
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hx', h8, h0, h1, h3]
      refine ⟨⟨hRl _ (by simp [updList, hgr]), hP2⟩, hRl _ (by simp [updList, hgr]),
        hRl _ (by simp [updList]), hRl _ (by simp [updList, hgr]), hRl _ (by simp [updList, hgr, hq]),
        hRl _ (by simp [updList, hgr, hq])⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hx', h8, h0, h1, h2, h3]
      exact ⟨by rw [hq, hgr], by rw [hq, hgr]⟩
  have t4 : Triple (RegBound okR okP) (selProg 242 241 243 212) (S L3) (S L4) 4 := by
    refine stage_sel _ _ _ _ _ _ (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      (fun x ⟨_, _, hl⟩ hd => ?_) (fun x ⟨_, _, hl⟩ hd => ?_)
    · simp only [L3, L4, L0, Live_cons, Live_nil, and_true] at hl ⊢
      obtain ⟨h1, h2, h3⟩ := hl
      rw [h2] at hd
      exact ⟨by rw [h1, max_eq_right (by linarith)], h3⟩
    · simp only [L3, L4, L0, Live_cons, Live_nil, and_true] at hl ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl
      rw [h2] at hd
      constructor
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h6, zero_add]
        exact ⟨hRl _ (by simp [updList]), hRl _ (by simp [updList])⟩
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h3, h4, h5, h6, zero_add]
        exact (max_eq_left (by linarith)).symm
  have t5 : Triple (RegBound okR okP) (ops [.sub 242 241 211]) (S L4) (S L5) 1 := by
    refine stage_ops _ _ _ (by simp [RegWrite, UpdRegs]) fun x ⟨_, hf, hl⟩ => ?_
    simp only [L4, L5, L0, Live_cons, Live_nil, and_true] at hl ⊢
    obtain ⟨h1, h3, h4, h5, h6⟩ := hl
    constructor
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1, h5]
      exact hRl _ (by simp [updList, hq, hgr])
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1, h3, h4, h5, h6]
  have t6 : Triple (RegBound okR okP) (selProg 242 241 243 211) (S L5) (S L6) 4 := by
    have hu : updF P2 h hi lo xv g = min hi (max lo q) := rfl
    refine stage_sel _ _ _ _ _ _ (Or.inl ⟨by omega, by omega⟩) (Or.inl ⟨by omega, by omega⟩)
      (fun x ⟨_, _, hl⟩ hd => ?_) (fun x ⟨_, _, hl⟩ hd => ?_)
    · simp only [L5, L6, L0, Live_cons, Live_nil, and_true] at hl ⊢
      obtain ⟨h1, h2, h3⟩ := hl
      rw [h2] at hd
      rw [h1, hu, min_eq_right (by linarith)]
    · simp only [L5, L6, L0, Live_cons, Live_nil, and_true] at hl ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl
      rw [h2] at hd
      constructor
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h5, zero_add]
        exact ⟨hRl _ (by simp [updList]), hRl _ (by simp [updList])⟩
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h5, zero_add]
        rw [hu, min_eq_left (by linarith)]
  have hc : 15 * Nat.size ⌊|g * P2|⌋₊ ≤ 15 * Nat.size ⌊GB⌋₊ :=
    Nat.mul_le_mul_left _ (Nat.size_le_size (Nat.floor_le_floor hg))
  refine (t1.seqs_cons (t2.seqs_cons (t3.seqs_cons (t4.seqs_cons (t5.seqs_cons (t6.seqs_cons
    (Triple.seqs_nil fun x h => h.1))))))).conseq (fun x hx => ?_) (fun x hx => ?_)
    (by unfold updCB; omega)
  · subst hx
    exact stg_init _ _ hσ1 (by simp [L0, h209, h210, h211, h212])
  · obtain ⟨hb, hf, hl⟩ := hx
    simp only [L6, Live_cons, Live_nil, and_true] at hl
    exact ⟨hb, hf, hl⟩

/-- The update pass maps `X[z] ↦ updF … X[z] G[z]` for all `z < N`, in place. -/
theorem updPass_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {aX aG N : ℕ} {P2 h hi lo GB : ℝ}
    (hX : aX < 64) (hG : aG < 64) (hXG : aX ≠ aG) (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hP2 : P2 ≠ 0) (h209 : σ0.regs 209 = P2) (h210 : σ0.regs 210 = h)
    (h211 : σ0.regs 211 = hi) (h212 : σ0.regs 212 = lo) (hN : σ0.ptrs 201 = N)
    (hp220 : σ0.ptrs 220 = addr aX 0) (hp221 : σ0.ptrs 221 = addr aG 0)
    (hPc : ∀ j : ℕ, j ≤ N → okP j)
    (hPq : ∀ q ∈ [220, 221], ∀ j : ℕ, j ≤ 64 * N → okP (σ0.ptrs q - j))
    (hgb : ∀ z < N, |σ0.mem (addr aG z) * P2| ≤ GB)
    (hR : ∀ z < N, ∀ v ∈ UpdVals P2 h hi lo (σ0.mem (addr aX z)) (σ0.mem (addr aG z)), okR v) :
    Triple (RegBound okR okP) updPass (· = σ0)
      (MapInv okR okP σ0 222 [220, 221] aX 0
        (fun z => updF P2 h hi lo (σ0.mem (addr aX z)) (σ0.mem (addr aG z))) UpdRegs N)
      (N * (updCB GB + 64 * 2 + 4) + 2) := by
  refine (mapLoop_spec (cb := updCB GB) σ0 (by simp) (by simp) (by simp) (by simp) (by omega)
    (Or.inl ⟨by omega, by omega⟩) hσ0 hN hp220 hPc hPq (fun z hz σ1 hσ1 => ?_)).conseq
    (fun _ h => h) (fun _ h => h) le_rfl
  obtain ⟨hb, hreg, _, hq, _, hmem⟩ := hσ1
  have hr : ∀ r, ¬ UpdRegs r → σ1.regs r = σ0.regs r := hreg
  refine updBody_spec hP2 (hgb z hz) (hR z hz) σ1 hb
    (by rw [hr 209 (by simp [UpdRegs]), h209]) (by rw [hr 210 (by simp [UpdRegs]), h210])
    (by rw [hr 211 (by simp [UpdRegs]), h211]) (by rw [hr 212 (by simp [UpdRegs]), h212]) ?_ ?_
  · rw [hq 220 (by simp), hp220, addr_add, hmem, zero_add]
    exact updMany_of_not fun z' hz' => addr_ne_of_ne_i (by omega)
  · rw [hq 221 (by simp), hp221, addr_add, hmem, zero_add]
    exact updMany_other_array hX hG hXG.symm

/-- Real form of the clipped multiplicative update of `optStep`. -/
theorem updF_cast (R P E : ℕ) (x g : ℚ) :
    updF ((2 : ℝ) ^ P) (1 / (2 : ℝ) ^ E) ((2 : ℝ) ^ (2 * R)) (1 / (2 : ℝ) ^ (2 * R)) (x : ℝ) (g : ℝ) =
      ((Alg.clipX R (x * (1 - 1 / 2 ^ E * Alg.roundDown g P)) : ℚ) : ℝ) := by
  unfold updF Alg.clipX Alg.roundDown
  have : ⌊(g : ℝ) * 2 ^ P⌋ = ⌊g * 2 ^ P⌋ := by
    rw [← Rat.floor_cast (α := ℝ)]; push_cast; rfl
  push_cast [this]
  rfl

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_scan =====
section

/-!
RAMOPT: the correction scan. Over `v < N` (pointer 201 = `N`, counter 222, walk 223 over the
degree array `D`), find the first `v` with `c < D v` (`c` = register 224). Result: register 219
(`F` = 0 / 1), pointer 225 (= `v`), register 221 (= `D v`). Scratch registers 244–246.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

noncomputable section

def scanBody : Stmt :=
  seqs [ops [.load 244 223, .sub 245 244 224],
    ifle 219 (ifle 245 skip (ops [.const 219 1, .const 246 0, .add 221 246 244, .pcopy 225 222]))
      skip]

def scanProg : Stmt := seqs [ops [.const 219 0], forLoop 222 201 [223] scanBody]

def ScanRegs (r : ℕ) : Prop := r = 219 ∨ r = 221 ∨ r = 244 ∨ r = 245 ∨ r = 246

/-- Result of the scan before iteration `z`. -/
def ScanRes (D : ℕ → ℝ) (c : ℝ) (z : ℕ) (x : St) : Prop :=
  (x.regs 219 = 0 ∧ ∀ v < z, ¬ c < D v) ∨
  (x.regs 219 = 1 ∧ ∃ v < z, x.ptrs 225 = v ∧ x.regs 221 = D v ∧ c < D v ∧ ∀ v' < v, ¬ c < D v')

def ScanInv (okR : ℝ → Prop) (okP : ℤ → Prop) (σ0 : St) (D : ℕ → ℝ) (c : ℝ) (z : ℕ) (x : St) :
    Prop :=
  RegBound okR okP x ∧ (∀ r, ¬ ScanRegs r → x.regs r = σ0.regs r) ∧
  (∀ q, q ≠ 222 → q ≠ 223 → q ≠ 225 → x.ptrs q = σ0.ptrs q) ∧ x.mem = σ0.mem ∧ ScanRes D c z x

theorem scanProg_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {aD N : ℕ} (σ0 : St)
    (hσ0 : RegBound okR okP σ0) (hN : σ0.ptrs 201 = N) (hp223 : σ0.ptrs 223 = addr aD 0)
    (hPc : ∀ j : ℕ, j ≤ N → okP j) (hPq : ∀ j : ℕ, j ≤ 64 * N → okP (addr aD 0 - j))
    (hR0 : okR 0) (hR1 : okR 1)
    (hR : ∀ v < N, okR (σ0.mem (addr aD v)) ∧ okR (σ0.mem (addr aD v) - σ0.regs 224)) :
    Triple (RegBound okR okP) scanProg (· = σ0)
      (fun x => ScanInv okR okP σ0 (fun v => σ0.mem (addr aD v)) (σ0.regs 224) N x)
      (1 + (N * (10 + 64 * 1 + 3) + 2 + 0)) := by
  set D : ℕ → ℝ := fun v => σ0.mem (addr aD v) with hD
  set c := σ0.regs 224 with hc
  let Inv := ScanInv okR okP σ0 D c
  -- initialisation
  set y0 : St := ⟨update σ0.regs 219 0, σ0.ptrs, σ0.mem⟩ with hy0
  have t0 : Triple (RegBound okR okP) (ops [.const 219 0]) (· = σ0)
      (fun x => Inv 0 x ∧ x.ptrs 201 = N ∧ ∀ q ∈ [223], x.ptrs q = addr aD 0) 1 := by
    refine Triple.ops fun σ hσ => ?_
    rw [hσ]
    have hok : OpsOK okR okP [.const 219 0] σ0 := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hR0
    refine ⟨hσ0, hok, ⟨RegBound.run_ops _ hσ0 hok, fun r hr => ?_, fun q _ _ _ => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self],
      by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], Or.inl ⟨by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], fun v hv => absurd hv (Nat.not_lt_zero _)⟩⟩, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hN],
      fun q hq => by simp at hq; subst hq; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hp223]⟩
    simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; rw [update_of_ne (by intro h; exact hr (Or.inl h))]
  have hins : ∀ z, PtrInsens okR okP 222 [223] (Inv z) := by
    intro z x y hy hr hm hp ⟨_, h1, h2, h3, h4⟩
    refine ⟨hy, fun r a => hr ▸ h1 r a, fun q a b d => ?_, hm ▸ h3, ?_⟩
    · rw [← hp q (by simp; exact b) a]; exact h2 q a b d
    · have h225 : x.ptrs 225 = y.ptrs 225 := hp 225 (by simp) (by omega)
      unfold ScanRes at h4 ⊢; rw [← hr, ← h225]; exact h4
  have hbody : ∀ z < N, Triple (RegBound okR okP) scanBody
      (fun x => Inv z x ∧ PtrAt 222 201 [223] (fun _ => addr aD 0) N z x)
      (fun x => Inv (z + 1) x ∧ PtrAt 222 201 [223] (fun _ => addr aD 0) N z x) 10 := by
    intro z hz
    have hz' := hR z hz
    let P1 : St → Prop := fun x => Inv z x ∧ PtrAt 222 201 [223] (fun _ => addr aD 0) N z x ∧
      x.regs 244 = D z ∧ x.regs 245 = D z - c
    have t1 : Triple (RegBound okR okP) (ops [.load 244 223, .sub 245 244 224])
        (fun x => Inv z x ∧ PtrAt 222 201 [223] (fun _ => addr aD 0) N z x) P1 2 := by
      refine Triple.ops fun x ⟨⟨hb, h1, h2, h3, h4⟩, hc0, hh, hq⟩ => ?_
      have h223 : x.ptrs 223 = addr aD z := by
        rw [hq 223 (by simp)]; simpa using addr_add aD 0 z
      have h224 : x.regs 224 = c := h1 224 (by simp [ScanRegs])
      have hdz : x.mem (x.ptrs 223) = D z := by rw [h223, h3]
      have hok : OpsOK okR okP [.load 244 223, .sub 245 244 224] x := by
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hdz, h224]; exact hz'.2
      refine ⟨hb, hok, ⟨RegBound.run_ops _ hb hok, fun r hr => ?_, fun q a b d => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h2 q a b d],
        by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h3], ?_⟩, ⟨by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hc0], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hh], fun q hq' => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hq q hq']⟩,
        by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hdz], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hdz, h224]⟩
      · have h244 : r ≠ 244 := fun h => hr (by simp [ScanRegs, h])
        have h245 : r ≠ 245 := fun h => hr (by simp [ScanRegs, h])
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1 r hr]
      · unfold ScanRes at h4 ⊢; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact h4
    have tTT : Triple (RegBound okR okP) skip
        (fun x => (P1 x ∧ x.regs 219 ≤ 0) ∧ x.regs 245 ≤ 0)
        (fun x => Inv (z + 1) x ∧ PtrAt 222 201 [223] (fun _ => addr aD 0) N z x) 4 := by
      refine (Triple.skip fun x h => h.1.1.1.1).conseq (fun _ h => h) (fun x hx => ?_) (by omega)
      obtain ⟨⟨⟨⟨hb, h1, h2, h3, h4⟩, hpa, h244, h245⟩, hF⟩, hd⟩ := hx
      refine ⟨⟨hb, h1, h2, h3, ?_⟩, hpa⟩
      rcases h4 with ⟨hF0, hall⟩ | ⟨hF1, _⟩
      · refine Or.inl ⟨hF0, fun v hv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
        · exact hall v hv
        · rw [h245] at hd; intro h; linarith
      · rw [hF1] at hF; norm_num at hF
    have tTF : Triple (RegBound okR okP)
        (ops [.const 219 1, .const 246 0, .add 221 246 244, .pcopy 225 222])
        (fun x => (P1 x ∧ x.regs 219 ≤ 0) ∧ ¬ x.regs 245 ≤ 0)
        (fun x => Inv (z + 1) x ∧ PtrAt 222 201 [223] (fun _ => addr aD 0) N z x) 4 := by
      refine Triple.ops fun x ⟨⟨⟨⟨hb, h1, h2, h3, h4⟩, ⟨hc0, hh, hq⟩, h244, h245⟩, hF⟩, hd⟩ => ?_
      have hok : OpsOK okR okP [.const 219 1, .const 246 0, .add 221 246 244, .pcopy 225 222] x := by
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h244, zero_add]; exact ⟨hR1, hR0, hz'.1⟩
      rw [h245] at hd
      refine ⟨hb, hok, ⟨RegBound.run_ops _ hb hok, fun r hr => ?_, fun q a b d => ?_,
        by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h3], Or.inr ⟨by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], z, Nat.lt_succ_self z, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hc0], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h244, zero_add],
          by linarith, ?_⟩⟩, ⟨by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hc0], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hh], fun q hq' => ?_⟩⟩
      · have : r ≠ 219 ∧ r ≠ 221 ∧ r ≠ 246 := by simp only [ScanRegs] at hr; omega
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1 r hr]
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h2 q a b d]
      · rcases h4 with ⟨_, hall⟩ | ⟨hF1, _⟩
        · exact hall
        · rw [hF1] at hF; norm_num at hF
      · simp at hq'; subst hq'; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hq 223 (by simp)]
    have tF : Triple (RegBound okR okP) skip (fun x => P1 x ∧ ¬ x.regs 219 ≤ 0)
        (fun x => Inv (z + 1) x ∧ PtrAt 222 201 [223] (fun _ => addr aD 0) N z x) 6 := by
      refine (Triple.skip fun x h => h.1.1.1).conseq (fun _ h => h) (fun x hx => ?_) (by omega)
      obtain ⟨⟨⟨hb, h1, h2, h3, h4⟩, hpa, _, _⟩, hF⟩ := hx
      refine ⟨⟨hb, h1, h2, h3, ?_⟩, hpa⟩
      rcases h4 with ⟨hF0, _⟩ | ⟨hF1, v, hv, h5⟩
      · rw [hF0] at hF; norm_num at hF
      · exact Or.inr ⟨hF1, v, by omega, h5⟩
    have := t1.seqs_cons ((Triple.ifle (c := 6) (Triple.ifle (c := 4) tTT tTF) tF).seqs_cons
      (Triple.seqs_nil fun x h => h.1.1))
    exact this.conseq (fun _ h => h) (fun _ h => h) (by omega)
  have tl := forLoop_spec (cb := 10) (base := fun _ => addr aD 0) (N := N) Inv (by simp) (by simp)
    (by simp) (by omega) hins (fun _ _ h => h.1) hPc (fun q _ j hj => hPq j hj) hbody
  exact t0.seqs_cons (tl.seqs_cons (Triple.seqs_nil fun x h => h.1.1)) |>.conseq (fun _ h => h)
    (fun x h => h.1) (by simp)

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_record =====
section

/-!
RAMOPT: recording step of a non-correction round. With `E` in register 251 and `x` in array
`aX` (`N` entries, pointer 201 = `N`): `P := ∏_{k<N} X[k]` (register 252), `V := E / P`
(register 253), then the best value (flag register 217, value register 218) becomes
`V` if there was none, otherwise `min best V`.
Scratch: registers 249, 252–255, pointers 222 (counter), 229 (walk).
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

noncomputable section

def recProg (aX : ℕ) : Stmt :=
  seqs [ops [.const 252 1, .pset 229 (addr aX 0)],
    forLoop 222 201 [229] (ops [.load 249 229, .mul 252 252 249]),
    ops [.div 253 251 252],
    ifle 217 (ops [.const 254 0, .add 218 254 253, .const 217 1])
      (seqs [ops [.sub 254 218 253], selProg 254 218 255 253])]

/-- Encoding of an optional best value in registers 217 (flag) and 218 (value). -/
def BestRep (b : Option ℝ) (σ : St) : Prop :=
  match b with
  | none => σ.regs 217 = 0
  | some v => σ.regs 217 = 1 ∧ σ.regs 218 = v

def RecRegs (r : ℕ) : Prop := r = 217 ∨ r = 218 ∨ r = 249 ∨ (252 ≤ r ∧ r ≤ 255)

/-- New best value. -/
def newBest (b : Option ℝ) (V : ℝ) : ℝ :=
  match b with
  | none => V
  | some b => min b V

def recCost (N : ℕ) : ℕ := 2 + (N * (2 + 64 * 1 + 3) + 2) + 1 + 9

theorem recProg_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {aX N PB : ℕ} {E : ℝ} {b : Option ℝ}
    (hX : aX < 64) (σ0 : St) (hσ0 : RegBound okR okP σ0) (hN : σ0.ptrs 201 = N)
    (hE : σ0.regs 251 = E) (hb : BestRep b σ0)
    (hprod : ∏ k ∈ Finset.range N, σ0.mem (addr aX k) ≠ 0)
    (hPB : 64 * N + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hRp : ∀ z ≤ N, okR (∏ k ∈ Finset.range z, σ0.mem (addr aX k)))
    (hR : ∀ v ∈ [0, 1, E / ∏ k ∈ Finset.range N, σ0.mem (addr aX k),
      b.getD 0 - E / ∏ k ∈ Finset.range N, σ0.mem (addr aX k)],
      okR v) :
    Triple (RegBound okR okP) (recProg aX) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ RecRegs r → σ.regs r = σ0.regs r) ∧
        (∀ q, q ≠ 222 → q ≠ 229 → σ.ptrs q = σ0.ptrs q) ∧ σ.mem = σ0.mem ∧
        BestRep (some (newBest b (E / ∏ k ∈ Finset.range N, σ0.mem (addr aX k)))) σ)
      (recCost N) := by
  set Pr := ∏ k ∈ Finset.range N, σ0.mem (addr aX k) with hPr
  set V := E / Pr with hV
  have hPa : okP (addr aX 0) := hP _ (by unfold addr; omega) (by unfold addr; omega)
  have hR0 : okR 0 := hR 0 (by simp)
  have hR1 : okR 1 := hR 1 (by simp)
  have hRV : okR V := hR V (by simp)
  -- common frame
  let Fm : St → Prop := fun σ => RegBound okR okP σ ∧ (∀ r, ¬ RecRegs r → σ.regs r = σ0.regs r) ∧
    (∀ q, q ≠ 222 → q ≠ 229 → σ.ptrs q = σ0.ptrs q) ∧ σ.mem = σ0.mem ∧ BestRep b σ
  have hBest : ∀ σ, (∀ r, ¬ RecRegs r → σ.regs r = σ0.regs r) → σ.regs 217 = σ0.regs 217 →
      σ.regs 218 = σ0.regs 218 → BestRep b σ := fun σ _ h7 h8 => by
    cases b with
    | none => simp only [BestRep] at hb ⊢; rw [h7, hb]
    | some v => simp only [BestRep] at hb ⊢; rw [h7, h8]; exact hb
  -- stage 1
  set y1 : St := ⟨update σ0.regs 252 1, update σ0.ptrs 229 (addr aX 0), σ0.mem⟩ with hy1
  have t1 : Triple (RegBound okR okP) (ops [.const 252 1, .pset 229 (addr aX 0)]) (· = σ0)
      (fun σ => Fm σ ∧ σ.regs 252 = ∏ k ∈ Finset.range 0, σ0.mem (addr aX k) ∧ σ.ptrs 201 = N ∧
        ∀ q ∈ [229], σ.ptrs q = addr aX 0) 2 := by
    refine Triple.ops fun σ hσ => ?_
    rw [hσ]
    have hok : OpsOK okR okP [.const 252 1, .pset 229 (addr aX 0)] σ0 := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact ⟨hR1, hPa⟩
    refine ⟨hσ0, hok, ⟨RegBound.run_ops _ hσ0 hok, fun r hr => ?_, fun q h1 h2 => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self],
      by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], hBest _ (fun r hr => ?_) (by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]) (by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self])⟩, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; simp, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hN], fun q hq => ?_⟩
    · have : r ≠ 252 := fun h => hr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]
    · have : r ≠ 252 := fun h => hr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]
    · simp at hq; subst hq; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]
  -- stage 2: product loop
  let Inv : ℕ → St → Prop := fun z σ => Fm σ ∧ σ.regs 252 = ∏ k ∈ Finset.range z, σ0.mem (addr aX k)
  have t2 : Triple (RegBound okR okP) (forLoop 222 201 [229] (ops [.load 249 229, .mul 252 252 249]))
      (fun σ => Inv 0 σ ∧ σ.ptrs 201 = N ∧ ∀ q ∈ [229], σ.ptrs q = addr aX 0)
      (fun σ => Inv N σ ∧ PtrAt 222 201 [229] (fun _ => addr aX 0) N N σ)
      (N * (2 + 64 * 1 + 3) + 2) := by
    refine forLoop_spec (cb := 2) (base := fun _ => addr aX 0) Inv (by simp) (by simp) (by simp)
      (by omega) (fun z x y hy hr hm hp ⟨⟨_, h1, h2, h3, h4⟩, h5⟩ => ?_) (fun _ _ h => h.1.1)
      (fun j hj => hP j (by omega) (by omega))
      (fun q _ j hj => hP _ (by unfold addr; omega) (by unfold addr; omega)) (fun z hz => ?_)
    · refine ⟨⟨hy, fun r a => hr ▸ h1 r a, fun q a c => ?_, hm ▸ h3, ?_⟩, hr ▸ h5⟩
      · rw [← hp q (by simp; exact c) a]; exact h2 q a c
      · cases b with
        | none => simp only [BestRep] at h4 ⊢; rw [← hr]; exact h4
        | some v => simp only [BestRep] at h4 ⊢; rw [← hr]; exact h4
    · refine Triple.ops fun σ ⟨⟨⟨hb1, h1, h2, h3, h4⟩, h5⟩, hc, hh, hq⟩ => ?_
      have h229 : σ.ptrs 229 = addr aX z := by
        rw [hq 229 (by simp)]; simpa using addr_add aX 0 z
      have hld : σ.mem (σ.ptrs 229) = σ0.mem (addr aX z) := by rw [h229, h3]
      have hok : OpsOK okR okP [.load 249 229, .mul 252 252 249] σ := by
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hld, h5]; rw [← Finset.prod_range_succ]; exact hRp (z + 1) (by omega)
      refine ⟨hb1, hok, ⟨⟨RegBound.run_ops _ hb1 hok, fun r hr => ?_, fun q a c => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h2 q a c],
        by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h3], ?_⟩, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hld, h5]; rw [Finset.prod_range_succ]⟩, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hc], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hh],
        fun q hq' => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hq q hq']⟩
      · have : r ≠ 249 ∧ r ≠ 252 := ⟨fun h => hr (by simp [RecRegs, h]),
          fun h => hr (by simp [RecRegs, h])⟩
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1 r hr]
      · have e7 : σ.regs 217 = σ0.regs 217 ∨ True := Or.inr trivial
        cases b with
        | none => simp only [BestRep] at h4 ⊢; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h4]
        | some v => simp only [BestRep] at h4 ⊢; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h4]
  -- stage 3
  have t3 : Triple (RegBound okR okP) (ops [.div 253 251 252])
      (fun σ => Inv N σ ∧ PtrAt 222 201 [229] (fun _ => addr aX 0) N N σ)
      (fun σ => Fm σ ∧ σ.regs 253 = V) 1 := by
    refine Triple.ops fun σ ⟨⟨⟨hb1, h1, h2, h3, h4⟩, h5⟩, _⟩ => ?_
    have h251 : σ.regs 251 = E := by rw [h1 251 (by simp [RecRegs])]; exact hE
    have hok : OpsOK okR okP [.div 253 251 252] σ := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h251, h5]; exact ⟨hRV, hprod⟩
    refine ⟨hb1, hok, ⟨RegBound.run_ops _ hb1 hok, fun r hr => ?_, fun q a c => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h2 q a c],
      by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h3], ?_⟩, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h251, h5]; rfl⟩
    · have : r ≠ 253 := fun h => hr (by simp [RecRegs, h])
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1 r hr]
    · cases b with
      | none => simp only [BestRep] at h4 ⊢; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h4]
      | some v => simp only [BestRep] at h4 ⊢; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h4]
  let Q : St → Prop := fun σ => RegBound okR okP σ ∧ (∀ r, ¬ RecRegs r → σ.regs r = σ0.regs r) ∧
    (∀ q, q ≠ 222 → q ≠ 229 → σ.ptrs q = σ0.ptrs q) ∧ σ.mem = σ0.mem ∧
    BestRep (some (newBest b V)) σ
  have tT : Triple (RegBound okR okP) (ops [.const 254 0, .add 218 254 253, .const 217 1])
      (fun σ => (Fm σ ∧ σ.regs 253 = V) ∧ σ.regs 217 ≤ 0) Q 3 := by
    refine Triple.ops fun σ ⟨⟨⟨hb1, h1, h2, h3, h4⟩, h5⟩, h7⟩ => ?_
    have hok : OpsOK okR okP [.const 254 0, .add 218 254 253, .const 217 1] σ := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h5, zero_add]; exact ⟨hR0, hRV, hR1⟩
    cases b with
    | none =>
      refine ⟨hb1, hok, RegBound.run_ops _ hb1 hok, fun r hr => ?_, fun q a c => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h2 q a c],
        by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h3], by simp only [BestRep, newBest]; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h5, zero_add]⟩
      have : r ≠ 254 ∧ r ≠ 218 ∧ r ≠ 217 := by simp only [RecRegs] at hr; omega
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1 r hr]
    | some v => simp only [BestRep] at h4; rw [h4.1] at h7; norm_num at h7
  have tF : Triple (RegBound okR okP) (seqs [ops [.sub 254 218 253], selProg 254 218 255 253])
      (fun σ => (Fm σ ∧ σ.regs 253 = V) ∧ ¬ σ.regs 217 ≤ 0) Q 5 := by
    cases b with
    | none =>
      intro σ hσ
      obtain ⟨⟨⟨_, _, _, _, h4⟩, _⟩, h7⟩ := hσ
      simp only [BestRep] at h4; rw [h4] at h7; norm_num at h7
    | some v =>
      let P1 : St → Prop := fun σ => (Fm σ ∧ σ.regs 253 = V) ∧ σ.regs 254 = v - V
      have ta : Triple (RegBound okR okP) (ops [.sub 254 218 253])
          (fun σ => (Fm σ ∧ σ.regs 253 = V) ∧ ¬ σ.regs 217 ≤ 0) P1 1 := by
        refine Triple.ops fun σ ⟨⟨⟨hb1, h1, h2, h3, h4⟩, h5⟩, _⟩ => ?_
        simp only [BestRep] at h4
        have hok : OpsOK okR okP [.sub 254 218 253] σ := by
          simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h4.2, h5]; exact hR _ (by simp [hV])
        refine ⟨hb1, hok, ⟨⟨RegBound.run_ops _ hb1 hok, fun r hr => ?_, fun q a c => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h2 q a c],
          by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h3], by simp only [BestRep]; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h4.1, h4.2]⟩, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h5]⟩, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h4.2, h5]⟩
        have : r ≠ 254 := fun h => hr (by simp [RecRegs, h])
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1 r hr]
      have tb : Triple (RegBound okR okP) (selProg 254 218 255 253) P1 Q 4 := by
        refine Triple.ifle (c := 2) ?_ ?_
        · refine (Triple.skip fun σ h => h.1.1.1.1).conseq (fun _ h => h) (fun σ hσ => ?_) (by omega)
          obtain ⟨⟨⟨⟨hb1, h1, h2, h3, h4⟩, h5⟩, h6⟩, hd⟩ := hσ
          simp only [BestRep] at h4
          refine ⟨hb1, h1, h2, h3, h4.1, ?_⟩
          rw [h6] at hd; simp only [newBest]; rw [h4.2, min_eq_left (by linarith)]
        · refine Triple.ops fun σ ⟨⟨⟨⟨hb1, h1, h2, h3, h4⟩, h5⟩, h6⟩, hd⟩ => ?_
          simp only [BestRep] at h4
          have hok : OpsOK okR okP [.const 255 0, .add 218 255 253] σ := by
            simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h5, zero_add]; exact ⟨hR0, hRV⟩
          rw [h6] at hd
          refine ⟨hb1, hok, RegBound.run_ops _ hb1 hok, fun r hr => ?_, fun q a c => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h2 q a c],
            by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h3], ?_⟩
          · have : r ≠ 255 ∧ r ≠ 218 := by simp only [RecRegs] at hr; omega
            simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1 r hr]
          · simp only [BestRep, newBest]; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h4.1, h5, zero_add]
            exact (min_eq_right (by linarith)).symm
      exact ta.seqs_cons (tb.seqs_cons (Triple.seqs_nil fun x h => h.1)) |>.conseq (fun _ h => h)
        (fun _ h => h) le_rfl
  have t4 := Triple.ifle (r := 217) (tT.conseq (fun _ h => h) (fun _ h => h) (show 3 ≤ 5 by omega)) tF
  have t1' := t1.conseq (fun _ h => h) (Q' := fun σ => Inv 0 σ ∧ σ.ptrs 201 = N ∧
    ∀ q ∈ [229], σ.ptrs q = addr aX 0) (fun σ ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩) le_rfl
  have tt := t1'.seqs_cons (t2.seqs_cons (t3.seqs_cons (t4.seqs_cons (Triple.seqs_nil fun x h => h.1))))
  exact tt.conseq (fun _ h => h) (fun _ h => h) (by unfold recCost; omega)

/-- In-place shift `G[k] := G[k] - tm` (register 225), `k < N`; pointer 230, scratch 256. -/
def tmPass (aG : ℕ) : Stmt :=
  seqs [ops [.pset 230 (addr aG 0)],
    mapLoop 222 201 [230] 230 256 (ops [.load 256 230, .sub 256 256 225])]

theorem tmPass_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {aG N PB : ℕ} {tm : ℝ}
    (hG : aG < 64) (σ0 : St) (hσ0 : RegBound okR okP σ0) (hN : σ0.ptrs 201 = N)
    (htm : σ0.regs 225 = tm)
    (hPB : 64 * N + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hR : ∀ k < N, okR (σ0.mem (addr aG k) - tm)) :
    Triple (RegBound okR okP) (tmPass aG) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ (∀ r, r ≠ 256 → σ.regs r = σ0.regs r) ∧
        (∀ q, q ≠ 222 → q ≠ 230 → σ.ptrs q = σ0.ptrs q) ∧
        σ.mem = updMany σ0.mem aG 0 (fun k => σ0.mem (addr aG k) - tm) N)
      (1 + (N * (2 + 64 * 1 + 4) + 2) + 0) := by
  have hPa : okP (addr aG 0) := hP _ (by unfold addr; omega) (by unfold addr; omega)
  set y1 : St := ⟨σ0.regs, update σ0.ptrs 230 (addr aG 0), σ0.mem⟩ with hy1
  have t1 : Triple (RegBound okR okP) (ops [.pset 230 (addr aG 0)]) (· = σ0) (· = y1) 1 := by
    refine Triple.ops fun σ hσ => ?_
    rw [hσ]
    have hok : OpsOK okR okP [.pset 230 (addr aG 0)] σ0 := by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hPa
    exact ⟨hσ0, hok, by simp [hy1, runOps]⟩
  have hy1b : RegBound okR okP y1 := hσ0.setPtr hPa
  have t2 := mapLoop_spec (okR := okR) (okP := okP) (cnt := 222) (hi := 201) (pout := 230) (rv := 256)
    (ps := [230]) (N := N) (cb := 2) (WB := fun r => r = 256)
    (body := ops [.load 256 230, .sub 256 256 225]) (kout := aG) (o := 0)
    (f := fun k => σ0.mem (addr aG k) - tm) y1 (by simp) (by simp)
    (by simp) (by simp) (by omega) rfl hy1b (by simp [hy1, hN]) (by simp [hy1])
    (fun j hj => hP j (by omega) (by omega))
    (fun q hq j hj => by
      simp at hq; subst hq; simp [hy1]; apply hP <;> unfold addr <;> omega)
    (fun z hz σ1 hσ1 => ?_)
  · refine (t1.seqs_cons (t2.seqs_cons (Triple.seqs_nil fun x h => h.1))).conseq (fun _ h => h)
      (fun σ hσ => ?_) le_rfl
    obtain ⟨hb, hr, _, hq, ho, hm⟩ := hσ
    refine ⟨hb, fun r hr' => hr r hr', fun q h1 h2 => ?_, hm⟩
    rw [ho q (by simp; omega) h1]; simp [hy1, h2]
  · obtain ⟨hb, hr, hc, hq, ho, hm⟩ := hσ1
    have h230 : σ1.ptrs 230 = addr aG z := by
      rw [hq 230 (by simp)]; simpa [hy1] using addr_add aG 0 z
    have hgz : σ1.mem (σ1.ptrs 230) = σ0.mem (addr aG z) := by
      rw [h230, hm]; simp only [hy1]
      have := updMany_of_not (m := σ0.mem) (k := aG) (o := 0)
        (f := fun k => σ0.mem (addr aG k) - tm) (z := z)
        (a := addr aG z) (fun z' _ => addr_ne_of_ne_i (by omega))
      simpa using this
    have h225 : σ1.regs 225 = tm := by rw [hr 225 (by omega)]; exact htm
    refine Triple.ops fun σ hσ => ?_
    rw [hσ]
    have hok : OpsOK okR okP [.load 256 230, .sub 256 256 225] σ1 := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hgz, h225]; exact hR z hz
    refine ⟨hb, hok, RegBound.run_ops _ hb hok, Fr.run_ops _ (by simp [RegWrite])
      (Fr.refl σ1 _), by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hgz, h225]⟩

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_round =====
section

/-!
RAMOPT: one round of `optimize`. Fixed array layout: `C` in array 0 (row-major), `Cᵀ` in
array 1, `x` in array 2 (rows then columns), degrees in array 3, gradient in array 4, mask in
array 5. Constant registers: 209 = `2^gradPrec`, 210 = `1/2^stepExp`, 211 = `2^(2 boxInt)`,
212 = `1/2^(2 boxInt)`, 224 = `3K/8`, 225 = `targetMarginal s`; best value in 217/218.
Pointers 200 = `n`, 201 = `2n`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main

noncomputable section

variable {n : ℕ}

/-- Constant registers and pointers of the optimisation phase. -/
def ConstRep (n p s : ℕ) (σ : St) : Prop :=
  σ.regs 209 = 2 ^ Alg.gradPrec n p s ∧ σ.regs 210 = 1 / 2 ^ Alg.stepExp n p s ∧
  σ.regs 211 = 2 ^ (2 * Alg.boxInt n p s) ∧ σ.regs 212 = 1 / 2 ^ (2 * Alg.boxInt n p s) ∧
  σ.regs 224 = ((3 * degreeCutoff s / 8 : ℚ) : ℝ) ∧ σ.regs 225 = ((targetMarginal s : ℚ) : ℝ) ∧
  σ.ptrs 200 = n ∧ σ.ptrs 201 = 2 * n

/-- A state represents the optimisation state `st`. -/
def OptRep (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) (st : Alg.OptState n) (σ : St) : Prop :=
  CRep n 0 1 C σ.mem ∧ XRep n 2 st.x σ.mem ∧ BestRep (st.best.map (fun b => (b : ℝ))) σ ∧
  ConstRep n p s σ

/-- Registers a round may overwrite. -/
def RoundRegs (r : ℕ) : Prop :=
  r = 217 ∨ r = 218 ∨ r = 219 ∨ r = 221 ∨ (230 ≤ r ∧ r ≤ 297) ∨ 300 ≤ r

/-- Pointers a round may overwrite. -/
def RoundPtrs (q : ℕ) : Prop := (210 ≤ q ∧ q ≤ 216) ∨ (220 ≤ q ∧ q ≤ 230) ∨ 300 ≤ q

/-- Frame of a round. -/
def RoundFr (σ0 σ : St) : Prop :=
  (∀ r, ¬ RoundRegs r → σ.regs r = σ0.regs r) ∧ (∀ q, ¬ RoundPtrs q → σ.ptrs q = σ0.ptrs q)

theorem RoundFr.refl (σ : St) : RoundFr σ σ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem RoundFr.trans {σ0 σ1 σ2 : St} (h1 : RoundFr σ0 σ1) (h2 : RoundFr σ1 σ2) : RoundFr σ0 σ2 :=
  ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr), fun q hq => (h2.2 q hq).trans (h1.2 q hq)⟩

theorem ConstRep.of_fr {p s : ℕ} {σ0 σ : St} (h : ConstRep n p s σ0) (hf : RoundFr σ0 σ) :
    ConstRep n p s σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have e : ∀ r, 209 ≤ r → r ≤ 212 ∨ r = 224 ∨ r = 225 → σ.regs r = σ0.regs r := fun r h h' =>
    hf.1 r (by simp only [RoundRegs]; omega)
  refine ⟨by rw [e 209 (by omega) (by omega), h1], by rw [e 210 (by omega) (by omega), h2],
    by rw [e 211 (by omega) (by omega), h3], by rw [e 212 (by omega) (by omega), h4],
    by rw [e 224 (by omega) (by omega), h5], by rw [e 225 (by omega) (by omega), h6],
    by rw [hf.2 200 (by simp only [RoundPtrs]; omega), h7],
    by rw [hf.2 201 (by simp only [RoundPtrs]; omega), h8]⟩

theorem BestRep.of_fr {b : Option ℝ} {σ0 σ : St} (h : BestRep b σ0)
    (h7 : σ.regs 217 = σ0.regs 217) (h8 : σ.regs 218 = σ0.regs 218) : BestRep b σ := by
  cases b with
  | none => simp only [BestRep] at h ⊢; rw [h7, h]
  | some v => simp only [BestRep] at h ⊢; rw [h7, h8]; exact h

/-- The new `x` of `optStep` (the same in both branches). -/
theorem optStep_x (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) (st : Alg.OptState n) :
    (Alg.optStep C p s st).x = fun z => Alg.clipX (Alg.boxInt n p s)
      (st.x z * (1 - 1 / 2 ^ Alg.stepExp n p s *
        Alg.roundDown (Alg.gradientQ C s st.x z) (Alg.gradPrec n p s))) := by
  unfold Alg.optStep
  cases Alg.correction C s st.x <;> rfl

/-- After the gradient stage: gradient in array 4, best value already updated. -/
def MidRep (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) (st : Alg.OptState n) (σ : St) : Prop :=
  CRep n 0 1 C σ.mem ∧ XRep n 2 st.x σ.mem ∧
  BestRep ((Alg.optStep C p s st).best.map (fun b => (b : ℝ))) σ ∧ ConstRep n p s σ ∧
  ∀ k (hk : k < 2 * n), σ.mem (addr 4 k) = (Alg.gradientQ C s st.x (vtx n k hk) : ℝ)

/-- Update stage: pointer setup and `updPass`. -/
def stageE : Stmt := seqs [ops [.pset 220 (addr 2 0), .pset 221 (addr 4 0)], updPass]

def stageECost (n : ℕ) (GB : ℝ) : ℕ := 2 + (2 * n * (updCB GB + 64 * 2 + 4) + 2) + 0

theorem stageE_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ)
    (st : Alg.OptState n) {PB : ℕ} {GB : ℝ}
    (hPB : 64 * (2 * n) + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hgb : ∀ z, |(Alg.gradientQ C s st.x z : ℝ) * 2 ^ Alg.gradPrec n p s| ≤ GB)
    (hR : ∀ z, ∀ v ∈ UpdVals (2 ^ Alg.gradPrec n p s) (1 / 2 ^ Alg.stepExp n p s)
      (2 ^ (2 * Alg.boxInt n p s)) (1 / 2 ^ (2 * Alg.boxInt n p s)) (st.x z : ℝ)
      (Alg.gradientQ C s st.x z : ℝ), okR v)
    (σ0 : St) (hσ0 : RegBound okR okP σ0) (hM : MidRep C p s st σ0) :
    Triple (RegBound okR okP) stageE (· = σ0)
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ OptRep C p s (Alg.optStep C p s st) σ)
      (stageECost n GB) := by
  obtain ⟨hC, hX, hB, hK, hG⟩ := hM
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hK
  have hPa : ∀ k : ℕ, k < 64 → okP (addr k 0) := fun k hk => hP _ (by unfold addr; omega)
    (by unfold addr; omega)
  set y1 : St := ⟨σ0.regs, update (update σ0.ptrs 220 (addr 2 0)) 221 (addr 4 0), σ0.mem⟩ with hy1
  have t1 : Triple (RegBound okR okP) (ops [.pset 220 (addr 2 0), .pset 221 (addr 4 0)])
      (· = σ0) (· = y1) 2 := by
    refine Triple.ops fun σ hσ => ?_
    rw [hσ]
    have hok : OpsOK okR okP [.pset 220 (addr 2 0), .pset 221 (addr 4 0)] σ0 := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact ⟨hPa 2 (by omega), hPa 4 (by omega)⟩
    exact ⟨hσ0, hok, by simp [hy1, runOps]⟩
  have hy1b : RegBound okR okP y1 := (hσ0.setPtr (hPa 2 (by omega))).setPtr (hPa 4 (by omega))
  have t2 := updPass_spec (okR := okR) (okP := okP) (aX := 2) (aG := 4) (N := 2 * n)
    (GB := GB) (by omega) (by omega) (by omega) y1 hy1b (by positivity) k1 k2 k3 k4
    (by simp [hy1, k8]) (by simp [hy1]) (by simp [hy1])
    (fun j hj => hP j (by omega) (by omega))
    (fun q hq j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [hy1, update_self, update_of_ne (show (220 : ℕ) ≠ 221 by omega)]
        apply hP <;> unfold addr <;> push_cast <;> omega
      · simp only [hy1, update_self]
        apply hP <;> unfold addr <;> push_cast <;> omega)
    (fun z hz => by simp only [hy1]; rw [hG z hz]; exact hgb _)
    (fun z hz => by simp only [hy1]; rw [hG z hz, hX z hz]; exact hR _)
  refine (t1.seqs_cons (t2.seqs_cons (Triple.seqs_nil fun x h => h.1))).conseq (fun _ h => h)
    (fun σ hσ => ?_) le_rfl
  obtain ⟨hb, hr, _, hq, ho, hm⟩ := hσ
  have hfr : RoundFr σ0 σ := ⟨fun r hr' => hr r (by simp only [UpdRegs]; simp only [RoundRegs] at hr'; omega),
    fun q hq' => by
      have : q ∉ [220, 221] := by simp; simp only [RoundPtrs] at hq'; omega
      rw [ho q this (by simp only [RoundPtrs] at hq'; omega)]; simp only [hy1]
      rw [update_of_ne (by simp only [RoundPtrs] at hq'; omega),
        update_of_ne (by simp only [RoundPtrs] at hq'; omega)]⟩
  refine ⟨hb, hfr, ?_, ?_, ?_, ConstRep.of_fr ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ hfr⟩
  · intro i j
    rw [hm]; simp only [hy1]
    rw [updMany_other_array (by omega) (by omega) (by omega),
      updMany_other_array (by omega) (by omega) (by omega)]
    exact hC i j
  · intro k hk
    rw [hm]; simp only [hy1]
    have := updMany_addr (m := σ0.mem) (k := 2) (o := 0)
      (f := fun z => updF (2 ^ Alg.gradPrec n p s) (1 / 2 ^ Alg.stepExp n p s)
        (2 ^ (2 * Alg.boxInt n p s)) (1 / 2 ^ (2 * Alg.boxInt n p s)) (σ0.mem (addr 2 z))
        (σ0.mem (addr 4 z))) hk
    rw [zero_add] at this
    rw [this, hX k hk, hG k hk, updF_cast, optStep_x]
  · exact BestRep.of_fr hB (hr 217 (by simp only [UpdRegs]; omega))
      (hr 218 (by simp only [UpdRegs]; omega))

/-- Degrees and correction scan. -/
def stageABC : Stmt := seqs [degProg 0 1 2 2 3, ops [.pset 223 (addr 3 0)], scanProg]

def stageABCCost (n : ℕ) : ℕ := degCost n + 1 + (1 + (2 * n * (10 + 64 * 1 + 3) + 2 + 0)) + 0

/-- Result of the scan, in terms of `correction`. -/
def ScanOut (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (x : Vertex n → ℚ) (σ : St) : Prop :=
  (Alg.correction C s x = none ∧ σ.regs 219 = 0) ∨
  (∃ v, ∃ hv : v < 2 * n, Alg.correction C s x = some (vtx n v hv) ∧ σ.regs 219 = 1 ∧
    σ.ptrs 225 = v ∧ σ.regs 221 = (Alg.degreeQ C x (vtx n v hv) : ℝ))

theorem stageABC_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ)
    (st : Alg.OptState n) {PB : ℕ}
    (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB) (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (σ0 : St) (hσ0 : RegBound okR okP σ0) (hrep : OptRep C p s st σ0)
    (hR1 : ∀ i < n, ∀ j < n,
      okR (σ0.mem (addr 0 (i * n + j)) * σ0.mem (addr 2 (0 + i))) ∧
      okR (σ0.mem (addr 0 (i * n + j)) * σ0.mem (addr 2 (0 + i)) * σ0.mem (addr 2 (n + j))) ∧
      okR (rowPart (fun i j => σ0.mem (addr 0 (i * n + j))) (fun i => σ0.mem (addr 2 (0 + i)))
        (fun j => σ0.mem (addr 2 (n + j))) i (j + 1)))
    (hR2 : ∀ i < n, ∀ j < n,
      okR (σ0.mem (addr 1 (i * n + j)) * σ0.mem (addr 2 (n + i))) ∧
      okR (σ0.mem (addr 1 (i * n + j)) * σ0.mem (addr 2 (n + i)) * σ0.mem (addr 2 (0 + j))) ∧
      okR (rowPart (fun i j => σ0.mem (addr 1 (i * n + j))) (fun i => σ0.mem (addr 2 (n + i)))
        (fun j => σ0.mem (addr 2 (0 + j))) i (j + 1)))
    (hRd : ∀ z, okR (Alg.degreeQ C st.x z) ∧
      okR ((Alg.degreeQ C st.x z : ℝ) - ((3 * degreeCutoff s / 8 : ℚ) : ℝ)))
    (hR0 : okR 0) (hR1' : okR 1) :
    Triple (RegBound okR okP) stageABC (· = σ0)
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ OptRep C p s st σ ∧ ScanOut C s st.x σ)
      (stageABCCost n) := by
  obtain ⟨hC, hX, hB, hK⟩ := hrep
  have hK' := hK
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hK'
  set m1 := updMany (updMany σ0.mem 3 0
    (fun i => rowPart (fun i j => σ0.mem (addr 0 (i * n + j)))
      (fun i => σ0.mem (addr 2 (0 + i))) (fun j => σ0.mem (addr 2 (n + j))) i n) n) 3 n
    (fun i => rowPart (fun i j => σ0.mem (addr 1 (i * n + j)))
      (fun i => σ0.mem (addr 2 (n + i))) (fun j => σ0.mem (addr 2 (0 + j))) i n) n with hm1
  have hm1o : ∀ k i, k < 64 → k ≠ 3 → m1 (addr k i) = σ0.mem (addr k i) := fun k i hk hne => by
    rw [hm1, updMany_other_array (by omega) hk hne, updMany_other_array (by omega) hk hne]
  have hm1d : ∀ k (hk : k < 2 * n), m1 (addr 3 k) = (Alg.degreeQ C st.x (vtx n k hk) : ℝ) :=
    fun k hk => by rw [hm1, updMany_two hk]; exact deg_val hC hX k hk
  have ta := degProg_spec (okR := okR) (okP := okP) (aC := 0) (aCT := 1) (aA := 2) (aB := 2)
    (aD := 3) (n := n) (PB := PB) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) σ0 hσ0 k7 hPB hP hR1 hR2 hR0
  let QA : St → Prop := fun σ => RegBound okR okP σ ∧ (∀ r, ¬ RowFoldRegs r → σ.regs r = σ0.regs r) ∧
    (∀ q, ¬ (RowFoldPtrs q ∨ q = 215) → σ.ptrs q = σ0.ptrs q) ∧ σ.mem = m1
  let QB : St → Prop := fun σ => RegBound okR okP σ ∧
    (∀ r, ¬ RowFoldRegs r → σ.regs r = σ0.regs r) ∧
    (∀ q, ¬ RoundPtrs q → σ.ptrs q = σ0.ptrs q) ∧ σ.mem = m1 ∧ σ.ptrs 223 = addr 3 0
  have tb : Triple (RegBound okR okP) (ops [.pset 223 (addr 3 0)]) QA QB 1 := by
    refine Triple.ops fun σ ⟨hb, hr, hp, hm⟩ => ?_
    have hok : OpsOK okR okP [.pset 223 (addr 3 0)] σ := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hP _ (by unfold addr; omega) (by unfold addr; omega)
    refine ⟨hb, hok, RegBound.run_ops _ hb hok, fun r hr' => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hr r hr'], fun q hq => ?_,
      by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hm], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]⟩
    have : q ≠ 223 := by simp only [RoundPtrs] at hq; omega
    simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hp q (by simp only [RowFoldPtrs, RoundPtrs] at hq ⊢; omega)]
  have tc : Triple (RegBound okR okP) scanProg QB
      (fun σ => RegBound okR okP σ ∧ RoundFr σ0 σ ∧ OptRep C p s st σ ∧ ScanOut C s st.x σ)
      (1 + (2 * n * (10 + 64 * 1 + 3) + 2 + 0)) := by
    refine Triple.ghost (fun σ' ⟨hb, hr, hp, hm, h223⟩ => ?_) (fun _ _ _ h => h)
    have h201 : σ'.ptrs 201 = 2 * n := by
      rw [hp 201 (by simp only [RoundPtrs]; omega)]; exact_mod_cast k8
    have h224 : σ'.regs 224 = ((3 * degreeCutoff s / 8 : ℚ) : ℝ) := by
      rw [hr 224 (by simp only [RowFoldRegs]; omega)]; exact k5
    refine (scanProg_spec (aD := 3) (N := 2 * n) σ' hb h201 h223
      (fun j hj => hP j (by omega) (by omega))
      (fun j hj => hP _ (by unfold addr; omega) (by unfold addr; omega)) hR0 hR1'
      (fun v hv => by rw [hm, hm1d v hv, h224]; exact hRd _)).conseq (fun _ h => h)
      (fun σ hσ => ?_) le_rfl
    obtain ⟨hbs, hrs, hps, hms, hres⟩ := hσ
    have hfr : RoundFr σ0 σ := ⟨fun r hr' => by
        rw [hrs r (by simp only [ScanRegs]; simp only [RoundRegs] at hr'; omega),
          hr r (by simp only [RowFoldRegs]; simp only [RoundRegs] at hr'; omega)],
      fun q hq => by
        rw [hps q (by simp only [RoundPtrs] at hq; omega) (by simp only [RoundPtrs] at hq; omega)
          (by simp only [RoundPtrs] at hq; omega), hp q hq]⟩
    have hmo : ∀ k i, k < 64 → k ≠ 3 → σ.mem (addr k i) = σ0.mem (addr k i) := fun k i hk hne => by
      rw [hms, hm, hm1o k i hk hne]
    have hC' : CRep n 0 1 C σ.mem := fun i j => by
      rw [hmo 0 _ (by omega) (by omega), hmo 1 _ (by omega) (by omega)]; exact hC i j
    have hX' : XRep n 2 st.x σ.mem := fun k hk => by rw [hmo 2 _ (by omega) (by omega)]; exact hX k hk
    refine ⟨hbs, hfr, ⟨hC', hX',
      BestRep.of_fr hB (by rw [hrs 217 (by simp [ScanRegs]), hr 217 (by simp [RowFoldRegs])])
        (by rw [hrs 218 (by simp [ScanRegs]), hr 218 (by simp [RowFoldRegs])]),
      ConstRep.of_fr hK hfr⟩, ?_⟩
    have hD : ∀ v (hv : v < 2 * n), σ'.mem (addr 3 v) = (Alg.degreeQ C st.x (vtx n v hv) : ℝ) :=
      fun v hv => by rw [hm, hm1d v hv]
    rcases hres with ⟨hF, hall⟩ | ⟨hF, v, hv, h225, h221, hlt, hmin⟩
    · refine Or.inl ⟨correction_none C s st.x fun v hv => ?_, hF⟩
      have := hall v hv; dsimp only at this; rw [h224, hD v hv] at this; exact this
    · refine Or.inr ⟨v, hv, correction_some C s st.x v hv ?_ fun v' hv' => ?_, hF, h225, ?_⟩
      · dsimp only at hlt; rw [h224, hD v hv] at hlt; exact hlt
      · have := hmin v' hv'; dsimp only at this; rw [h224, hD v' (by omega)] at this; exact this
      · rw [h221]; exact hD v hv
  have tt := ta.seqs_cons (tb.seqs_cons (tc.seqs_cons (Triple.seqs_nil fun x h => h.1)))
  exact tt.conseq (fun _ h => h) (fun _ h => h) (by unfold stageABCCost; omega)

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_params =====
section

/-!
RAMOPT: runtime computation of the parameters of phase B from `n` (register 200) and `p`
(register 201): `boxInt` (203), `gradPrec` (205), `stepExp` (206), `2^stepExp` (207),
`rounds` (208), `2^gradPrec` (209), `1/2^stepExp` (210), `2^(2 boxInt)` (211),
`1/2^(2 boxInt)` (212). Scratch: registers 202, 204, 213, 214, 290–297.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function
open DetPermanentApprox.Main DetPermanentApprox.Alg

noncomputable section

theorem natCeil_ratCast (q : ℚ) : ⌈(q : ℝ)⌉₊ = ⌈q⌉₊ := by
  rw [← Int.ceil_toNat, Rat.ceil_cast, Int.ceil_toNat]

/-- The registers of the RAMOPT block. -/
def OptBlock (r : ℕ) : Prop := 200 ≤ r ∧ r < 300

/-- Real value of `boxRadius`. -/
def yBox (n p s : ℕ) : ℝ := ((boxRadius n p s : ℚ) : ℝ)

/-- First clog argument. -/
def nGrad (n p s : ℕ) : ℕ := 768 * 2 ^ s * n * boxInt n p s
/-- Second clog argument. -/
def nStep (n p s : ℕ) : ℕ := 64 * 2 ^ s * (108 * n * boxInt n p s + 32 * n)
/-- Argument of the ceiling defining `rounds`. -/
def yRounds (n p s : ℕ) : ℝ :=
  ((4 * (n : ℚ) * boxRadius n p s ^ 2 * 2 ^ stepExp n p s * (16 * 2 ^ s) : ℚ) : ℝ)

theorem gradPrec_eq (n p s : ℕ) : gradPrec n p s = Nat.clog 2 (nGrad n p s) := rfl
theorem stepExp_eq (n p s : ℕ) : stepExp n p s = Nat.clog 2 (nStep n p s) := rfl
theorem boxInt_eq (n p s : ℕ) : boxInt n p s = ⌈yBox n p s⌉₊ := by
  rw [yBox, natCeil_ratCast]; rfl
theorem rounds_eq (n p s : ℕ) : rounds n p s = ⌈yRounds n p s⌉₊ + 1 := by
  rw [yRounds, natCeil_ratCast]; rfl

theorem boxRadius_nonneg (n p s : ℕ) : 0 ≤ boxRadius n p s := by
  unfold boxRadius delta eta alpha; positivity

/-- The parameter program. -/
def paramProg (s : ℕ) : Stmt :=
  seqs [ops [.const 213 2, .mul 213 213 200, .mul 213 213 200, .add 214 200 201,
      .mul 213 213 214, .const 214 (((delta s)⁻¹ : ℚ) : ℝ), .mul 202 213 214],
    ceilNat 202 203 290,
    ops [.const 213 ((768 * 2 ^ s : ℕ) : ℝ), .mul 213 213 200, .mul 204 213 203],
    clogProg 204 205 290,
    ops [.const 213 108, .mul 213 213 200, .mul 213 213 203, .const 214 32, .mul 214 214 200,
      .add 213 213 214, .const 214 ((64 * 2 ^ s : ℕ) : ℝ), .mul 204 214 213],
    clogProg 204 206 290,
    pow2Prog 206 207 290,
    ops [.const 213 4, .mul 213 213 200, .mul 213 213 202, .mul 213 213 202, .mul 213 213 207,
      .const 214 ((16 * 2 ^ s : ℕ) : ℝ), .mul 213 213 214],
    ceilNat 213 208 290,
    ops [.const 214 1, .add 208 208 214],
    pow2Prog 205 209 290,
    ops [.div 210 214 207, .add 213 203 203],
    pow2Prog 213 211 290,
    ops [.div 212 214 211]]

/-- Explicit values written by `paramProg`. -/
def paramList (n p s : ℕ) : List ℝ :=
  [2, 2 * (n : ℝ), 2 * (n : ℝ) * n, (n : ℝ) + p, 2 * (n : ℝ) * n * (n + p),
    (((delta s)⁻¹ : ℚ) : ℝ), 2 * (n : ℝ) * n * (n + p) * (((delta s)⁻¹ : ℚ) : ℝ),
    ((768 * 2 ^ s : ℕ) : ℝ), ((768 * 2 ^ s : ℕ) : ℝ) * n, (nGrad n p s : ℝ),
    108, 108 * (n : ℝ), 108 * (n : ℝ) * (boxInt n p s), 32, 32 * (n : ℝ),
    108 * (n : ℝ) * (boxInt n p s) + 32 * n,
    ((64 * 2 ^ s : ℕ) : ℝ), (nStep n p s : ℝ),
    4, 4 * (n : ℝ), 4 * (n : ℝ) * yBox n p s, 4 * (n : ℝ) * yBox n p s * yBox n p s,
    4 * (n : ℝ) * yBox n p s * yBox n p s * ((2 ^ stepExp n p s : ℕ) : ℝ),
    ((16 * 2 ^ s : ℕ) : ℝ), yRounds n p s, 1, (rounds n p s : ℝ),
    1 / ((2 ^ stepExp n p s : ℕ) : ℝ), ((2 * boxInt n p s : ℕ) : ℝ),
    1 / ((2 ^ (2 * boxInt n p s) : ℕ) : ℝ)]

/-- Values written by `paramProg`. -/
def ParamVals (n p s : ℕ) : Set ℝ :=
  {v | v ∈ paramList n p s} ∪
  CeilVals (yBox n p s) ∪ ClogVals (nGrad n p s) ∪ ClogVals (nStep n p s) ∪
  Pow2Vals (stepExp n p s) ∪ CeilVals (yRounds n p s) ∪ Pow2Vals (gradPrec n p s) ∪
  Pow2Vals (2 * boxInt n p s)

/-- Post-condition of `paramProg`. -/
def ParamPost (n p s : ℕ) (σ : St) : Prop :=
  σ.regs 200 = n ∧ σ.regs 201 = p ∧ σ.regs 203 = boxInt n p s ∧ σ.regs 205 = gradPrec n p s ∧
    σ.regs 206 = stepExp n p s ∧ σ.regs 207 = ((2 ^ stepExp n p s : ℕ) : ℝ) ∧
    σ.regs 208 = rounds n p s ∧ σ.regs 209 = ((2 ^ gradPrec n p s : ℕ) : ℝ) ∧
    σ.regs 210 = 1 / ((2 ^ stepExp n p s : ℕ) : ℝ) ∧
    σ.regs 211 = ((2 ^ (2 * boxInt n p s) : ℕ) : ℝ) ∧
    σ.regs 212 = 1 / ((2 ^ (2 * boxInt n p s) : ℕ) : ℝ)

/-- Cost bound of `paramProg`. -/
def paramCost (n p s : ℕ) : ℕ :=
  15 * Nat.size ⌊yBox n p s⌋₊ + 15 * Nat.size ⌊yRounds n p s⌋₊ + 9 * gradPrec n p s +
    9 * stepExp n p s + 8 * boxInt n p s + 120

theorem yBox_eq (n p s : ℕ) :
    yBox n p s = 2 * n * n * (n + p) * (((delta s)⁻¹ : ℚ) : ℝ) := by
  simp only [yBox, boxRadius]; push_cast; ring

theorem yRounds_eq (n p s : ℕ) : yRounds n p s =
    4 * n * yBox n p s * yBox n p s * ((2 ^ stepExp n p s : ℕ) : ℝ) * ((16 * 2 ^ s : ℕ) : ℝ) := by
  simp only [yRounds, yBox]; push_cast; ring

theorem nGrad_cast (n p s : ℕ) :
    ((768 * 2 ^ s : ℕ) : ℝ) * n * (boxInt n p s : ℝ) = (nGrad n p s : ℝ) := by
  simp only [nGrad]; push_cast; ring

theorem nStep_cast (n p s : ℕ) : ((64 * 2 ^ s : ℕ) : ℝ) *
    (108 * (n : ℝ) * (boxInt n p s) + 32 * n) = (nStep n p s : ℝ) := by
  simp only [nStep]; push_cast; ring

theorem paramProg_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (n p s : ℕ)
    (hR : ∀ v ∈ ParamVals n p s, okR v) (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hn : σ0.regs 200 = n) (hp : σ0.regs 201 = p) :
    Triple (RegBound okR okP) (paramProg s) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ Fr σ0 σ OptBlock ∧ ParamPost n p s σ) (paramCost n p s) := by
  have hRl : ∀ v ∈ paramList n p s, okR v :=
    fun v hv => hR v (by simp only [ParamVals, Set.mem_union, Set.mem_setOf_eq]; tauto)
  have hRyB : ∀ v ∈ CeilVals (yBox n p s), okR v := fun v hv => hR v (by
    simp only [ParamVals, Set.mem_union]; tauto)
  have hRg : ∀ v ∈ ClogVals (nGrad n p s), okR v := fun v hv => hR v (by
    simp only [ParamVals, Set.mem_union]; tauto)
  have hRs : ∀ v ∈ ClogVals (nStep n p s), okR v := fun v hv => hR v (by
    simp only [ParamVals, Set.mem_union]; tauto)
  have hRps : ∀ v ∈ Pow2Vals (stepExp n p s), okR v := fun v hv => hR v (by
    simp only [ParamVals, Set.mem_union]; tauto)
  have hRyR : ∀ v ∈ CeilVals (yRounds n p s), okR v := fun v hv => hR v (by
    simp only [ParamVals, Set.mem_union]; tauto)
  have hRpg : ∀ v ∈ Pow2Vals (gradPrec n p s), okR v := fun v hv => hR v (by
    simp only [ParamVals, Set.mem_union]; tauto)
  have hRpb : ∀ v ∈ Pow2Vals (2 * boxInt n p s), okR v := fun v hv => hR v (by
    simp only [ParamVals, Set.mem_union]; tauto)
  set W := OptBlock
  have hyB0 : 0 ≤ yBox n p s := by
    unfold yBox; exact_mod_cast boxRadius_nonneg n p s
  have hyR0 : 0 ≤ yRounds n p s := by
    unfold yRounds; have := boxRadius_nonneg n p s; positivity
  have hW : ∀ r, 200 ≤ r → r < 300 → W r := fun r h1 h2 => ⟨h1, h2⟩
  have hfo : ∀ (l : List RAMInstr), (∀ i ∈ l, ∃ d, RegWrite i = some d ∧ 200 ≤ d ∧ d < 300) →
      ∀ {x : St}, Fr σ0 x W → Fr σ0 (runOps l x) W := fun l hl x hf =>
    Fr.run_ops l (fun i hi => by
      obtain ⟨d, h1, h2, h3⟩ := hl i hi; exact ⟨d, h1, hW d h2 h3⟩) hf
  have hfc : ∀ {σ1 σ : St} {W' : ℕ → Prop}, Fr σ0 σ1 W → Fr σ1 σ W' →
      (∀ r, W' r → 200 ≤ r ∧ r < 300) → Fr σ0 σ W := fun h1 h2 hW' =>
    h1.trans (h2.mono fun r hr => hW' r hr)
  let S : List (ℕ × ℝ) → St → Prop := fun l x => RegBound okR okP x ∧ Fr σ0 x W ∧ Live x l
  have hRB : ∀ l x, S l x → RegBound okR okP x := fun _ _ h => h.1
  have stageOps : ∀ (l : List RAMInstr) (L L' : List (ℕ × ℝ)),
      (∀ i ∈ l, ∃ d, RegWrite i = some d ∧ 200 ≤ d ∧ d < 300) →
      (∀ x, Live x L → OpsOK okR okP l x ∧ Live (runOps l x) L') →
      Triple (RegBound okR okP) (ops l) (S L) (S L') l.length := by
    intro l L L' hw h
    refine Triple.ops fun x ⟨hb, hf, hl⟩ => ?_
    obtain ⟨hok, hl'⟩ := h x hl
    exact ⟨hb, hok, RegBound.run_ops _ hb hok, hfo l hw hf, hl'⟩
  have stageCall : ∀ (prog : Stmt) (L L' : List (ℕ × ℝ)) (W' : ℕ → Prop) (post : St → Prop) (c : ℕ),
      (∀ σ1, S L σ1 → Triple (RegBound okR okP) prog (· = σ1)
        (fun σ => RegBound okR okP σ ∧ Fr σ1 σ W' ∧ post σ) c) →
      (∀ r, W' r → 200 ≤ r ∧ r < 300) →
      (∀ σ1 σ, Live σ1 L → Fr σ1 σ W' → post σ → Live σ L') →
      Triple (RegBound okR okP) prog (S L) (S L') c := by
    intro prog L L' W' post c hs hW' hL
    exact Triple.call hs fun σ1 σ h1 hf hb hpost =>
      ⟨hb, hfc h1.2.1 hf hW', hL σ1 σ h1.2.2 hf hpost⟩
  have hRv : ∀ v, v ∈ paramList n p s → okR v := hRl
  -- stage 1
  let L1 : List (ℕ × ℝ) := [(200, n), (201, p), (202, yBox n p s)]
  have t1 : Triple (RegBound okR okP) (ops [.const 213 2, .mul 213 213 200, .mul 213 213 200,
      .add 214 200 201, .mul 213 213 214, .const 214 (((delta s)⁻¹ : ℚ) : ℝ), .mul 202 213 214])
      (· = σ0) (S L1) 7 := by
    refine Triple.ops fun σ hσ => ?_
    subst hσ
    have hok : OpsOK okR okP [.const 213 2, .mul 213 213 200, .mul 213 213 200,
        .add 214 200 201, .mul 213 213 214, .const 214 (((delta s)⁻¹ : ℚ) : ℝ),
        .mul 202 213 214] σ := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hn, hp]
      refine ⟨hRv _ (by simp [paramList]), hRv _ (by simp [paramList]), hRv _ (by simp [paramList]),
        hRv _ (by simp [paramList]), hRv _ (by simp [paramList]), hRv _ (by simp [paramList]),
        hRv _ (by simp [paramList])⟩
    refine ⟨hσ0, hok, RegBound.run_ops _ hσ0 hok, hfo _ (by simp [RegWrite]) (Fr.refl σ W), ?_⟩
    simp only [L1, Live_cons, Live_nil, and_true]
    simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hn, hp, yBox_eq]
  -- stage 2: boxInt
  let L2 : List (ℕ × ℝ) := [(200, n), (201, p), (202, yBox n p s), (203, (boxInt n p s : ℝ))]
  have t2 : Triple (RegBound okR okP) (ceilNat 202 203 290) (S L1) (S L2)
      (15 * Nat.size ⌊yBox n p s⌋₊ + 20) := by
    refine stageCall _ L1 L2 _ _ _ (fun σ1 h => ceilNat_spec (by omega) (by omega) (by omega)
      hyB0 hRyB σ1 h.1 h.2.2.2.2.1) (fun r hr => by omega) (fun σ1 σ h1 hf hpost => ?_)
    have := Live.of_fr h1 hf (List.forall_iff_forall_mem.1 (by simp only [L1, List.Forall]; omega))
    simp only [L2, L1, Live_cons, Live_nil, and_true] at this ⊢
    exact ⟨this.1, this.2.1, this.2.2, by rw [hpost, boxInt_eq]⟩
  -- stage 3
  let L3 : List (ℕ × ℝ) := [(200, n), (201, p), (202, yBox n p s), (203, (boxInt n p s : ℝ)),
    (204, (nGrad n p s : ℝ))]
  have t3 : Triple (RegBound okR okP)
      (ops [.const 213 ((768 * 2 ^ s : ℕ) : ℝ), .mul 213 213 200, .mul 204 213 203])
      (S L2) (S L3) 3 := by
    refine stageOps _ _ _ (by simp [RegWrite]) fun x hl => ?_
    simp only [L2, L3, Live_cons, Live_nil, and_true] at hl ⊢
    obtain ⟨h0, h1, h2, h3⟩ := hl
    constructor
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h0, h3, nGrad_cast]
      exact ⟨hRv _ (by simp [paramList]), hRv _ (by simp [paramList]), hRv _ (by simp [paramList])⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h0, h1, h2, h3, nGrad_cast]
  -- stage 4: gradPrec
  let L4 : List (ℕ × ℝ) := [(200, n), (201, p), (202, yBox n p s), (203, (boxInt n p s : ℝ)),
    (205, (gradPrec n p s : ℝ))]
  have t4 : Triple (RegBound okR okP) (clogProg 204 205 290) (S L3) (S L4)
      (5 * Nat.clog 2 (nGrad n p s) + 5) := by
    refine stageCall _ L3 L4 _ _ _ (fun σ1 h => clogProg_spec (by omega) (by omega) (by omega)
      hRg σ1 h.1 h.2.2.2.2.2.2.1) (fun r hr => by omega) (fun σ1 σ h1 hf hpost => ?_)
    have := Live.of_fr h1 hf (List.forall_iff_forall_mem.1 (by simp only [L3, List.Forall]; omega))
    simp only [L4, L3, Live_cons, Live_nil, and_true] at this ⊢
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, by rw [hpost, gradPrec_eq]⟩
  -- stage 5
  let L5 : List (ℕ × ℝ) := [(200, n), (201, p), (202, yBox n p s), (203, (boxInt n p s : ℝ)),
    (205, (gradPrec n p s : ℝ)), (204, (nStep n p s : ℝ))]
  have t5 : Triple (RegBound okR okP)
      (ops [.const 213 108, .mul 213 213 200, .mul 213 213 203, .const 214 32, .mul 214 214 200,
        .add 213 213 214, .const 214 ((64 * 2 ^ s : ℕ) : ℝ), .mul 204 214 213])
      (S L4) (S L5) 8 := by
    refine stageOps _ _ _ (by simp [RegWrite]) fun x hl => ?_
    simp only [L4, L5, Live_cons, Live_nil, and_true] at hl ⊢
    obtain ⟨h0, h1, h2, h3, h5⟩ := hl
    constructor
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h0, h3, nStep_cast]
      exact ⟨hRv _ (by simp [paramList]), hRv _ (by simp [paramList]), hRv _ (by simp [paramList]),
        hRv _ (by simp [paramList]), hRv _ (by simp [paramList]), hRv _ (by simp [paramList]),
        hRv _ (by simp [paramList]), hRv _ (by simp [paramList])⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h0, h1, h2, h3, h5, nStep_cast]
  -- stage 6: stepExp
  let L6 : List (ℕ × ℝ) := [(200, n), (201, p), (202, yBox n p s), (203, (boxInt n p s : ℝ)),
    (205, (gradPrec n p s : ℝ)), (206, (stepExp n p s : ℝ))]
  have t6 : Triple (RegBound okR okP) (clogProg 204 206 290) (S L5) (S L6)
      (5 * Nat.clog 2 (nStep n p s) + 5) := by
    refine stageCall _ L5 L6 _ _ _ (fun σ1 h => clogProg_spec (by omega) (by omega) (by omega)
      hRs σ1 h.1 h.2.2.2.2.2.2.2.1) (fun r hr => by omega) (fun σ1 σ h1 hf hpost => ?_)
    have := Live.of_fr h1 hf (List.forall_iff_forall_mem.1 (by simp only [L5, List.Forall]; omega))
    simp only [L6, L5, Live_cons, Live_nil, and_true] at this ⊢
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, by rw [hpost, stepExp_eq]⟩
  -- stage 7: 2^stepExp
  let L7 : List (ℕ × ℝ) := [(200, n), (201, p), (202, yBox n p s), (203, (boxInt n p s : ℝ)),
    (205, (gradPrec n p s : ℝ)), (206, (stepExp n p s : ℝ)),
    (207, ((2 ^ stepExp n p s : ℕ) : ℝ))]
  have t7 : Triple (RegBound okR okP) (pow2Prog 206 207 290) (S L6) (S L7)
      (4 * stepExp n p s + 5) := by
    refine stageCall _ L6 L7 _ _ _ (fun σ1 h => pow2Prog_spec (by omega) (by omega) (by omega)
      hRps σ1 h.1 h.2.2.2.2.2.2.2.1) (fun r hr => by omega) (fun σ1 σ h1 hf hpost => ?_)
    have := Live.of_fr h1 hf (List.forall_iff_forall_mem.1 (by simp only [L6, List.Forall]; omega))
    simp only [L7, L6, Live_cons, Live_nil, and_true] at this ⊢
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2, hpost⟩
  -- stage 8
  let L8 : List (ℕ × ℝ) := L7 ++ [(213, yRounds n p s)]
  have t8 : Triple (RegBound okR okP)
      (ops [.const 213 4, .mul 213 213 200, .mul 213 213 202, .mul 213 213 202, .mul 213 213 207,
        .const 214 ((16 * 2 ^ s : ℕ) : ℝ), .mul 213 213 214])
      (S L7) (S L8) 7 := by
    refine stageOps _ _ _ (by simp [RegWrite]) fun x hl => ?_
    simp only [L8, L7, List.cons_append, List.nil_append, Live_cons, Live_nil, and_true] at hl ⊢
    obtain ⟨h0, h1, h2, h3, h5, h6, h7⟩ := hl
    constructor
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h0, h2, h7, ← yRounds_eq]
      exact ⟨hRv _ (by simp [paramList]), hRv _ (by simp [paramList]), hRv _ (by simp [paramList]),
        hRv _ (by simp [paramList]), hRv _ (by simp [paramList]), hRv _ (by simp [paramList]),
        hRv _ (by simp [paramList])⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h0, h1, h2, h3, h5, h6, h7, ← yRounds_eq]
  -- stage 9
  let L9 : List (ℕ × ℝ) := L7 ++ [(208, (⌈yRounds n p s⌉₊ : ℝ))]
  have t9 : Triple (RegBound okR okP) (ceilNat 213 208 290) (S L8) (S L9)
      (15 * Nat.size ⌊yRounds n p s⌋₊ + 20) := by
    refine stageCall _ L8 L9 _ _ _ (fun σ1 h => ceilNat_spec (by omega) (by omega) (by omega)
      hyR0 hRyR σ1 h.1 ?_) (fun r hr => by omega) (fun σ1 σ h1 hf hpost => ?_)
    · have := h.2.2; simp only [L8, L7, List.cons_append, List.nil_append, Live_cons,
        Live_nil] at this; exact this.2.2.2.2.2.2.2.1
    · have := Live.of_fr h1 hf (List.forall_iff_forall_mem.1 (by
        simp only [L8, L7, List.cons_append, List.nil_append, List.Forall]; omega))
      simp only [L9, L8, L7, List.cons_append, List.nil_append, Live_cons, Live_nil,
        and_true] at this ⊢
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
        this.2.2.2.2.2.2.1, hpost⟩
  -- stage 10
  let L10 : List (ℕ × ℝ) := L7 ++ [(208, (rounds n p s : ℝ)), (214, 1)]
  have t10 : Triple (RegBound okR okP) (ops [.const 214 1, .add 208 208 214]) (S L9) (S L10) 2 := by
    refine stageOps _ _ _ (by simp [RegWrite]) fun x hl => ?_
    simp only [L10, L9, L7, List.cons_append, List.nil_append, Live_cons, Live_nil, and_true] at hl ⊢
    obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8⟩ := hl
    have hr : (⌈yRounds n p s⌉₊ : ℝ) + 1 = (rounds n p s : ℝ) := by rw [rounds_eq]; push_cast; ring
    constructor
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h8, hr]
      exact ⟨hRv _ (by simp [paramList]), hRv _ (by simp [paramList])⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h0, h1, h2, h3, h5, h6, h7, h8, hr]
  -- stage 11
  let L11 : List (ℕ × ℝ) := L10 ++ [(209, ((2 ^ gradPrec n p s : ℕ) : ℝ))]
  have t11 : Triple (RegBound okR okP) (pow2Prog 205 209 290) (S L10) (S L11)
      (4 * gradPrec n p s + 5) := by
    refine stageCall _ L10 L11 _ _ _ (fun σ1 h => pow2Prog_spec (by omega) (by omega) (by omega)
      hRpg σ1 h.1 ?_) (fun r hr => by omega) (fun σ1 σ h1 hf hpost => ?_)
    · have := h.2.2; simp only [L10, L7, List.cons_append, List.nil_append, Live_cons,
        Live_nil] at this; exact this.2.2.2.2.1
    · have := Live.of_fr h1 hf (List.forall_iff_forall_mem.1 (by
        simp only [L10, L7, List.cons_append, List.nil_append, List.Forall]; omega))
      simp only [L11, L10, L7, List.cons_append, List.nil_append, Live_cons, Live_nil,
        and_true] at this ⊢
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
        this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2, hpost⟩
  -- stage 12
  let L12 : List (ℕ × ℝ) := L11 ++ [(210, 1 / ((2 ^ stepExp n p s : ℕ) : ℝ)),
    (213, ((2 * boxInt n p s : ℕ) : ℝ))]
  have t12 : Triple (RegBound okR okP) (ops [.div 210 214 207, .add 213 203 203]) (S L11) (S L12)
      2 := by
    refine stageOps _ _ _ (by simp [RegWrite]) fun x hl => ?_
    simp only [L12, L11, L10, L7, List.cons_append, List.nil_append, Live_cons, Live_nil,
      and_true] at hl ⊢
    obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h4, h9⟩ := hl
    have hb2 : (boxInt n p s : ℝ) + boxInt n p s = ((2 * boxInt n p s : ℕ) : ℝ) := by
      push_cast; ring
    constructor
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h4, h7, h3, hb2]
      exact ⟨⟨hRv _ (by simp [paramList]), by positivity⟩, hRv _ (by simp [paramList])⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h0, h1, h2, h3, h5, h6, h7, h8, h4, h9, hb2]
  -- stage 13
  let L13 : List (ℕ × ℝ) := L11 ++ [(210, 1 / ((2 ^ stepExp n p s : ℕ) : ℝ)),
    (211, ((2 ^ (2 * boxInt n p s) : ℕ) : ℝ))]
  have t13 : Triple (RegBound okR okP) (pow2Prog 213 211 290) (S L12) (S L13)
      (4 * (2 * boxInt n p s) + 5) := by
    refine stageCall _ L12 L13 _ _ _ (fun σ1 h => pow2Prog_spec (by omega) (by omega) (by omega)
      hRpb σ1 h.1 ?_) (fun r hr => by omega) (fun σ1 σ h1 hf hpost => ?_)
    · have := h.2.2; simp only [L12, L11, L10, L7, List.cons_append, List.nil_append, Live_cons,
        Live_nil] at this; exact this.2.2.2.2.2.2.2.2.2.2.2.1
    · have := Live.of_fr h1 hf (List.forall_iff_forall_mem.1 (by
        simp only [L12, L11, L10, L7, List.cons_append, List.nil_append, List.Forall]; omega))
      simp only [L13, L12, L11, L10, L7, List.cons_append, List.nil_append, Live_cons, Live_nil,
        and_true] at this ⊢
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
        this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1,
        this.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.1, hpost⟩
  -- stage 14
  let L14 : List (ℕ × ℝ) := L13 ++ [(212, 1 / ((2 ^ (2 * boxInt n p s) : ℕ) : ℝ))]
  have t14 : Triple (RegBound okR okP) (ops [.div 212 214 211]) (S L13) (S L14) 1 := by
    refine stageOps _ _ _ (by simp [RegWrite]) fun x hl => ?_
    simp only [L14, L13, L11, L10, L7, List.cons_append, List.nil_append, Live_cons, Live_nil,
      and_true] at hl ⊢
    obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h4, h9, h10, h11⟩ := hl
    constructor
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h4, h11]
      exact ⟨hRv _ (by simp [paramList]), by positivity⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h0, h1, h2, h3, h5, h6, h7, h8, h4, h9, h10, h11]
  have := t1.seqs_cons (t2.seqs_cons (t3.seqs_cons (t4.seqs_cons (t5.seqs_cons (t6.seqs_cons
    (t7.seqs_cons (t8.seqs_cons (t9.seqs_cons (t10.seqs_cons (t11.seqs_cons (t12.seqs_cons
    (t13.seqs_cons (t14.seqs_cons (Triple.seqs_nil (P := S L14) fun x h => h.1))))))))))))))
  refine this.conseq (fun _ h => h) (fun x ⟨hb, hf, hl⟩ => ⟨hb, hf, ?_⟩) ?_
  · simp only [L14, L13, L11, L10, L7, List.cons_append, List.nil_append, Live_cons, Live_nil,
      and_true] at hl
    obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h4, h9, h10, h11, h12⟩ := hl
    exact ⟨h0, h1, h3, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · simp only [paramCost, ← gradPrec_eq, ← stepExp_eq]; omega

end

end DetPermanentApprox.RAM

end


