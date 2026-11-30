-- Prove2me | Definitions.hex_cc.hex_32.Def_CountingLLL_DetCount_CL_CompF
-- name    : CountingLLL_DetCount_CL_CompF
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:13:41.002721+00:00
-- url     : https://prove2.me/theorems/cc322d06-5ccd-52ab-af48-3632d2986c07
-- title:
--   Counting LLL II, Theorem 1.2 program verification: CompF
-- statement:
--   Library unit `CompF` of the machine-checked proof of Theorem 1.2 (deterministic approximate counting) of *A Counting and Sampling Lovász Local Lemma II*: a structured program language compiled to the bit-cost oracle RAM, the counting program (truncated 2-tree expansion estimator of Section 4, computed by a depth-first search over the decisions of Algorithm 1), its specifications, and fully proved correctness and cost lemmas. The unit consists of definitions and proved supporting lemmas only; it states no open problems.
-- source:
--   A Counting and Sampling Lovász Local Lemma II, Section 4 (Algorithm 1, Lemmas 4.1-4.3, Proof of Theorem 1.2)

import Definitions.hex_61.hex_c1.Def_CountingLLL_DetCount_CL_CompA
section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount
namespace Cmp
structure Good (Φ : CSP) (W : ℕ) (procs : List Stmt) (P : Program) (ps : ℕ → ℕ) (epi B : ℕ) :
    Prop where
  hscope : ∀ c, (Φ.scope c).card ≤ W
  hprocs : ∀ f body, procs[f]? = some body →
    CodeAt P (ps f) (comp ps body (ps f) ++ [.jmp epi]) ∧ ps f + len body < B
  hepi : CodeAt P epi epiCode
  hdisp : CodeAt P (epi + 92) (dispCode B)
variable {Φ : CSP} {W : ℕ} {procs : List Stmt} {P : Program} {ps : ℕ → ℕ} {epi B : ℕ}
set_option maxHeartbeats 1000000 in
theorem case_call (hG : Good Φ W procs P ps epi B) {f : ℕ} {body : Stmt} {s s' : St}
    (hf : procs[f]? = some body) (hdep : s.depth + 1 < 2 ^ W) (hd' : s'.depth = s.depth + 1)
    (IH : SimOK Φ P W B ps body { s with depth := s.depth + 1 } s') :
    SimOK Φ P W B ps (.call f) s (retSt s s') := by
  intro off σ hc hB hR hpc
  have hNL : NL = 48 := rfl
  have hNR : NR = 4 := rfl
  have hT1 : T1 = 48 := rfl
  have hSPA : SPA = 50 := rfl
  have hRNA : RNA = 51 := rfl
  have hRNN : RNN = 52 := rfl
  have hRID : RID = 53 := rfl
  have hlen : len (.call f) = 2 * NL + 4 := rfl
  set d := s.depth with hd
  set k0 := d * (NL + 1) with hk0
  set β := W + B + 12 with hβ
  set retpc : ℕ := off + (2 * NL + 4) with hretpc
  have hret : retpc < B := by rw [hlen] at hB; omega
  have hpow : (d + 1) * 49 < 2 ^ (W + 6) := by
    rw [pow_add]; norm_num; omega
  have bS : ∀ k, k ≤ k0 + NL + 1 → bl (addrS k) ≤ W + 11 := by
    intro k hk; exact bl_addrS_le W k (by rw [hk0, hNL] at hk; nlinarith)
  have bret : bl (retpc : ℤ) ≤ B := le_trans (bl_natCast_le retpc) hret.le
  have hc2 : CodeAt P off (pushCode NL ++ [.lit T1 (retpc : ℤ), .store SPA T1, .add SPA SPA RNN,
      .jmp (ps f)]) := hc
  rw [CodeAt.append, pushCode_length] at hc2
  obtain ⟨cp, cr⟩ := hc2
  obtain ⟨τ0, st0, pc0, out0, spa0, reg0, memA, memB, or0, t0⟩ :=
    push_run (Φ := Φ) k0 β (by omega) NL le_rfl σ off cp hpc hR.out hR.spa hR.rnn
      (fun i hi => by rw [hR.loc i hi]; have := hR.locb i hi; omega)
      (le_trans (bS _ (by omega)) (by omega))
  have N1 := nxt_lit (Φ := Φ) out0 (by rw [pc0]; exact cr.get 0 (by simp) _ (by omega))
  set τ1 := step Φ P τ0
  have N2 := nxt_store (Φ := Φ) N1.out (by rw [N1.pc, pc0]; exact cr.get 1 (by simp) _ (by omega))
  set τ2 := step Φ P τ1
  have N3 := nxt_add (Φ := Φ) N2.out
    (by rw [N2.pc, N1.pc, pc0]; exact cr.get 2 (by simp) _ (by omega))
  set τ3 := step Φ P τ2
  have N4 := nxt_jmp (Φ := Φ) N3.out
    (by rw [N3.pc, N2.pc, N1.pc, pc0]; exact cr.get 3 (by simp) _ (by omega))
  set τ4 := step Φ P τ3
  have r1 : ∀ r, r ≠ T1 → τ1.reg r = τ0.reg r := fun r h => by
    rw [N1.reg, Function.update_of_ne h]
  have r1T : τ1.reg T1 = retpc := by rw [N1.reg, Function.update_self]
  have r1S : τ1.reg SPA = addrS (k0 + NL) := by rw [r1 _ (by omega), spa0]
  have m2 : τ2.mem = Function.update τ0.mem (addrS (k0 + NL)) retpc := by
    rw [N2.mem, r1S, r1T, N1.mem]
  have r3S : τ3.reg SPA = addrS (k0 + NL + 1) := by
    rw [N3.reg, Function.update_self, N2.reg, r1S, r1 _ (by omega), reg0 _ (by omega), hR.rnn,
      addrS_succ]
  have r4 : ∀ r, r ≠ T1 → r ≠ SPA → τ4.reg r = σ.reg r := fun r h1 h2 => by
    rw [N4.reg, N3.reg, Function.update_of_ne h2, N2.reg, r1 r h1, reg0 r h2]
  have m4 : τ4.mem = Function.update τ0.mem (addrS (k0 + NL)) retpc := by
    rw [N4.mem, N3.mem, m2]
  have m4' : ∀ z, z ≠ addrS (k0 + NL) → (∀ i < NL, z ≠ addrS (k0 + i)) → τ4.mem z = σ.mem z :=
    fun z h1 h2 => by rw [m4, Function.update_of_ne h1, memB z h2]
  have hz0 : ∀ z : ℤ, 0 ≤ z → ∀ k, z ≠ addrS k := fun z hz k h => by
    have := addrS_neg k; omega
  have hzA : ∀ j i, 1 ≤ j → j < NA → ∀ k, addrA j i ≠ addrS k := fun j i h1 h2 k h =>
    addrS_ne_addrA k j i h1 (by rw [NA_eq] at h2; exact h2) h.symm
  have R4 : Rel W { s with depth := s.depth + 1 } τ4 := by
    refine ⟨N4.out, fun i hi => ?_, hR.locb, ?_, ?_, ?_, fun z hz => ?_, hR.rawb,
      fun j i h1 h2 => ?_, hR.arrb⟩
    · rw [r4 i (by omega) (by omega), hR.loc i hi]
    · rw [N4.reg, r3S]; congr 1; simp only [hk0]; ring
    · rw [r4 _ (by omega) (by omega), hR.rna]
    · rw [r4 _ (by omega) (by omega), hR.rnn]
    · rw [m4' z (hz0 z hz _) (fun i _ => hz0 z hz _), hR.raw z hz]
    · rw [m4' _ (hzA j i h1 h2 _) (fun i' _ => hzA j i h1 h2 _), hR.arr j i h1 h2]
  have pc4 : τ4.pc = ps f := N4.pc
  obtain ⟨hcb, hbB⟩ := hG.hprocs f body hf
  rw [CodeAt.append, comp_length] at hcb
  obtain ⟨σ5, st5, pc5, R5, or5, t5, sp5⟩ := IH (ps f) τ4 hcb.1 hbB R4 pc4
  have N6 := nxt_jmp (Φ := Φ) R5.out (by rw [pc5]; exact hcb.2.get 0 (by simp) _ (by omega))
  set τ6 := step Φ P σ5
  have he : CodeAt P epi (([.add SPA SPA RNA, .load RID SPA] ++ popDown (NL - NR)) ++
      [.lit T1 (16 * NR), .add SPA SPA T1]) := hG.hepi
  rw [CodeAt.append, CodeAt.append] at he
  obtain ⟨⟨e1, e2⟩, e3⟩ := he
  simp only [List.length_append, popDown_length, List.length_cons, List.length_nil] at e2 e3
  have R5S : σ5.reg SPA = addrS (k0 + NL + 1) := by
    rw [R5.spa, hd']; congr 1; simp only [hk0]; ring
  have N7 := nxt_add (Φ := Φ) N6.out (by rw [N6.pc]; exact e1.get 0 (by simp) _ (by omega))
  set τ7 := step Φ P τ6
  have N8 := nxt_load (Φ := Φ) N7.out
    (by rw [N7.pc, N6.pc]; exact e1.get 1 (by simp) _ (by omega))
  set τ8 := step Φ P τ7
  have r7S : τ7.reg SPA = addrS (k0 + NL) := by
    rw [N7.reg, Function.update_self, N6.reg, R5S, R5.rna]; unfold addrS; push_cast; ring
  have r7 : ∀ r, r ≠ SPA → τ7.reg r = σ5.reg r := fun r h => by
    rw [N7.reg, Function.update_of_ne h, N6.reg]
  have m7 : τ7.mem = σ5.mem := by rw [N7.mem, N6.mem]
  have hm5 : ∀ k, k < k0 + NL + 1 → σ5.mem (addrS k) = τ4.mem (addrS k) := fun k hk =>
    sp5 k (by show k < (s.depth + 1) * (NL + 1); rw [hk0] at hk; nlinarith)
  have hstk : ∀ i < NL, σ5.mem (addrS (k0 + i)) = σ.reg i := fun i hi => by
    rw [hm5 _ (by omega), m4, Function.update_of_ne (fun h => by have := addrS_inj h; omega),
      memA i hi]
  have hretmem : σ5.mem (addrS (k0 + NL)) = retpc := by
    rw [hm5 _ (by omega), m4, Function.update_self]
  have r8 : ∀ r, r ≠ RID → r ≠ SPA → τ8.reg r = σ5.reg r := fun r h1 h2 => by
    rw [N8.reg, Function.update_of_ne h1, r7 r h2]
  have r8R : τ8.reg RID = retpc := by
    rw [N8.reg, Function.update_self, r7S, m7, hretmem]
  have r8S : τ8.reg SPA = addrS (k0 + NR + (NL - NR)) := by
    rw [N8.reg, Function.update_of_ne (by omega), r7S, hNL, hNR]
  have m8 : τ8.mem = σ5.mem := by rw [N8.mem, m7]
  obtain ⟨τ9, st9, pc9, out9, spa9, reg9a, reg9b, mem9, or9, t9⟩ :=
    pop_run (Φ := Φ) k0 β (by omega) (NL - NR) (by omega) τ8 (epi + 2) e2
      (by rw [N8.pc, N7.pc, N6.pc]) N8.out r8S
      (by rw [r8 _ (by omega) (by omega), R5.rna])
      (fun i hi => by
        rw [m8, show k0 + NR + i = k0 + (NR + i) by omega, hstk _ (by omega),
          hR.loc _ (by omega)]
        have := hR.locb (NR + i) (by omega); omega)
      (by rw [show k0 + NR + (NL - NR) = k0 + NL by omega]; exact le_trans (bS _ (by omega)) (by omega))
  have N10 := nxt_lit (Φ := Φ) out9 (by rw [pc9]; exact e3.get 0 (by simp) _ (by omega))
  set τ10 := step Φ P τ9
  have N11 := nxt_add (Φ := Φ) N10.out (by rw [N10.pc, pc9]; exact e3.get 1 (by simp) _ (by omega))
  set τ11 := step Φ P τ10
  have r11 : ∀ r, r ≠ T1 → r ≠ SPA → τ11.reg r = τ9.reg r := fun r h1 h2 => by
    rw [N11.reg, Function.update_of_ne h2, N10.reg, Function.update_of_ne h1]
  have r11S : τ11.reg SPA = addrS k0 := by
    rw [N11.reg, Function.update_self, N10.reg, Function.update_of_ne (by omega),
      Function.update_self, spa9]
    unfold addrS; push_cast; rw [hNR]; ring
  have r11R : τ11.reg RID = retpc := by
    rw [r11 _ (by omega) (by omega), reg9b _ (by omega) (Or.inr (by omega)), r8R]
  obtain ⟨τ12, st12, pc12, out12, reg12, mem12, or12, t12⟩ :=
    disp_run (Φ := Φ) B (epi + 92) retpc β hG.hdisp hret (by omega) (retpc - 0) 0 rfl
      (Nat.zero_le _) τ11 (by rw [N11.pc, N10.pc, pc9]; omega) N11.out r11R
  have hmemF : τ12.mem = σ5.mem := by rw [mem12, N11.mem, N10.mem, mem9, m8]
  have regF : ∀ r, r ≠ T1 → r ≠ SPA → τ12.reg r = τ9.reg r := fun r h1 h2 => by
    rw [reg12 r h1, r11 r h1 h2]
  refine ⟨τ12, ?_, by rw [pc12, hlen], ?_, ?_, ?_, ?_⟩
  · exact st0.trans ((Steps.one _).trans ((Steps.one _).trans ((Steps.one _).trans
      ((Steps.one _).trans (st5.trans ((Steps.one _).trans ((Steps.one _).trans
      ((Steps.one _).trans (st9.trans ((Steps.one _).trans ((Steps.one _).trans st12)))))))))))
  · refine ⟨out12, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, fun z hz => ?_, ?_,
      fun j i h1 h2 => ?_, ?_⟩
    · rw [regF i (by omega) (by omega), retSt_loc]
      by_cases hiR : i < NR
      · rw [if_pos hiR, reg9b i (by omega) (Or.inl hiR), r8 i (by omega) (by omega),
          R5.loc i hi]
      · rw [if_neg hiR, reg9a i (by omega) (by omega), m8, hstk i hi, hR.loc i hi]
    · rw [retSt_loc]; split_ifs
      · exact R5.locb i hi
      · exact hR.locb i hi
    · rw [reg12 _ (by omega), r11S]; rfl
    · rw [regF _ (by omega) (by omega), reg9b _ (by omega) (Or.inr (by omega)),
        r8 _ (by omega) (by omega), R5.rna]
    · rw [regF _ (by omega) (by omega), reg9b _ (by omega) (Or.inr (by omega)),
        r8 _ (by omega) (by omega), R5.rnn]
    · rw [hmemF, R5.raw z hz]; rfl
    · exact R5.rawb
    · rw [hmemF, R5.arr j i h1 h2]; rfl
    · exact R5.arrb
  · rw [or12, N11.oracle, N10.oracle, or9, N8.oracle, N7.oracle, N6.oracle]
    rw [N4.oracle, N3.oracle, N2.oracle, N1.oracle, or0] at or5
    simp only [retSt_oracle]
    simp at or5 ⊢; omega
  · 
    rw [N4.time, N3.time, N2.time, N1.time] at t5
    rw [N11.time, N10.time] at t12
    rw [N8.time, N7.time, N6.time] at t9
    have c1 : 1 + bl (retpc : ℤ) ≤ cI W B := le_cI _ (by omega)
    have c2 : 1 + bl (τ1.reg SPA) + bl (τ1.reg T1) ≤ cI W B := by
      rw [r1S, r1T]; exact le_cI _ (by have := bS (k0 + NL) (by omega); omega)
    have c3 : 1 + bl (τ2.reg SPA) + bl (τ2.reg RNN) + bl (τ2.reg SPA + τ2.reg RNN) ≤ cI W B := by
      have e1 : τ2.reg SPA = addrS (k0 + NL) := by rw [N2.reg, r1S]
      have e2 : τ2.reg RNN = -16 := by
        rw [N2.reg, r1 _ (by omega), reg0 _ (by omega), hR.rnn]
      rw [e1, e2, ← addrS_succ, bl_m16]
      exact le_cI _ (by have := bS (k0 + NL) (by omega); have := bS (k0 + NL + 1) le_rfl; omega)
    have c7 : 1 + bl (τ6.reg SPA) + bl (τ6.reg RNA) + bl (τ6.reg SPA + τ6.reg RNA) ≤ cI W B := by
      have e1 : τ6.reg SPA = addrS (k0 + NL + 1) := by rw [N6.reg, R5S]
      have e2 : τ6.reg RNA = 16 := by rw [N6.reg, R5.rna]
      have e3 : τ6.reg SPA + τ6.reg RNA = addrS (k0 + NL) := by
        rw [e1, e2]; unfold addrS; push_cast; ring
      rw [e3, e1, e2, bl_16]
      exact le_cI _ (by have := bS (k0 + NL) (by omega); have := bS (k0 + NL + 1) le_rfl; omega)
    have c8 : 1 + bl (τ7.reg SPA) + bl (τ7.mem (τ7.reg SPA)) ≤ cI W B := by
      rw [r7S, m7, hretmem]
      exact le_cI _ (by have := bS (k0 + NL) (by omega); omega)
    have c10 : 1 + bl (16 * (NR : ℤ)) ≤ cI W B := by
      have : bl (16 * (NR : ℤ)) = 7 := by rw [hNR]; decide
      exact le_cI _ (by omega)
    have c11 : 1 + bl (τ10.reg SPA) + bl (τ10.reg T1) + bl (τ10.reg SPA + τ10.reg T1) ≤ cI W B := by
      have e1 : τ10.reg SPA = addrS (k0 + NR) := by
        rw [N10.reg, Function.update_of_ne (by omega), spa9]
      have e2 : τ10.reg T1 = 64 := by rw [N10.reg, Function.update_self, hNR]; norm_num
      have e3 : τ10.reg SPA + τ10.reg T1 = addrS k0 := by
        rw [e1, e2]; unfold addrS; push_cast; rw [hNR]; ring
      rw [e3, e1, e2]
      have : bl (64 : ℤ) = 7 := by decide
      rw [this]
      exact le_cI _ (by have := bS k0 (by omega); have := bS (k0 + NR) (by omega); omega)
    have hu := u_le_cI (W := W) (B := B)
    have ht0 : τ0.time ≤ σ.time + NL * cI W B :=
      le_trans t0 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _)
    have ht9 : τ9.time ≤ τ8.time + (NL - NR) * cI W B :=
      le_trans t9 (by rw [N8.time, N7.time, N6.time]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _)
    have h1 : (retpc + 1 - 0) * (2 * (1 + 3 * β)) ≤ B * cI W B := Nat.mul_le_mul (by omega) hu
    have h2 : G W B = 2 * (B * cI W B) + 300 * cI W B := by unfold G; ring
    have h3 : NL * cI W B = 48 * cI W B := by rw [hNL]
    have h4 : (NL - NR) * cI W B = 44 * cI W B := by rw [hNL, hNR]
    dsimp only at t5
    rw [retSt_ops, Nat.mul_add]
    have hGs : G W B * 1 = G W B := Nat.mul_one _
    have hX : 1 ≤ cI W B := le_cI 1 (by omega)
    have e6 := N6.time
    have e7 := N7.time
    have e8 := N8.time
    omega
  · intro k hk
    have hk' : k < k0 := hk
    rw [hmemF, hm5 k (by omega), m4, Function.update_of_ne (fun h => by have := addrS_inj h; omega),
      memB _ (fun i _ h => by have := addrS_inj h; omega)]
end Cmp
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount
namespace Cmp
variable {Φ : CSP} {W : ℕ} {procs : List Stmt} {P : Program} {ps : ℕ → ℕ} {epi B : ℕ}
theorem sim (hG : Good Φ W procs P ps epi B) {S : Stmt} {s s' : St}
    (h : Exec Φ W procs S s s') : SimOK Φ P W B ps S s s' := by
  induction h with
  | skip s => exact case_skip s
  | lit d z s hd hz => intro off σ hc _ hR hpc; exact case_lit hd hz hc hR hpc
  | add d a b s hd ha hb hz => intro off σ hc _ hR hpc; exact case_add hd ha hb hz hc hR hpc
  | sub d a b s hd ha hb hz => intro off σ hc _ hR hpc; exact case_sub hd ha hb hz hc hR hpc
  | mul d a b s hd ha hb hz => intro off σ hc _ hR hpc; exact case_mul hd ha hb hz hc hR hpc
  | rload d a s hd ha h0 => intro off σ hc _ hR hpc; exact case_rload hd ha h0 hc hR hpc
  | rstore a b s ha hb h0 => intro off σ hc _ hR hpc; exact case_rstore ha hb h0 hc hR hpc
  | aload d j a s hd hj1 hj ha h0 =>
    intro off σ hc _ hR hpc; exact case_aload hd hj1 hj ha h0 hc hR hpc
  | astore j a b s hj1 hj ha hb h0 =>
    intro off σ hc _ hR hpc; exact case_astore hj1 hj ha hb h0 hc hR hpc
  | query d c base s hd hc hb h0 =>
    intro off σ hcode _ hR hpc; exact case_query hd hc hb h0 hG.hscope hcode hR hpc
  | seq S T s₁ s₂ s₃ h1 _ ih1 ih2 => exact case_seq ih1 ih2 (Exec.depth_eq h1)
  | iteT a b S T s s' ha hb h hS ih =>
    exact case_ite ha hb s' (Exec.depth_eq hS) (fun _ => ih) (fun hn => absurd h hn)
  | iteF a b S T s s' ha hb h hT ih =>
    exact case_ite ha hb s' (Exec.depth_eq hT) (fun hn => absurd hn h) (fun _ => ih)
  | loopT a b S s s₁ s₂ ha hb h hS _ ihS ihL => exact case_loopT ha hb h ihS ihL (Exec.depth_eq hS)
  | loopF a b S s ha hb h => exact case_loopF ha hb h
  | call f body s s' hf hdep hbody ih =>
    exact case_call hG hf hdep (by have := Exec.depth_eq hbody; simpa using this) ih
theorem aux1 (W B : ℕ) : 3 * (W + B + 12) + 1 ≤ (3 * B + 40) * (W + 1) := by
  nlinarith [Nat.zero_le (B * W)]
theorem aux2 (W B : ℕ) : 17 + 2 * W ≤ 10 * ((3 * B + 40) ^ 2 * (W + 1) ^ 2) := by
  have h1 : 1600 ≤ (3 * B + 40) ^ 2 := by
    calc 1600 = 40 ^ 2 := by norm_num
      _ ≤ (3 * B + 40) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : W + 1 ≤ (W + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : 1600 * (W + 1) ≤ (3 * B + 40) ^ 2 * (W + 1) ^ 2 := Nat.mul_le_mul h1 h2
  omega
end Cmp
open Cmp in
theorem compilerOK : CompilerOK := by
  intro main procs a b ha hb
  set p0 := 4 + len main with hp0
  set epi := p0 + procsLen procs with hepi
  set B := epi + 92 with hB
  set ps := procStart procs p0 with hps
  set A0 : List Instr := [.lit SPA (-1), .lit RNA 16, .lit RNN (-16)] with hA0
  set A1 : List Instr := A0 ++ comp ps main 3 ++ [.halt a b] with hA1
  set A2 : List Instr := A1 ++ procsCode ps epi procs p0 with hA2
  set A3 : List Instr := A2 ++ epiCode with hA3
  set P : Program := A3 ++ dispCode B with hP
  have lA0 : A0.length = 3 := rfl
  have lA1 : A1.length = p0 := by simp [hA1, hA0, comp_length, hp0]; omega
  have lA2 : A2.length = epi := by simp [hA2, lA1, procsCode_length, hepi]
  have lA3 : A3.length = B := by simp [hA3, lA2, epiCode_length, hB]
  refine ⟨P, (2 * B + 310) * (3 * B + 40) ^ 2, ?_⟩
  intro Φ W raw0 s' hscope hraw hexec
  have eP : P = A0 ++ comp ps main 3 ++ ([.halt a b] ++ procsCode ps epi procs p0 ++ epiCode ++
      dispCode B) := by simp [hP, hA3, hA2, hA1, List.append_assoc]
  have eP' : P = (A0 ++ comp ps main 3) ++ [.halt a b] ++ (procsCode ps epi procs p0 ++ epiCode ++
      dispCode B) := by simp [hP, hA3, hA2, hA1, List.append_assoc]
  have cMain : CodeAt P 3 (comp ps main 3) := by
    have := CodeAt.self A0 (comp ps main 3) ([.halt a b] ++ procsCode ps epi procs p0 ++ epiCode ++
      dispCode B)
    rw [lA0] at this; rw [eP]; exact this
  have cHalt : P[3 + len main]? = some (.halt a b) := by
    have := CodeAt.self (A0 ++ comp ps main 3) [.halt a b] (procsCode ps epi procs p0 ++ epiCode ++
      dispCode B)
    have hl : (A0 ++ comp ps main 3).length = 3 + len main := by
      rw [List.length_append, lA0, comp_length]
    rw [hl] at this; rw [eP']; exact this 0 (by simp)
  have cSetup : ∀ i (h : i < 3), P[i]? = some A0[i] := by
    intro i hi
    have := CodeAt.self [] A0 (comp ps main 3 ++ [.halt a b] ++ procsCode ps epi procs p0 ++
      epiCode ++ dispCode B) i hi
    have eP0 : P = [] ++ A0 ++ (comp ps main 3 ++ [.halt a b] ++ procsCode ps epi procs p0 ++
      epiCode ++ dispCode B) := by simp [hP, hA3, hA2, hA1, List.append_assoc]
    rw [eP0]; simpa using this
  have c0 : P[0]? = some (.lit SPA (-1)) := cSetup 0 (by omega)
  have c1 : P[1]? = some (.lit RNA 16) := cSetup 1 (by omega)
  have c2 : P[2]? = some (.lit RNN (-16)) := cSetup 2 (by omega)
  have hG : Good Φ W procs P ps epi B := by
    refine ⟨hscope, ?_, ?_, ?_⟩
    · intro f body hf
      obtain ⟨h1, h2, h3⟩ := codeAt_procs ps epi procs p0 f body hf
      have h4 := ((h1.shift_right A1).mono_left epiCode).mono_left (dispCode B)
      rw [lA1, show p0 + (procStart procs p0 f - p0) = ps f by rw [hps]; omega] at h4
      refine ⟨by simpa [hP, hA3, hA2, List.append_assoc] using h4, ?_⟩
      rw [hps]; omega
    · have := CodeAt.self A2 epiCode (dispCode B)
      rw [lA2] at this
      simpa [hP, hA3, List.append_assoc] using this
    · have := CodeAt.self A3 (dispCode B) []
      rw [lA3] at this
      simpa [hP, hB] using this
  set σ0 : State := initState (fun z => if 0 ≤ z then raw0 z else 0) (fun _ => 0) with hσ0
  have N1 := nxt_lit (Φ := Φ) (P := P) (σ := σ0) rfl c0
  set σ1 := step Φ P σ0
  have N2 := nxt_lit (Φ := Φ) N1.out (by rw [N1.pc]; exact c1)
  set σ2 := step Φ P σ1
  have N3 := nxt_lit (Φ := Φ) N2.out (by rw [N2.pc, N1.pc]; exact c2)
  set σ3 := step Φ P σ2
  have hreg3 : ∀ r, σ3.reg r = if r = RNN then -16 else if r = RNA then 16 else
      if r = SPA then -1 else 0 := by
    intro r
    rw [N3.reg, N2.reg, N1.reg]
    simp only [Function.update_apply]
    rfl
  have R3 : Rel W (initSt raw0) σ3 := by
    refine ⟨N3.out, fun i hi => ?_, fun i _ => by simp [initSt, bl], ?_, ?_, ?_, fun z hz => ?_,
      fun z hz => by have := hraw z hz; simp only [initSt]; omega, fun j i _ _ => ?_,
      fun j i _ _ => by simp [initSt, bl]⟩
    · rw [hreg3]; simp only [NL] at hi
      simp only [RNN, RNA, SPA, initSt]
      split_ifs <;> first | rfl | omega
    · rw [hreg3]; simp [RNN, RNA, SPA, initSt, addrS]
    · rw [hreg3]; simp [RNN, RNA]
    · rw [hreg3]; simp [RNN]
    · rw [N3.mem, N2.mem, N1.mem]; simp [hσ0, initState, hz, initSt]
    · rw [N3.mem, N2.mem, N1.mem]
      simp [hσ0, initState, initSt, show ¬ (0 ≤ addrA j i) by have := addrA_neg j i; omega]
  obtain ⟨σm, stm, pcm, Rm, orm, tm, _⟩ :=
    sim hG hexec 3 σ3 cMain (by omega) R3 (by rw [N3.pc, N2.pc, N1.pc]; rfl)
  obtain ⟨hout, hor, htime⟩ := step_halt (Φ := Φ) Rm.out (by rw [pcm]; exact cHalt)
  have hall : Steps Φ P σ0 (step Φ P σm) :=
    (Steps.one σ0).trans ((Steps.one σ1).trans ((Steps.one σ2).trans (stm.trans (Steps.one σm))))
  obtain ⟨t, ht⟩ := hall
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [ht, hout, Rm.loc a ha, Rm.loc b hb]
  · rw [ht, hor]
    have : σ3.oracle = 0 := by rw [N3.oracle, N2.oracle, N1.oracle]; rfl
    simp [initSt] at orm; omega
  · rw [ht, htime, Rm.loc a ha, Rm.loc b hb]
    have t3 : σ3.time = 14 := by
      rw [N3.time, N2.time, N1.time]; simp [hσ0, initState]; decide
    simp only [initSt, Nat.mul_zero, Nat.add_zero] at tm
    have ba := Rm.locb a ha
    have bb := Rm.locb b hb
    have hc : cI W B ≤ (3 * B + 40) ^ 2 * (W + 1) ^ 2 := by
      unfold cI
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (aux1 W B) 2
    have hGle : G W B ≤ (2 * B + 300) * ((3 * B + 40) ^ 2 * (W + 1) ^ 2) := by
      unfold G; exact Nat.mul_le_mul_left _ hc
    have hY := aux2 W B
    have hGo : G W B * s'.ops ≤ (2 * B + 300) * ((3 * B + 40) ^ 2 * (W + 1) ^ 2) * s'.ops :=
      Nat.mul_le_mul_right _ hGle
    have e : (2 * B + 310) * (3 * B + 40) ^ 2 * (s'.ops + 1) * (W + 1) ^ 2 =
        (2 * B + 300) * ((3 * B + 40) ^ 2 * (W + 1) ^ 2) * s'.ops +
        10 * ((3 * B + 40) ^ 2 * (W + 1) ^ 2) * s'.ops +
        (2 * B + 310) * ((3 * B + 40) ^ 2 * (W + 1) ^ 2) := by ring
    have h10 : 10 * ((3 * B + 40) ^ 2 * (W + 1) ^ 2) ≤
        (2 * B + 310) * ((3 * B + 40) ^ 2 * (W + 1) ^ 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [e]
    omega
end CountingLLL.DetCount.HL
end


