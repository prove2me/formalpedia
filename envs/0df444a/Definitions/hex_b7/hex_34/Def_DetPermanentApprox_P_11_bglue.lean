-- Prove2me | Definitions.hex_b7.hex_34.Def_DetPermanentApprox_P_11_bglue
-- name    : DetPermanentApprox_P_11_bglue
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:30:52.297946+00:00
-- url     : https://prove2.me/theorems/b7341f95-4408-5eef-9028-9ba36025808e
-- title:
--   Phase B on the real RAM, part 4: concrete evaluation and exponential subprograms
-- statement:
--   Concrete surrogate-evaluation and exponential subprograms for phase B, built from the enumeration and numeric programs, with proofs of their specifications, and the instantiated phase B theorem.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_5b.hex_f0.Def_DetPermanentApprox_P_10_optB
import Definitions.hex_0f.hex_79.Def_DetPermanentApprox_P_09_ramnum
import Definitions.hex_d4.hex_7a.Def_DetPermanentApprox_P_08_evB
import Definitions.hex_88.hex_ff.Def_DetPermanentApprox_P_06_algeval

-- ===== Sol_BGLUE_exp =====
section

/-!
BGLUE: the concrete exponential subprogram `expSub s` for phase B. It converts the pointer
`n` (pointer register 200) into a real, computes `N = expDegree n s` into register 300 and
runs RAMNUM's `expUp` on register 250, writing `expUpper n s U` into register 251.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main

noncomputable section

namespace BG

/-- The constant factor of the exponential approximation. -/
def csQ (s : ℕ) : ℚ := 1 + 2 / 2 ^ (s + 5)

/-- The `expBound` of RAMNUM with `ℓ(u)` replaced by an upper bound `Λ`. -/
def expBoundL (N Λ : ℕ) (cs : ℚ) : ℕ :=
  2 * (N * Λ) + 2 * (N * N.size) + 4 * N + 2 * Λ + 2 * N.size + 4 + rationalLength cs

theorem expBound_le {N Λ : ℕ} {u : ℚ} (cs : ℚ) (h : rationalLength u ≤ Λ) :
    Num.expBound N u cs ≤ expBoundL N Λ cs := by
  unfold Num.expBound expBoundL
  have := Nat.mul_le_mul_left N h
  omega

/-- Constant `⌈K⌉₊ + 1`. -/
def kc1 (s : ℕ) : ℕ := ⌈degreeCutoff s⌉₊ + 1

theorem expDegree_eq (n s : ℕ) : Alg.expDegree n s = n * kc1 s * 6 + (s + 5) := by
  unfold Alg.expDegree kc1; ring

/-- Counting loop body. -/
def cntBody : Stmt := ops [.add 300 300 306]

/-- The exponential subprogram. -/
def expSub (s : ℕ) : Stmt :=
  seqs [ops [.const 300 0, .const 306 1], forLoop 300 200 [] cntBody,
    ops [.const 306 ((kc1 s : ℕ) : ℝ), .mul 300 300 306, .const 306 6, .mul 300 300 306,
      .const 306 ((s + 5 : ℕ) : ℝ), .add 300 300 306],
    Num.expUp 250 300 301 302 303 304 305 251 (csQ s)]

/-- Cost bound of `expSub`. -/
def expCost (n s : ℕ) : ℕ := 2 + (n * (1 + 0 + 3) + 2) + 6 + (7 * Alg.expDegree n s + 9)

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-- Invariant of the counting loop. -/
def CntInv (okR : ℝ → Prop) (okP : ℤ → Prop) (σ1 : St) (z : ℕ) (x : St) : Prop :=
  RegBound okR okP x ∧ x.regs 300 = z ∧ x.regs 306 = 1 ∧ x.mem = σ1.mem ∧
    (∀ r, r ≠ 300 → r ≠ 306 → x.regs r = σ1.regs r) ∧ (∀ q, q ≠ 300 → x.ptrs q = σ1.ptrs q)

theorem expSub_spec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ)
    (Xok : (Vertex n → ℚ) → Prop) (ΛU : ℕ)
    (hU : ∀ x, Xok x → rationalLength (Alg.surrogateValue C s (Alg.edgeW C x)) ≤ ΛU)
    (hR : ∀ q : ℚ, rationalLength q ≤ 2 * expBoundL (Alg.expDegree n s) ΛU (csQ s) → okR q)
    (hP : ∀ z : ℤ, 0 ≤ z → z ≤ n → okP z) (hn : 1 ≤ n) :
    ExpSpec okR okP (expSub s) C s Xok (expCost n s) := by
  intro x hx σ1 hσ1 h200 h250
  set U := Alg.surrogateValue C s (Alg.edgeW C x) with hUdef
  set N := Alg.expDegree n s with hN
  have hBe : Num.expBound N U (csQ s) ≤ expBoundL N ΛU (csQ s) := expBound_le _ (hU x hx)
  have hRn : ∀ k : ℕ, k ≤ N → okR (k : ℝ) := fun k hk => by
    have h1 := Num.len_nat_le (N := N) U (csQ s) hk
    exact_mod_cast hR k (le_trans h1 (le_trans hBe (by omega)))
  have hkc : 1 ≤ kc1 s := by unfold kc1; omega
  have hnN : n ≤ N := by rw [hN, expDegree_eq]; nlinarith
  have hN5 : 5 ≤ N := by rw [hN, expDegree_eq]; omega
  -- stage 1
  have t1 : Triple (RegBound okR okP) (ops [.const 300 0, .const 306 1]) (· = σ1)
      (fun x => CntInv okR okP σ1 0 x ∧ x.ptrs 200 = n ∧ ∀ q ∈ ([] : List ℕ), x.ptrs q = 0) 2 := by
    refine Triple.ops fun σ hσ => ?_
    rw [hσ]
    have h0 := hRn 0 (Nat.zero_le _)
    have h1 := hRn 1 (by omega)
    push_cast at h0 h1
    have hok : OpsOK okR okP [.const 300 0, .const 306 1] σ1 := by
      simp only [OpsOK_cons, OpsOK_nil, WOK, and_true]; exact ⟨h0, h1⟩
    refine ⟨hσ1, hok, ⟨RegBound.run_ops _ hσ1 hok, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; simp
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]
    · rfl
    · intro r h1 h2; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]
    · intro q hq; rfl
    · exact h200
    · simp
  -- stage 2: the counting loop
  have t2 : Triple (RegBound okR okP) (forLoop 300 200 [] cntBody)
      (fun x => CntInv okR okP σ1 0 x ∧ x.ptrs 200 = n ∧ ∀ q ∈ ([] : List ℕ), x.ptrs q = 0)
      (fun x => CntInv okR okP σ1 n x ∧ PtrAt 300 200 [] (fun _ => 0) n n x)
      (n * (1 + 64 * 0 + 3) + 2) := by
    refine forLoop_spec (CntInv okR okP σ1) (by simp) (by simp) (by simp) (by omega)
      (fun z x y hy hr hm hp ⟨_, h300, h306, hmem, hreg, hptr⟩ =>
        ⟨hy, by rw [← hr]; exact h300, by rw [← hr]; exact h306, by rw [← hm]; exact hmem,
          fun r a b => by rw [← hr]; exact hreg r a b,
          fun q hq => by rw [← hp q (by simp) hq]; exact hptr q hq⟩)
      (fun z x h => h.1) (fun j hj => hP j (by omega) (by exact_mod_cast hj))
      (by simp) (fun z hz => ?_)
    refine Triple.ops fun σ ⟨⟨hb, h300, h306, hmem, hreg, hptr⟩, hpa⟩ => ?_
    have hv : okR (σ.regs 300 + σ.regs 306) := by
      rw [h300, h306]; exact_mod_cast hRn (z + 1) (by omega)
    have hok : OpsOK okR okP [.add 300 300 306] σ := by
      simp only [OpsOK_cons, OpsOK_nil, WOK, and_true]; exact hv
    refine ⟨hb, hok, ⟨RegBound.run_ops _ hb hok, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; rw [h300, h306]; push_cast; ring
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact h306
    · simpa using hmem
    · intro r h1 h2; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hreg r h1 h2
    · intro q hq; simpa using hptr q hq
    · simpa [PtrAt] using hpa
  -- stage 3
  have t3 : Triple (RegBound okR okP)
      (ops [.const 306 ((kc1 s : ℕ) : ℝ), .mul 300 300 306, .const 306 6, .mul 300 300 306,
        .const 306 ((s + 5 : ℕ) : ℝ), .add 300 300 306])
      (fun x => CntInv okR okP σ1 n x ∧ PtrAt 300 200 [] (fun _ => 0) n n x)
      (fun x => RegBound okR okP x ∧ x.regs 300 = (N : ℝ) ∧ x.mem = σ1.mem ∧
        (∀ r, r ≠ 300 → r ≠ 306 → x.regs r = σ1.regs r) ∧ (∀ q, q ≠ 300 → x.ptrs q = σ1.ptrs q)) 6 := by
    refine Triple.ops fun σ ⟨⟨hb, h300, h306, hmem, hreg, hptr⟩, hpa⟩ => ?_
    have hk1 : kc1 s ≤ N := by
      rw [hN, expDegree_eq]; nlinarith
    have e1 := hRn (kc1 s) hk1
    have e2 := hRn (n * kc1 s) (by rw [hN, expDegree_eq]; nlinarith)
    have e3 := hRn 6 (by rw [hN, expDegree_eq]; nlinarith)
    have e4 := hRn (n * kc1 s * 6) (by rw [hN, expDegree_eq]; omega)
    have e5 := hRn (s + 5) (by rw [hN, expDegree_eq]; omega)
    have e6 := hRn (n * kc1 s * 6 + (s + 5)) (by rw [hN, expDegree_eq])
    have hok : OpsOK okR okP [.const 306 ((kc1 s : ℕ) : ℝ), .mul 300 300 306, .const 306 6,
        .mul 300 300 306, .const 306 ((s + 5 : ℕ) : ℝ), .add 300 300 306] σ := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; rw [h300]
      refine ⟨e1, ?_, ?_, ?_, e5, ?_⟩
      · exact_mod_cast e2
      · exact_mod_cast e3
      · exact_mod_cast e4
      · exact_mod_cast e6
    refine ⟨hb, hok, ?_⟩
    · refine ⟨RegBound.run_ops _ hb hok, ?_, ?_, ?_, ?_⟩
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; rw [h300, hN, expDegree_eq]; push_cast; ring
      · simpa using hmem
      · intro r h1 h2; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hreg r h1 h2
      · intro q hq; simpa using hptr q hq
  -- stage 4: expUp
  have t4 : Triple (RegBound okR okP) (Num.expUp 250 300 301 302 303 304 305 251 (csQ s))
      (fun x => RegBound okR okP x ∧ x.regs 300 = (N : ℝ) ∧ x.mem = σ1.mem ∧
        (∀ r, r ≠ 300 → r ≠ 306 → x.regs r = σ1.regs r) ∧ (∀ q, q ≠ 300 → x.ptrs q = σ1.ptrs q))
      (fun σ => RegBound okR okP σ ∧ SubFr σ1 σ 251 (fun _ => False) ∧
        σ.regs 251 = (Alg.expUpper n s U : ℝ)) (7 * N + 9) := by
    intro σ ⟨hb, h300, hmem, hreg, hptr⟩
    have h250' : σ.regs 250 = (U : ℝ) := by rw [hreg 250 (by omega) (by omega), h250]
    obtain ⟨σ', t, e, ht, hres, -, hm', hp', hr'⟩ :=
      Num.expUp_exec (okR := okR) (okP := okP) (u := 250) (nR := 300) (cnt := 301) (jr := 302)
        (term := 303) (sum := 304) (one := 305) (res := 251) (by decide) (csQ s) U N h250' h300 hb
        (fun q hq => hR q (by omega))
    refine ⟨σ', t, e, ⟨Exec.finish e, ⟨fun r hr hr2 => ?_, fun q hq => ?_, fun k i _ hk => ?_⟩, ?_⟩, ht⟩
    · rw [hr' r (by omega) (by omega) (by omega) (by omega) (by omega) hr2,
        hreg r (by omega) (by omega)]
    · rw [hp', hptr q (by omega)]
    · rw [hm', hmem]
    · rw [hres, ← Num.expUp_expUpper n s U]; unfold csQ; push_cast; ring
  have tt := t1.seqs_cons (t2.seqs_cons (t3.seqs_cons (t4.seqs_cons
    (Triple.seqs_nil fun x h => h.1))))
  refine tt.conseq (fun _ h => h) (fun _ h => h) ?_
  unfold expCost; omega

end BG

end

end DetPermanentApprox.RAM

end

-- ===== Sol_BGLUE_evm =====
section

/-!
BGLUE (evaluation, math part): bounds on the enumeration values `enumSum`, `enumCov`
(nonnegative, at most `evVmax`, dyadic), `noEdgesQ C = false` for positive `C`, `1 ≤ m`, and the
length bound on the surrogate value `U` (by a synthetic run of RAMNUM's `numVal`).
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main DetPermanentApprox.Alg

noncomputable section

namespace BG

theorem ev_addr (k i : ℕ) : EV.addr k (i : ℤ) = addr k i := rfl

theorem ev_vtx (n z : ℕ) (h : z < 2 * n) : EV.vtx n z h = vtx n z h := rfl

theorem one_le_matrixDegree (s : ℕ) : 1 ≤ matrixDegree s :=
  (CVX.trunc_spec (degreeCutoff s) (Alg.TOP.one_le_degreeCutoff s) _ (Alg.TOP.eta_pos s)
    (Alg.TOP.eta_le_one s)).2.2

theorem noEdgesQ_false {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (hn : 1 ≤ n)
    (hC : ∀ i j, 0 < C i j) : noEdgesQ C = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [noEdgesQ, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_const] at h
  have := h ⟨0, hn⟩ ⟨0, hn⟩
  linarith [hC ⟨0, hn⟩ ⟨0, hn⟩]

section enum
variable {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → Fin n → ℚ) {B : ℝ} {E : ℕ}

theorem enumSum_bnd (hB : 0 ≤ B)
    (hw : ∀ i c, 0 ≤ (w i c : ℝ) ∧ (w i c : ℝ) ≤ B ∧ EV.IsDy E (w i c : ℝ)) :
    ∀ j r U, 0 ≤ (enumSum C w j r U : ℝ) ∧ (enumSum C w j r U : ℝ) ≤ (n * n * B) ^ j ∧
      EV.IsDy (j * E) (enumSum C w j r U : ℝ)
  | 0, r, U => by simp [enumSum, EV.IsDy.one]
  | j + 1, r, U => by
    have ih := fun r U => enumSum_bnd hB hw j r U
    simp only [enumSum, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_mul, Rat.cast_zero]
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · refine Finset.sum_nonneg fun c _ => ?_
        split_ifs
        · exact mul_nonneg (hw i c).1 (ih _ _).1
        · exact le_rfl
      · exact le_rfl
    · have hX : 0 ≤ ((n : ℝ) * n * B) ^ j := by positivity
      calc _ ≤ ∑ i : Fin n, ∑ c : Fin n, B * ((n : ℝ) * n * B) ^ j := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs
            · refine Finset.sum_le_sum fun c _ => ?_
              split_ifs
              · exact mul_le_mul (hw i c).2.1 (ih _ _).2.1 (ih _ _).1 hB
              · positivity
            · exact Finset.sum_nonneg fun _ _ => by positivity
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · refine EV.IsDy.sum _ fun i _ => ?_
      split_ifs
      · refine EV.IsDy.sum _ fun c _ => ?_
        split_ifs
        · exact ((hw i c).2.2.mul (ih _ _).2.2).mono (le_of_eq (by ring))
        · exact EV.IsDy.zero _
      · exact EV.IsDy.zero _

theorem enumCov_bnd (hB : 0 ≤ B)
    (hw : ∀ i c, 0 ≤ (w i c : ℝ) ∧ (w i c : ℝ) ≤ B ∧ EV.IsDy E (w i c : ℝ)) (z : Vertex n) :
    ∀ j r U, 0 ≤ (enumCov C w z j r U : ℝ) ∧ (enumCov C w z j r U : ℝ) ≤ j * (n * n * B) ^ j ∧
      EV.IsDy (j * E) (enumCov C w z j r U : ℝ)
  | 0, r, U => by simp [enumCov, EV.IsDy.zero]
  | j + 1, r, U => by
    have ih := fun r U => enumCov_bnd hB hw z j r U
    have ihS := fun r U => enumSum_bnd C w hB hw j r U
    simp only [enumCov, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_mul, Rat.cast_zero,
      Rat.cast_add]
    have hX : 0 ≤ ((n : ℝ) * n * B) ^ j := by positivity
    have key : ∀ (a : ℝ) (i c : Fin n) r U, 0 ≤ a → a ≤ ((n : ℝ) * n * B) ^ j →
        (w i c : ℝ) * (a + (enumCov C w z j r U : ℝ)) ≤ B * ((n : ℝ) * n * B) ^ j * (j + 1) := by
      intro a i c r U ha0 ha1
      have h2 := (ih r U).2.1
      have h3 := (ih r U).1
      calc _ ≤ B * (((n : ℝ) * n * B) ^ j + j * ((n : ℝ) * n * B) ^ j) :=
            mul_le_mul (hw i c).2.1 (add_le_add ha1 h2) (add_nonneg ha0 h3) hB
        _ = _ := by ring
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · refine Finset.sum_nonneg fun c _ => ?_
        split_ifs
        · exact mul_nonneg (hw i c).1 (add_nonneg (ihS _ _).1 (ih _ _).1)
        · exact mul_nonneg (hw i c).1 (add_nonneg le_rfl (ih _ _).1)
        · exact le_rfl
      · exact le_rfl
    · calc _ ≤ ∑ i : Fin n, ∑ c : Fin n, B * ((n : ℝ) * n * B) ^ j * (j + 1) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs
            · refine Finset.sum_le_sum fun c _ => ?_
              split_ifs
              · exact key _ i c _ _ (ihS _ _).1 (ihS _ _).2.1
              · exact key 0 i c _ _ le_rfl hX
              · positivity
            · exact Finset.sum_nonneg fun _ _ => by positivity
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
    · refine EV.IsDy.sum _ fun i _ => ?_
      split_ifs
      · refine EV.IsDy.sum _ fun c _ => ?_
        split_ifs
        · exact ((hw i c).2.2.mul (EV.IsDy.add (ihS _ _).2.2 (ih _ _).2.2)).mono
            (le_of_eq (by ring))
        · exact ((hw i c).2.2.mul (EV.IsDy.add (EV.IsDy.zero _) (ih _ _).2.2)).mono
            (le_of_eq (by ring))
        · exact EV.IsDy.zero _
      · exact EV.IsDy.zero _

end enum

/-- Length bound for the values written by RAMEVAL. -/
def Lev (n m e F : ℕ) : ℕ := EV.evV n m F + 2 * EV.evE m e + 2

theorem edgeW_props {n e F : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ)
    (hCd : ∀ i c, EV.DyEntry e F (C i c)) (hxd : ∀ v, EV.DyEntry e F (x v)) (i c : Fin n) :
    0 ≤ (edgeW C x i c : ℝ) ∧ (edgeW C x i c : ℝ) ≤ ((2 : ℝ) ^ F) ^ 3 ∧
      EV.IsDy (3 * e) (edgeW C x i c : ℝ) := by
  obtain ⟨a0, a1, a2⟩ := (hCd i c).props
  obtain ⟨b0, b1, b2⟩ := (hxd (Sum.inl i)).props
  obtain ⟨c0, c1, c2⟩ := (hxd (Sum.inr c)).props
  simp only [edgeW, Rat.cast_mul]
  have hF : (0 : ℝ) ≤ 2 ^ F := by positivity
  refine ⟨by positivity, ?_, ((a2.mul b2).mul c2).mono (le_of_eq (by ring))⟩
  calc _ ≤ (2 : ℝ) ^ F * 2 ^ F * 2 ^ F :=
        mul_le_mul (mul_le_mul a1 b1 b0 hF) c1 c0 (by positivity)
    _ = _ := by ring

/-- The enumeration values `M j`, `DM j` (`1 ≤ j ≤ m`) are admissible RAMEVAL outputs. -/
theorem enum_written {n m e F : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ)
    (hCd : ∀ i c, EV.DyEntry e F (C i c)) (hxd : ∀ v, EV.DyEntry e F (x v)) {j : ℕ}
    (hj : j ≤ m) :
    (0 ≤ (enumSum C (edgeW C x) j 0 ∅ : ℝ) ∧ (enumSum C (edgeW C x) j 0 ∅ : ℝ) ≤ EV.evVmax n m F ∧
      EV.IsDy (EV.evE m e) (enumSum C (edgeW C x) j 0 ∅ : ℝ)) ∧
    ∀ z, (0 ≤ (enumCov C (edgeW C x) z j 0 ∅ : ℝ) ∧
      (enumCov C (edgeW C x) z j 0 ∅ : ℝ) ≤ EV.evVmax n m F ∧
      EV.IsDy (EV.evE m e) (enumCov C (edgeW C x) z j 0 ∅ : ℝ)) := by
  set B : ℝ := ((2 : ℝ) ^ F) ^ 3
  have hB1 : 1 ≤ B := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hB0 : 0 ≤ B := by linarith
  have hw := edgeW_props C x hCd hxd
  set Y : ℝ := ((n : ℝ) + 1) ^ 2 * B
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hY1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hXY : (n : ℝ) * n * B ≤ Y := by
    have : (n : ℝ) * n ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hB0
  have hX0 : 0 ≤ (n : ℝ) * n * B := by positivity
  have hpow : ((n : ℝ) * n * B) ^ j ≤ Y ^ (m + 1) :=
    (pow_le_pow_left₀ hX0 hXY j).trans (pow_le_pow_right₀ hY1 (by omega))
  have hYm : 0 ≤ Y ^ (m + 1) := by positivity
  have hV : EV.evVmax n m F = Y ^ (m + 1) * (2 * m + 1) := rfl
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE : j * (3 * e) ≤ EV.evE m e := by
    unfold EV.evE; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨s0, s1, s2⟩ := enumSum_bnd C (edgeW C x) hB0 hw j 0 ∅
  refine ⟨⟨s0, ?_, s2.mono hE⟩, fun z => ?_⟩
  · rw [hV]; nlinarith
  · obtain ⟨c0, c1, c2⟩ := enumCov_bnd C (edgeW C x) hB0 hw z j 0 ∅
    refine ⟨c0, ?_, c2.mono hE⟩
    rw [hV]
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have hX' : 0 ≤ ((n : ℝ) * n * B) ^ j := by positivity
    calc _ ≤ (j : ℝ) * ((n : ℝ) * n * B) ^ j := c1
      _ ≤ (m : ℝ) * Y ^ (m + 1) := mul_le_mul hj' hpow hX' hm0
      _ ≤ _ := by nlinarith

/-- An admissible RAMEVAL output has rational length at most `Lev`. -/
theorem len_of_written {n m e F : ℕ} {q : ℚ} (h0 : 0 ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ EV.evVmax n m F)
    (hd : EV.IsDy (EV.evE m e) (q : ℝ)) : rationalLength q ≤ Lev n m e F := by
  obtain ⟨-, -, -, -, q', hq', hl⟩ := EV.written_length h0 h1 hd
  have : q' = q := by exact_mod_cast hq'
  rw [← this]; exact hl

theorem Lev_le_numBound (K : ℚ) (m Λ : ℕ) : Λ ≤ Num.numBound K m Λ := by
  unfold Num.numBound
  have : 1 ≤ 4 ^ (40 * (m + 1) ^ 2) := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

/-- Length bound on `U`: `numBound K m Lev`. -/
def LU (n s e F : ℕ) : ℕ :=
  Num.numBound (degreeCutoff s) (matrixDegree s) (Lev n (matrixDegree s) e F)

theorem surrogate_len {n e F : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (x : Vertex n → ℚ)
    (hn : 1 ≤ n) (hC : ∀ i j, 0 < C i j)
    (hCd : ∀ i c, EV.DyEntry e F (C i c)) (hxd : ∀ v, EV.DyEntry e F (x v)) :
    rationalLength (surrogateValue C s (edgeW C x)) ≤ LU n s e F := by
  set m := matrixDegree s
  set K := degreeCutoff s
  set M : ℕ → ℚ := fun j => enumSum C (edgeW C x) j 0 ∅
  set W : ℚ := totalW C (edgeW C x)
  have hm1 : 1 ≤ m := one_le_matrixDegree s
  have hML : ∀ j, 1 ≤ j → j ≤ m → rationalLength (M j) ≤ Lev n m e F := fun j _ hj => by
    obtain ⟨⟨a, b, c⟩, -⟩ := enum_written C x hCd hxd hj
    exact len_of_written a b c
  have hWL : rationalLength W ≤ Lev n m e F := by
    have := hML 1 le_rfl hm1
    simpa [M, W, EV.enumSum_one] using this
  let f : ℕ → ℝ := fun c => if c = Num.cW then (W : ℝ) else (M (c / 8 - 1) : ℝ)
  let σ : St := ⟨fun _ => 0, fun _ => 0, fun a => f a.toNat⟩
  have hinj : Injective (fun c : ℕ => (c : ℤ)) := fun a b h => by simpa using h
  obtain ⟨-, -, -, -, -, hl, -⟩ := Num.numVal_exec (okR := fun _ => True) (okP := fun _ => True)
    (fun c : ℕ => (c : ℤ)) hinj (q := 0) (r1 := 0) (r2 := 1) (by decide) K m M W (Lev n m e F)
    (σ := σ) ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
    (fun j h1 _ => by
      have e1 : Num.cM j ≠ Num.cW := by unfold Num.cM Num.cW; omega
      have e2 : Num.cM j / 8 - 1 = j := by unfold Num.cM; omega
      simp only [σ, f, Int.toNat_natCast, if_neg e1, e2])
    (by simp [σ, f]) hML hWL (fun _ _ => trivial) (fun _ _ => trivial)
  unfold surrogateValue
  rw [noEdgesQ_false C hn hC]
  exact hl

end BG

end

end DetPermanentApprox.RAM

end

-- ===== Sol_BGLUE_evc =====
section

/-!
BGLUE (evaluation, copy code): `stream dst k` copies `k` consecutive array elements, read
through pointer register 306 (which advances by one element per copy), into the cells `dst o`.
Scratch: real register 300, pointer register 301.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main DetPermanentApprox.Alg

noncomputable section

namespace BG

/-- Copy `mem[ptrs 306]` to cell `d`, then step pointer 306 by one array element. -/
def sblk (d : ℤ) : List RAMInstr :=
  [.load 300 306, .pset 301 d, .store 301 300] ++ List.replicate 64 (.pdec 306)

/-- Copy `k` consecutive elements to `dst 0, …, dst (k-1)`. -/
def stream (dst : ℕ → ℤ) : ℕ → List RAMInstr
  | 0 => []
  | k + 1 => stream dst k ++ sblk (dst k)

theorem stream_length (dst : ℕ → ℤ) : ∀ k, (stream dst k).length = 67 * k
  | 0 => rfl
  | k + 1 => by
    simp only [stream, List.length_append, stream_length dst k, sblk, List.length_replicate]
    simp; ring

theorem runOps_sblk (d : ℤ) (σ : St) : runOps (sblk d) σ =
    ⟨update σ.regs 300 (σ.mem (σ.ptrs 306)), update (update σ.ptrs 301 d) 306 (σ.ptrs 306 - 64),
      update σ.mem d (σ.mem (σ.ptrs 306))⟩ := by
  unfold sblk
  rw [runOps_append, runOps_pdec_rep]
  simp only [runOps_cons, runOps_nil, opEff_load, opEff_pset, opEff_store, St.mk_regs,
    St.mk_ptrs, St.mk_mem, update_self, update_of_ne (show (306 : ℕ) ≠ 301 by decide)]
  push_cast; rfl

theorem OpsOK_sblk {okR : ℝ → Prop} {okP : ℤ → Prop} (d : ℤ) (σ : St) (hd : okP d)
    (hP : ∀ j : ℕ, j ≤ 64 → okP (σ.ptrs 306 - j)) : OpsOK okR okP (sblk d) σ := by
  unfold sblk
  rw [OpsOK_append]
  refine ⟨by simp [WOK, hd], OpsOK_pdec_rep 306 64 _ fun j hj => ?_⟩
  simpa [update_of_ne (show (306 : ℕ) ≠ 301 by decide)] using hP j hj

theorem stream_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (dst : ℕ → ℤ) (P : ℤ) :
    ∀ (k : ℕ) (σ : St), σ.ptrs 306 = P →
    (∀ j : ℕ, j ≤ 64 * k → okP (P - j)) → (∀ o < k, okP (dst o)) →
    (∀ o o', o < k → o' < k → dst o = dst o' → o = o') →
    (∀ o o', o < k → o' < k → dst o ≠ P - 64 * o') →
    OpsOK okR okP (stream dst k) σ ∧
    (runOps (stream dst k) σ).ptrs 306 = P - 64 * k ∧
    (∀ q, q ≠ 306 → q ≠ 301 → (runOps (stream dst k) σ).ptrs q = σ.ptrs q) ∧
    (∀ r, r ≠ 300 → (runOps (stream dst k) σ).regs r = σ.regs r) ∧
    (∀ o < k, (runOps (stream dst k) σ).mem (dst o) = σ.mem (P - 64 * o)) ∧
    (∀ a, (∀ o < k, a ≠ dst o) → (runOps (stream dst k) σ).mem a = σ.mem a)
  | 0, σ, h306, _, _, _, _ => by
    refine ⟨trivial, by simp [stream, h306], fun _ _ _ => rfl, fun _ _ => rfl,
      fun o ho => absurd ho (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | k + 1, σ, h306, hP, hd, hinj, hsep => by
    obtain ⟨ok, p306, pq, rr, mo, ma⟩ := stream_spec dst P k σ h306
      (fun j hj => hP j (by omega)) (fun o ho => hd o (by omega))
      (fun o o' h1 h2 => hinj o o' (by omega) (by omega))
      (fun o o' h1 h2 => hsep o o' (by omega) (by omega))
    have hsrc : (runOps (stream dst k) σ).mem (P - 64 * k) = σ.mem (P - 64 * k) :=
      ma _ fun o ho e => hsep o k (by omega) (by omega) e.symm
    simp only [stream]
    rw [OpsOK_append, runOps_append, runOps_sblk]
    refine ⟨⟨ok, OpsOK_sblk _ _ (hd k (by omega)) fun j hj => ?_⟩, ?_, fun q h1 h2 => ?_,
      fun r hr => ?_, fun o ho => ?_, fun a ha => ?_⟩
    · rw [p306]
      have := hP (64 * k + j) (by omega)
      convert this using 1; push_cast; ring
    · simp only [update_self, p306]; push_cast; ring
    · simp only [update_of_ne h1, update_of_ne h2]; exact pq q h1 h2
    · simp only [update_of_ne hr]; exact rr r hr
    · simp only [p306]
      by_cases hok : o = k
      · subst hok; simp only [update_self, p306]; exact hsrc
      · rw [update_of_ne (fun e => hok (hinj o k (by omega) (by omega) e))]
        exact mo o (by omega)
    · simp only [update_of_ne (ha k (by omega))]
      exact ma a fun o ho => ha o (by omega)

end BG

end

end DetPermanentApprox.RAM

end

-- ===== Sol_BGLUE_evp =====
section

/-!
BGLUE (evaluation, program and first stages).

`evalSub s` (with `m = matrixDegree s`, `K = degreeCutoff s`):
1. pointer 316 := `n²` (nested counting loops, counters 310/311);
2. copy `C` (array 0, row-major) into array 6 (`mapLoop`, pointers 317–319, register 315);
3. pointer 406 := `n`, then RAMEVAL's `evalProg 400 400 6 2 8 9 m` (edge weights → array 7,
   `M` → array 8, `DM` → array 9; its registers and pointers live in `[400, 400+12(m+2))`);
4. copy `M j`, `W` into the numeric cells (array 10), run RAMNUM's `numVal`, load `U` into 250;
5. for each vertex `z < 2n`: copy `DM_·(z)`, `DW(z)` into the numeric cells, run `numDer`,
   store the result at index `z` of array 4.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main DetPermanentApprox.Alg

noncomputable section

namespace BG

/-- Cells of the numeric subprograms: array 10. -/
def ad (c : ℕ) : ℤ := addr 10 c

theorem ad_inj : Injective ad := fun a b h => by unfold ad addr at h; omega

/-- Pointer bound for `evalSub`. -/
def PBe (n m : ℕ) : ℤ := 64 * ((n : ℤ) + 8 * m + 26) ^ 2 + 200

theorem okP_of {okP : ℤ → Prop} {n m : ℕ} (hP : ∀ z : ℤ, |z| ≤ PBe n m → okP z) (z : ℤ)
    (h1 : -(12 + 64 * ((n : ℤ) * n + 2 * n * m + 8 * m + 24 + 2 * n)) ≤ z)
    (h2 : z ≤ (n : ℤ) * n + 2 * n) : okP z := by
  refine hP z (abs_le.2 ⟨?_, ?_⟩) <;> unfold PBe
  · nlinarith [(Nat.cast_nonneg n : (0 : ℤ) ≤ n), (Nat.cast_nonneg m : (0 : ℤ) ≤ m)]
  · nlinarith [(Nat.cast_nonneg n : (0 : ℤ) ≤ n), (Nat.cast_nonneg m : (0 : ℤ) ≤ m)]

theorem PB_le (n m : ℕ) : EV.PB n m ≤ PBe n m := by
  unfold EV.PB PBe
  nlinarith [(Nat.cast_nonneg n : (0 : ℤ) ≤ n), (Nat.cast_nonneg m : (0 : ℤ) ≤ m)]

/-- `n²` into pointer 316. -/
def sqLoop : Stmt := forLoop 310 200 [] (forLoop 311 200 [] (op (.pinc 316)))

/-- Copy array 0 into array 6 (`ptrs 316` elements). -/
def copyC : Stmt := mapLoop 317 316 [318, 319] 319 315 (op (.load 315 318))

def dstM (o : ℕ) : ℤ := ad (Num.cM (o + 1))
def dstDM (o : ℕ) : ℤ := ad (Num.cDM (o + 1))

/-- Copy `M_1..M_m` (array 8) and `W = M_1` into the numeric cells. -/
def preM (m : ℕ) : List RAMInstr :=
  .pset 306 (addr 8 0) :: (stream dstM m ++ .pset 306 (addr 8 0) :: stream (fun _ => ad Num.cW) 1)

/-- Copy `DM_1..DM_m` and `DW = DM_1` of the current vertex (pointer 305), advance 305. -/
def preD (m : ℕ) : List RAMInstr :=
  .pcopy 306 305 :: (stream dstDM m ++ .pcopy 306 305 ::
    (stream (fun _ => ad Num.cDW) 1 ++ List.replicate (64 * m) (.pdec 305)))

/-- Body of the vertex loop. -/
def vbody (K : ℚ) (m : ℕ) : Stmt :=
  seqs [ops (preD m), Num.numDer ad 302 300 301 K m,
    ops [.pset 303 (ad Num.cDout), .load 307 303, .store 304 307]]

/-- The evaluation subprogram. -/
def evalSub (s : ℕ) : Stmt :=
  seqs [seqs [op (.pset 316 0), sqLoop],
    seqs [ops [.pset 318 (addr 0 0), .pset 319 (addr 6 0)], copyC],
    seqs [op (.pcopy 406 200), EV.evalProg 400 400 6 2 8 9 (matrixDegree s)],
    seqs [ops (preM (matrixDegree s)), Num.numVal ad 302 300 301 (degreeCutoff s) (matrixDegree s),
      ops [.pset 303 (ad Num.cOut), .load 250 303, .pset 304 (addr 4 0), .pset 305 (addr 9 0)]],
    forLoop 310 201 [304] (vbody (degreeCutoff s) (matrixDegree s))]

theorem preM_length (m : ℕ) : (preM m).length = 67 * m + 69 := by
  simp only [preM, List.length_cons, List.length_append, stream_length]; try ring

theorem preD_length (m : ℕ) : (preD m).length = 131 * m + 69 := by
  simp only [preD, List.length_cons, List.length_append, stream_length, List.length_replicate]
  try ring

/-- Cost of one vertex iteration. -/
def vCost (m : ℕ) : ℕ := (131 * m + 69) + (450 * (m + 1) ^ 2 + (3 + 0))

/-- Explicit cost bound of `evalSub`. -/
def evalCost (n s : ℕ) : ℕ :=
  (1 + ((n * ((n * (1 + 64 * 0 + 3) + 2) + 64 * 0 + 3) + 2) + 0)) +
  ((2 + ((n * n * (1 + 64 * 2 + 4) + 2) + 0)) +
  ((1 + (EV.evCost n (matrixDegree s) + 0)) +
  (((67 * matrixDegree s + 69) + (450 * (matrixDegree s + 1) ^ 2 + (4 + 0))) +
  ((2 * n * (vCost (matrixDegree s) + 64 * 1 + 3) + 2) + 0))))

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-! ## Stage 1: `n²` -/

/-- Invariant of the outer counting loop. -/
def SqInv (okR : ℝ → Prop) (okP : ℤ → Prop) (σ1 : St) (n z : ℕ) (x : St) : Prop :=
  RegBound okR okP x ∧ x.regs = σ1.regs ∧ x.mem = σ1.mem ∧ x.ptrs 316 = (z * n : ℕ) ∧
    ∀ q, q ≠ 310 → q ≠ 311 → q ≠ 316 → x.ptrs q = σ1.ptrs q

/-- Invariant of the inner counting loop. -/
def SqInv' (okR : ℝ → Prop) (okP : ℤ → Prop) (σ1 : St) (n z k : ℕ) (x : St) : Prop :=
  RegBound okR okP x ∧ x.regs = σ1.regs ∧ x.mem = σ1.mem ∧ x.ptrs 316 = (z * n + k : ℕ) ∧
    x.ptrs 310 = z ∧ ∀ q, q ≠ 310 → q ≠ 311 → q ≠ 316 → x.ptrs q = σ1.ptrs q

theorem sq_spec {n : ℕ} (σ1 : St) (hσ1 : RegBound okR okP σ1) (h200 : σ1.ptrs 200 = n)
    (hP : ∀ j : ℕ, j ≤ n * n → okP j) :
    Triple (RegBound okR okP) (seqs [op (.pset 316 0), sqLoop]) (· = σ1)
      (fun x => SqInv okR okP σ1 n n x) (1 + ((n * ((n * (1 + 64 * 0 + 3) + 2) + 64 * 0 + 3) + 2) + 0)) := by
  have hPn : ∀ j : ℕ, j ≤ n → okP j := fun j hj => hP j (le_trans hj (by nlinarith))
  have t0 : Triple (RegBound okR okP) (op (.pset 316 0)) (· = σ1)
      (fun x => SqInv okR okP σ1 n 0 x ∧ x.ptrs 200 = n ∧ ∀ q ∈ ([] : List ℕ), x.ptrs q = 0) 1 := by
    refine Triple.op fun σ hσ => ?_
    rw [hσ]
    have hw : WOK okR okP (.pset 316 0) σ1 := by simpa [WOK] using hP 0 (Nat.zero_le _)
    refine ⟨hσ1, hw, ⟨hσ1.op_eff hw, rfl, rfl, by simp, fun q _ _ h => by simp [update_of_ne h]⟩,
      by simp [h200], by simp⟩
  have t1 : Triple (RegBound okR okP) sqLoop
      (fun x => SqInv okR okP σ1 n 0 x ∧ x.ptrs 200 = n ∧ ∀ q ∈ ([] : List ℕ), x.ptrs q = 0)
      (fun x => SqInv okR okP σ1 n n x ∧ PtrAt 310 200 [] (fun _ => 0) n n x)
      (n * ((n * (1 + 64 * 0 + 3) + 2) + 64 * 0 + 3) + 2) := by
    refine forLoop_spec (SqInv okR okP σ1 n) (by simp) (by simp) (by simp) (by omega)
      (fun z x y hy hr hm hp ⟨_, hreg, hmem, h316, hq⟩ =>
        ⟨hy, by rw [← hr]; exact hreg, by rw [← hm]; exact hmem,
          by rw [← hp 316 (by simp) (by omega)]; exact h316,
          fun q h1 h2 h3 => by rw [← hp q (by simp) h1]; exact hq q h1 h2 h3⟩)
      (fun z x h => h.1) hPn (by simp) (fun z hz => ?_)
    -- inner loop
    have tin : Triple (RegBound okR okP) (forLoop 311 200 [] (op (.pinc 316)))
        (fun x => SqInv' okR okP σ1 n z 0 x ∧ x.ptrs 200 = n ∧ ∀ q ∈ ([] : List ℕ), x.ptrs q = 0)
        (fun x => SqInv' okR okP σ1 n z n x ∧ PtrAt 311 200 [] (fun _ => 0) n n x)
        (n * (1 + 64 * 0 + 3) + 2) := by
      refine forLoop_spec (SqInv' okR okP σ1 n z) (by simp) (by simp) (by simp) (by omega)
        (fun k x y hy hr hm hp ⟨_, hreg, hmem, h316, h310, hq⟩ =>
          ⟨hy, by rw [← hr]; exact hreg, by rw [← hm]; exact hmem,
            by rw [← hp 316 (by simp) (by omega)]; exact h316,
            by rw [← hp 310 (by simp) (by omega)]; exact h310,
            fun q h1 h2 h3 => by rw [← hp q (by simp) h2]; exact hq q h1 h2 h3⟩)
        (fun k x h => h.1) hPn (by simp) (fun k hk => ?_)
      refine Triple.op fun σ ⟨⟨hb, hreg, hmem, h316, h310, hq⟩, hpa⟩ => ?_
      have hw : WOK okR okP (.pinc 316) σ := by
        simp only [WOK, h316]
        have := hP (z * n + k + 1) (by nlinarith)
        exact_mod_cast this
      refine ⟨hb, hw, ⟨hb.op_eff hw, hreg, hmem, ?_, ?_, fun q h1 h2 h3 => ?_⟩, ?_⟩
      · simp [h316]; ring
      · simp [h310]
      · simp [update_of_ne h3, hq q h1 h2 h3]
      · obtain ⟨p1, p2, -⟩ := hpa
        exact ⟨by simp [p1], by simp [p2], by simp⟩
    refine (tin.conseq (fun x ⟨⟨hb, hreg, hmem, h316, hq⟩, h310, h200', _⟩ =>
      ⟨⟨hb, hreg, hmem, by simpa using h316, h310, hq⟩, h200', by simp⟩)
      (fun x ⟨⟨hb, hreg, hmem, h316, h310, hq⟩, _, h200', _⟩ =>
      ⟨⟨hb, hreg, hmem, by rw [h316]; congr 1; ring, hq⟩, h310, h200', by simp⟩) le_rfl)
  exact (t0.seqs_cons (t1.seqs_cons (Triple.seqs_nil fun x h => h.1.1))).conseq
    (fun _ h => h) (fun _ h => h.1) le_rfl

/-! ## Stage 2: copy `C` into array 6 -/

/-- State after copying. -/
def CopyPost (okR : ℝ → Prop) (okP : ℤ → Prop) (σ1 : St) (n : ℕ) (x : St) : Prop :=
  RegBound okR okP x ∧ (∀ r, r ≠ 315 → x.regs r = σ1.regs r) ∧ (∀ q < 300, x.ptrs q = σ1.ptrs q) ∧
    x.mem = updMany σ1.mem 6 0 (fun z => σ1.mem (addr 0 z)) (n * n)

theorem copy_spec {n m : ℕ} (σ1 : St) (hP : ∀ z : ℤ, |z| ≤ PBe n m → okP z) :
    Triple (RegBound okR okP) (seqs [ops [.pset 318 (addr 0 0), .pset 319 (addr 6 0)], copyC])
      (fun x => SqInv okR okP σ1 n n x) (CopyPost okR okP σ1 n)
      (2 + ((n * n * (1 + 64 * 2 + 4) + 2) + 0)) := by
  refine Triple.ghost (R := fun _ x => CopyPost okR okP σ1 n x) (fun x0 hx0 => ?_) (fun _ _ _ h => h)
  obtain ⟨hb0, hreg0, hmem0, h316, hq0⟩ := hx0
  set x0' := runOps [.pset 318 (addr 0 0), .pset 319 (addr 6 0)] x0 with hx0'
  have hok : OpsOK okR okP [.pset 318 (addr 0 0), .pset 319 (addr 6 0)] x0 := by
    simp only [OpsOK_cons, OpsOK_nil, WOK, and_true]
    exact ⟨okP_of hP _ (by unfold addr; push_cast; nlinarith) (by unfold addr; nlinarith),
      okP_of hP _ (by unfold addr; push_cast; nlinarith) (by unfold addr; nlinarith)⟩
  have hb0' : RegBound okR okP x0' := RegBound.run_ops _ hb0 hok
  have N2 : (0 : ℤ) ≤ (n : ℤ) * n := by positivity
  have NM : (0 : ℤ) ≤ 2 * (n : ℤ) * m := by positivity
  have t0 : Triple (RegBound okR okP) (ops [.pset 318 (addr 0 0), .pset 319 (addr 6 0)])
      (· = x0) (· = x0') 2 :=
    Triple.ops fun σ hσ => by rw [hσ]; exact ⟨hb0, hok, rfl⟩
  have p318 : x0'.ptrs 318 = addr 0 0 := by simp [x0']
  have p319 : x0'.ptrs 319 = addr 6 0 := by simp [x0']
  have p316 : x0'.ptrs 316 = (n * n : ℕ) := by simp [x0', h316]
  have pq : ∀ q, q ≠ 318 → q ≠ 319 → x0'.ptrs q = x0.ptrs q := fun q h1 h2 => by
    simp [x0', update_of_ne h1, update_of_ne h2]
  have hmem' : x0'.mem = σ1.mem := by simp [x0', hmem0]
  have hreg' : x0'.regs = σ1.regs := by simp [x0', hreg0]
  have t1 := mapLoop_spec (okR := okR) (okP := okP) (cnt := 317) (hi := 316) (pout := 319)
    (rv := 315) (ps := [318, 319]) (body := op (.load 315 318)) (WB := (· = 315))
    (kout := 6) (o := 0) (N := n * n) (cb := 1) (f := fun z => σ1.mem (addr 0 z)) x0'
    (by decide) (by simp) (by simp) (by simp) (by omega) rfl hb0' (by rw [p316])
    (by rw [p319]) (fun j hj => okP_of hP _ (by omega) (by push_cast; omega))
    (fun q hq j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [p318]; exact okP_of hP _ (by unfold addr; push_cast; nlinarith) (by unfold addr; omega)
      · rw [p319]; exact okP_of hP _ (by unfold addr; push_cast; nlinarith) (by unfold addr; omega))
    (fun z hz σ' hσ' => by
      obtain ⟨hb, -, -, hps, -, hm⟩ := hσ'
      refine Triple.op fun σ hσ => ?_
      rw [hσ]
      refine ⟨hb, trivial, hb.op_eff trivial, ⟨rfl, rfl, fun r hr => by simp [update_of_ne hr]⟩, ?_⟩
      simp only [opEff_load, update_self]
      rw [hps 318 (by simp), p318, addr_add, hm, updMany_other_array (by norm_num) (by norm_num)
        (by norm_num), hmem', Nat.zero_add])
  refine (t0.seqs_cons (t1.seqs_cons (Triple.seqs_nil fun x h => h.1))).conseq (fun _ h => h)
    (fun x ⟨hb, hreg, _, _, hother, hm⟩ => ⟨hb, fun r hr => ?_, fun q hq => ?_, ?_⟩) le_rfl
  · rw [hreg r hr, hreg']
  · rw [hother q (by simp; omega) (by omega), pq q (by omega) (by omega),
      hq0 q (by omega) (by omega) (by omega)]
  · rw [hm, hmem']

/-! ## Stage 3: RAMEVAL -/

/-- State after RAMEVAL. -/
def EvPost (okR : ℝ → Prop) (okP : ℤ → Prop) {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ)
    (x : Vertex n → ℚ) (m : ℕ) (σ1 y : St) : Prop :=
  RegBound okR okP y ∧ (∀ r < 300, y.regs r = σ1.regs r) ∧ (∀ q < 300, y.ptrs q = σ1.ptrs q) ∧
    (∀ k i, k < 6 → y.mem (addr k i) = σ1.mem (addr k i)) ∧
    (∀ o < m, y.mem (addr 8 o) = (enumSum C (edgeW C x) (o + 1) 0 ∅ : ℝ)) ∧
    (∀ o < m, ∀ z (hz : z < 2 * n),
      y.mem (addr 9 (z * m + o)) = (enumCov C (edgeW C x) (vtx n z hz) (o + 1) 0 ∅ : ℝ))

theorem ev_spec {n m e F : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ)
    (hCd : ∀ i c, EV.DyEntry e F (C i c)) (hxd : ∀ v, EV.DyEntry e F (x v))
    (hR : ∀ v : ℝ, 0 ≤ v → v ≤ EV.evVmax n m F → EV.IsDy (EV.evE m e) v → okR v)
    (hP : ∀ z : ℤ, |z| ≤ PBe n m → okP z)
    (σ1 : St) (hC : CRep n 0 1 C σ1.mem) (hX : XRep n 2 x σ1.mem) (h200 : σ1.ptrs 200 = n) :
    Triple (RegBound okR okP) (seqs [op (.pcopy 406 200), EV.evalProg 400 400 6 2 8 9 m])
      (CopyPost okR okP σ1 n) (EvPost okR okP C x m σ1) (1 + (EV.evCost n m + 0)) := by
  refine Triple.ghost (R := fun _ y => EvPost okR okP C x m σ1 y) (fun x2 hx2 => ?_)
    (fun _ _ _ h => h)
  obtain ⟨hb2, hreg2, hptr2, hmem2⟩ := hx2
  set x2' := opEff (.pcopy 406 200) x2 with hx2'
  have hb2' : RegBound okR okP x2' := hb2.op_eff trivial
  have t0 : Triple (RegBound okR okP) (op (.pcopy 406 200)) (· = x2) (· = x2') 1 :=
    Triple.op fun σ hσ => by rw [hσ]; exact ⟨hb2, trivial, rfl⟩
  have tE : Triple (RegBound okR okP) (EV.evalProg 400 400 6 2 8 9 m) (· = x2')
      (EvPost okR okP C x m σ1) (EV.evCost n m) := by
    intro σ hσ
    rw [hσ]
    have hm2 : x2'.mem = updMany σ1.mem 6 0 (fun z => σ1.mem (addr 0 z)) (n * n) := by
      simp [x2', hmem2]
    obtain ⟨y, t, ex, ht, hb, -, hM, hDM, -, hmem, hptr, hreg⟩ :=
      EV.eval_exec (n := n) (m := m) (e := e) (F := F) (pb := 400) (rb := 400) (kC := 6) (kX := 2)
        (kM := 8) (kDM := 9) C x hR (fun z hz => hP z (hz.trans (PB_le n m))) hCd hxd
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb2'
        (by simp [x2', EV.preg, hptr2 200 (by norm_num), h200])
        (fun i c => by
          have hlt : i.val * n + c.val < n * n := by nlinarith [i.isLt, c.isLt]
          rw [show EV.addr 6 ((i.val : ℤ) * n + c.val) = addr 6 (0 + (i.val * n + c.val)) by
            simp [EV.addr, addr], hm2, updMany_addr hlt]
          exact (hC i c).1)
        (fun z hz => by
          rw [show EV.addr 2 (z : ℤ) = addr 2 z from rfl, hm2,
            updMany_other_array (by norm_num) (by norm_num) (by norm_num)]
          exact hX z hz)
    refine ⟨y, t, ex, ⟨hb, fun r hr => ?_, fun q hq => ?_, fun k i hk => ?_, fun o ho => ?_,
      fun o ho z hz => ?_⟩, ht⟩
    · rw [hreg r (Or.inl (by omega))]; simp [x2', hreg2 r (by omega)]
    · rw [hptr q (Or.inl (by omega))]
      simp [x2', update_of_ne (show q ≠ 406 by omega), hptr2 q hq]
    · have := hmem (addr k i) (fun ⟨i', c', _, _, h⟩ => by
          have := (EV.addr_inj (by omega) (by norm_num)).1 h; omega)
        (fun o _ => EV.not_mem_Rset_of (by norm_num) (by norm_num) (by omega) (by omega)
          (by omega) _)
      rw [this, hm2, updMany_other_array (by norm_num) (by omega) (by omega)]
    · exact hM o ho
    · have := hDM o ho z hz
      rw [show EV.addr 9 ((z : ℤ) * m + o) = addr 9 (z * m + o) by simp [EV.addr, addr]] at this
      exact this
  exact (t0.seqs_cons (tE.seqs_cons (Triple.seqs_nil fun x h => h.1)))

end BG

end

end DetPermanentApprox.RAM

end

-- ===== Sol_BGLUE_eva =====
section

/-!
BGLUE (evaluation, stage 4): copy `M`, `W` into the numeric cells, run `numVal`, load `U` into
register 250 and set up the vertex loop.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main DetPermanentApprox.Alg

noncomputable section

namespace BG

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-- Array 9 holds the covering sums `DM`. -/
def DMcells {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) (m : ℕ) (y : St) : Prop :=
  ∀ o < m, ∀ z (hz : z < 2 * n),
    y.mem (addr 9 (z * m + o)) = (enumCov C (edgeW C x) (vtx n z hz) (o + 1) 0 ∅ : ℝ)

/-- The numeric `M` cells hold `M_j`. -/
def MCells {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) (m : ℕ) (y : St) : Prop :=
  ∀ j, 1 ≤ j → j ≤ m → y.mem (ad (Num.cM j)) = (enumSum C (edgeW C x) j 0 ∅ : ℝ)

/-- Frame relative to the start state (`SubFr σ1 y 250 (· = 4)`). -/
def Fr1 (σ1 y : St) : Prop := SubFr σ1 y 250 (· = 4)

/-- Invariant of the vertex loop before vertex `z`. -/
def VInv (okR : ℝ → Prop) (okP : ℤ → Prop) {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ)
    (x : Vertex n → ℚ) (σ1 : St) (z : ℕ) (y : St) : Prop :=
  RegBound okR okP y ∧ y.ptrs 305 = addr 9 (z * matrixDegree s) ∧
    y.regs 250 = (surrogateValue C s (edgeW C x) : ℝ) ∧ MCells C x (matrixDegree s) y ∧
    DMcells C x (matrixDegree s) y ∧
    (∀ k (hk : k < 2 * n), k < z →
      y.mem (addr 4 k) = (surrogateDerivValue C s (edgeW C x) (vtx n k hk) : ℝ)) ∧ Fr1 σ1 y

theorem ad_ne_addr {k c i : ℕ} (hk : k < 10) : ad c ≠ addr k i := by
  unfold ad addr; omega

theorem addr_ne_ad {k c i : ℕ} (hk : k < 10) : addr k i ≠ ad c := (ad_ne_addr hk).symm

theorem okP_ad {okP : ℤ → Prop} {n m : ℕ} (hP : ∀ z : ℤ, |z| ≤ PBe n m → okP z) {c : ℕ}
    (hc : c < Num.NN m) : okP (ad c) := by
  have N2 : (0 : ℤ) ≤ (n : ℤ) * n := by positivity
  have NM : (0 : ℤ) ≤ 2 * (n : ℤ) * m := by positivity
  unfold Num.NN at hc
  exact okP_of hP _ (by unfold ad addr; omega) (by unfold ad addr; omega)

/-- Stage 4 (copy-in, `numVal`, set-up of the vertex loop). -/
theorem st4_spec {n e F : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (x : Vertex n → ℚ)
    (hn : 1 ≤ n) (hCpos : ∀ i j, 0 < C i j)
    (hCd : ∀ i c, EV.DyEntry e F (C i c)) (hxd : ∀ v, EV.DyEntry e F (x v))
    (hR : ∀ q : ℚ, rationalLength q ≤ LU n s e F → okR q)
    (hP : ∀ z : ℤ, |z| ≤ PBe n (matrixDegree s) → okP z) (σ1 : St)
    (h201 : σ1.ptrs 201 = 2 * n) :
    Triple (RegBound okR okP)
      (seqs [ops (preM (matrixDegree s)), Num.numVal ad 302 300 301 (degreeCutoff s) (matrixDegree s),
        ops [.pset 303 (ad Num.cOut), .load 250 303, .pset 304 (addr 4 0), .pset 305 (addr 9 0)]])
      (EvPost okR okP C x (matrixDegree s) σ1)
      (fun y => VInv okR okP C s x σ1 0 y ∧ y.ptrs 201 = (2 * n : ℕ) ∧
        ∀ q ∈ [304], y.ptrs q = addr 4 0)
      ((67 * matrixDegree s + 69) + (450 * (matrixDegree s + 1) ^ 2 + (4 + 0))) := by
  set m := matrixDegree s with hmdef
  set K := degreeCutoff s
  set w := edgeW C x
  have hm1 : 1 ≤ m := one_le_matrixDegree s
  have N2 : (0 : ℤ) ≤ (n : ℤ) * n := by positivity
  have NM : (0 : ℤ) ≤ 2 * (n : ℤ) * m := by positivity
  -- predicates
  let Fr0 : St → Prop := fun y => (∀ r < 300, y.regs r = σ1.regs r) ∧
    (∀ q < 300, y.ptrs q = σ1.ptrs q) ∧ (∀ k i, k < 6 → y.mem (addr k i) = σ1.mem (addr k i))
  let PA : St → Prop := fun y => RegBound okR okP y ∧ MCells C x m y ∧
    y.mem (ad Num.cW) = (totalW C w : ℝ) ∧ DMcells C x m y ∧ Fr0 y
  let PB : St → Prop := fun y => RegBound okR okP y ∧
    y.mem (ad Num.cOut) = (surrogateValue C s w : ℝ) ∧ MCells C x m y ∧ DMcells C x m y ∧ Fr0 y
  -- part A
  have tA : Triple (RegBound okR okP) (ops (preM m)) (EvPost okR okP C x m σ1) PA (67 * m + 69) := by
    rw [← preM_length]
    refine Triple.ops fun y ⟨hb, hreg, hptr, hmem, hM, hDM⟩ => ?_
    set a1 := opEff (.pset 306 (addr 8 0)) y
    have hsepM : ∀ o o', o < m → o' < m → dstM o ≠ addr 8 0 - 64 * o' := fun o o' _ _ => by
      unfold dstM ad addr Num.cM; omega
    obtain ⟨ok1, -, pq1, rr1, mo1, ma1⟩ := stream_spec (okR := okR) (okP := okP) dstM (addr 8 0) m a1
      (by simp [a1]) (fun j hj => okP_of hP _ (by unfold addr; omega) (by unfold addr; omega))
      (fun o ho => okP_ad hP (by unfold Num.cM Num.NN; omega))
      (fun o o' _ _ h => by unfold dstM at h; have := ad_inj h; unfold Num.cM at this; omega)
      hsepM
    set b1 := runOps (stream dstM m) a1
    set a2 := opEff (.pset 306 (addr 8 0)) b1
    obtain ⟨ok2, -, pq2, rr2, mo2, ma2⟩ := stream_spec (okR := okR) (okP := okP)
      (fun _ => ad Num.cW) (addr 8 0) 1 a2
      (by simp [a2]) (fun j hj => okP_of hP _ (by unfold addr; omega) (by unfold addr; omega))
      (fun o ho => okP_ad hP (by unfold Num.cW Num.NN; omega))
      (fun o o' h1 h2 _ => by omega)
      (fun o o' _ _ => by unfold ad addr Num.cW; omega)
    set b2 := runOps (stream (fun _ => ad Num.cW) 1) a2
    have hrun : runOps (preM m) y = b2 := by
      simp only [preM, runOps_cons, runOps_append]; rfl
    have hok : OpsOK okR okP (preM m) y := by
      simp only [preM, OpsOK_cons, OpsOK_append]
      refine ⟨okP_of hP _ (by unfold addr; omega) (by unfold addr; omega), ok1,
        okP_of hP _ (by unfold addr; omega) (by unfold addr; omega), ok2⟩
    -- memory of b2 in terms of y
    have mW : ∀ a, a ≠ ad Num.cW → b2.mem a = b1.mem a := fun a ha =>
      ma2 a fun o _ => ha
    have mA : ∀ a, (∀ c, a ≠ ad c) → b2.mem a = y.mem a := fun a ha => by
      rw [mW a (ha _), ma1 a fun o _ => ha _]; rfl
    have hbr := RegBound.run_ops _ hb hok
    refine ⟨hb, hok, ?_⟩
    rw [hrun] at hbr ⊢
    refine ⟨hbr, fun j h1 h2 => ?_, ?_, fun o ho z hz => ?_,
      fun r hr => ?_, fun q hq => ?_, fun k i hk => ?_⟩
    · have e1 : ad (Num.cM j) ≠ ad Num.cW := fun h => by
        have := ad_inj h; unfold Num.cM Num.cW at this; omega
      have e2 : ad (Num.cM j) = dstM (j - 1) := by unfold dstM; congr 2; omega
      rw [mW _ e1, e2, mo1 (j - 1) (by omega)]
      show y.mem _ = _
      rw [addr_add, Nat.zero_add, hM (j - 1) (by omega), Nat.sub_add_cancel h1]
    · have := mo2 0 (by omega)
      try simp only at this
      rw [this]
      show b1.mem (addr 8 0 - 64 * ((0 : ℕ) : ℤ)) = _
      rw [ma1 _ (fun o ho => by unfold dstM ad addr Num.cM; omega)]
      show y.mem _ = _
      rw [show addr 8 0 - 64 * ((0 : ℕ) : ℤ) = addr 8 0 by simp]
      simpa [EV.enumSum_one] using hM 0 (by omega)
    · rw [mA _ (fun c => addr_ne_ad (by norm_num))]; exact hDM o ho z hz
    · rw [rr2 r (by omega)]
      show b1.regs r = _
      rw [rr1 r (by omega)]; exact hreg r hr
    · rw [pq2 q (by omega) (by omega)]
      simp only [a2, opEff_pset, St.mk_ptrs, update_of_ne (show q ≠ 306 by omega)]
      rw [pq1 q (by omega) (by omega)]
      simp only [a1, opEff_pset, St.mk_ptrs, update_of_ne (show q ≠ 306 by omega)]
      exact hptr q hq
    · rw [mA _ (fun c => addr_ne_ad (by omega))]; exact hmem k i hk
  -- part B
  have hML : ∀ j, 1 ≤ j → j ≤ m → rationalLength (enumSum C w j 0 ∅) ≤ Lev n m e F :=
    fun j _ hj => by
      obtain ⟨⟨a, b, c⟩, -⟩ := enum_written C x hCd hxd hj
      exact len_of_written a b c
  have hWL : rationalLength (totalW C w) ≤ Lev n m e F := by
    have := hML 1 le_rfl hm1; rwa [EV.enumSum_one] at this
  have tB : Triple (RegBound okR okP) (Num.numVal ad 302 300 301 K m) PA PB (450 * (m + 1) ^ 2) := by
    intro y ⟨hb, hM, hW, hDM, hreg, hptr, hmem⟩
    obtain ⟨y', t, ex, ht, hout, -, hMp, -, hfr, hr', hp'⟩ :=
      Num.numVal_exec (okR := okR) (okP := okP) ad ad_inj (q := 302) (r1 := 300) (r2 := 301)
        (by decide) K m (fun j => enumSum C w j 0 ∅) (totalW C w) (Lev n m e F) hb hM hW hML hWL hR
        (fun c hc => okP_ad hP hc)
    refine ⟨y', t, ex, ⟨Exec.finish ex, ?_, fun j h1 h2 => ?_, fun o ho z hz => ?_,
      fun r hr => ?_, fun q hq => ?_, fun k i hk => ?_⟩, ht⟩
    · rw [hout]; unfold surrogateValue; rw [noEdgesQ_false C hn hCpos]
    · rw [hMp j h1 h2]; exact hM j h1 h2
    · rw [hfr _ (fun c => addr_ne_ad (by norm_num))]; exact hDM o ho z hz
    · rw [hr' r (by omega) (by omega)]; exact hreg r hr
    · rw [hp' q (by omega)]; exact hptr q hq
    · rw [hfr _ (fun c => addr_ne_ad (by omega))]; exact hmem k i hk
  -- part C
  have tC : Triple (RegBound okR okP)
      (ops [.pset 303 (ad Num.cOut), .load 250 303, .pset 304 (addr 4 0), .pset 305 (addr 9 0)]) PB
      (fun y => VInv okR okP C s x σ1 0 y ∧ y.ptrs 201 = (2 * n : ℕ) ∧
        ∀ q ∈ [304], y.ptrs q = addr 4 0) 4 := by
    refine Triple.ops fun y ⟨hb, hout, hM, hDM, hreg, hptr, hmem⟩ => ?_
    have hok : OpsOK okR okP [.pset 303 (ad Num.cOut), .load 250 303, .pset 304 (addr 4 0),
        .pset 305 (addr 9 0)] y := by
      simp only [OpsOK_cons, OpsOK_nil, WOK, and_true, true_and]
      exact ⟨okP_ad hP (by unfold Num.cOut Num.NN; omega),
        okP_of hP _ (by unfold addr; omega) (by unfold addr; omega),
        okP_of hP _ (by unfold addr; omega) (by unfold addr; omega)⟩
    refine ⟨hb, hok, ⟨RegBound.run_ops _ hb hok, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩, ?_, ?_⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; simp
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hout
    · intro j h1 h2; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hM j h1 h2
    · intro o ho z hz; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hDM o ho z hz
    · intro k hk hk0; omega
    · intro r hr hr2; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hreg r hr
    · intro q hq; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hptr q hq
    · intro k i hk _; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hmem k i hk
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; rw [hptr 201 (by norm_num), h201]; push_cast; ring
    · intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]
  exact tA.seqs_cons (tB.seqs_cons (tC.seqs_cons (Triple.seqs_nil fun y h => h.1.1)))

end BG

end

end DetPermanentApprox.RAM

end

-- ===== Sol_BGLUE_evs =====
section

/-!
BGLUE (evaluation, vertex loop and main theorem): `evalSub_spec` proves RAMOPT's `EvalSpec`
for the concrete `evalSub s`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main DetPermanentApprox.Alg

noncomputable section

namespace BG

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-- One iteration of the vertex loop. -/
theorem vbody_spec {n e F : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (x : Vertex n → ℚ)
    (hn : 1 ≤ n) (hCpos : ∀ i j, 0 < C i j)
    (hCd : ∀ i c, EV.DyEntry e F (C i c)) (hxd : ∀ v, EV.DyEntry e F (x v))
    (hR : ∀ q : ℚ, rationalLength q ≤ LU n s e F → okR q)
    (hP : ∀ z : ℤ, |z| ≤ PBe n (matrixDegree s) → okP z) (σ1 : St) (z : ℕ) (hz : z < 2 * n) :
    Triple (RegBound okR okP) (vbody (degreeCutoff s) (matrixDegree s))
      (fun y => VInv okR okP C s x σ1 z y ∧ PtrAt 310 201 [304] (fun _ => addr 4 0) (2 * n) z y)
      (fun y => VInv okR okP C s x σ1 (z + 1) y ∧
        PtrAt 310 201 [304] (fun _ => addr 4 0) (2 * n) z y)
      (vCost (matrixDegree s)) := by
  set m := matrixDegree s with hmdef
  set K := degreeCutoff s
  set w := edgeW C x
  set v := vtx n z hz
  have hm1 : 1 ≤ m := one_le_matrixDegree s
  have N2 : (0 : ℤ) ≤ (n : ℤ) * n := by positivity
  have NM : (0 : ℤ) ≤ 2 * (n : ℤ) * m := by positivity
  have hzm : (z : ℤ) * m + m ≤ 2 * n * m := by
    have h := Nat.mul_le_mul_right m (show z + 1 ≤ 2 * n by omega)
    have h' : (((z + 1) * m : ℕ) : ℤ) ≤ ((2 * n * m : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h'; linarith
  have hz0 : (0 : ℤ) ≤ (z : ℤ) * m := by positivity
  set P : ℤ := addr 9 (z * m) with hPdef
  have hPv : P = -11 - 64 * ((z : ℤ) * m) := by rw [hPdef]; unfold addr; push_cast; ring
  -- the per-vertex input predicate
  let PA : St → Prop := fun y => RegBound okR okP y ∧ y.ptrs 305 = addr 9 ((z + 1) * m) ∧
    y.regs 250 = (surrogateValue C s w : ℝ) ∧ MCells C x m y ∧ DMcells C x m y ∧
    (∀ j, 1 ≤ j → j ≤ m → y.mem (ad (Num.cDM j)) = (enumCov C w v j 0 ∅ : ℝ)) ∧
    y.mem (ad Num.cDW) = (degW C w v : ℝ) ∧
    (∀ k (hk : k < 2 * n), k < z →
      y.mem (addr 4 k) = (surrogateDerivValue C s w (vtx n k hk) : ℝ)) ∧ Fr1 σ1 y ∧
    PtrAt 310 201 [304] (fun _ => addr 4 0) (2 * n) z y
  let PB : St → Prop := fun y => RegBound okR okP y ∧ y.ptrs 305 = addr 9 ((z + 1) * m) ∧
    y.regs 250 = (surrogateValue C s w : ℝ) ∧ MCells C x m y ∧ DMcells C x m y ∧
    y.mem (ad Num.cDout) = (surrogateDerivValue C s w v : ℝ) ∧
    (∀ k (hk : k < 2 * n), k < z →
      y.mem (addr 4 k) = (surrogateDerivValue C s w (vtx n k hk) : ℝ)) ∧ Fr1 σ1 y ∧
    PtrAt 310 201 [304] (fun _ => addr 4 0) (2 * n) z y
  -- part A
  have tA : Triple (RegBound okR okP) (ops (preD m))
      (fun y => VInv okR okP C s x σ1 z y ∧ PtrAt 310 201 [304] (fun _ => addr 4 0) (2 * n) z y)
      PA (131 * m + 69) := by
    rw [← preD_length]
    refine Triple.ops fun y ⟨⟨hb, h305, h250, hM, hDM, h4, hfr⟩, hpa⟩ => ?_
    set a1 := opEff (.pcopy 306 305) y
    obtain ⟨ok1, -, pq1, rr1, mo1, ma1⟩ := stream_spec (okR := okR) (okP := okP) dstDM P m a1
      (by simp only [a1, opEff_pcopy, St.mk_ptrs, update_self]; exact h305) (fun j hj => okP_of hP _ (by omega) (by omega))
      (fun o ho => okP_ad hP (by unfold Num.cDM Num.NN; omega))
      (fun o o' _ _ h => by unfold dstDM at h; have := ad_inj h; unfold Num.cDM at this; omega)
      (fun o o' _ _ => by rw [hPv]; unfold dstDM ad addr Num.cDM; omega)
    set b1 := runOps (stream dstDM m) a1
    have b305 : b1.ptrs 305 = P := by
      rw [pq1 305 (by omega) (by omega)]
      simp only [a1, opEff_pcopy, St.mk_ptrs, update_of_ne (show (305 : ℕ) ≠ 306 by decide)]
      exact h305
    set a2 := opEff (.pcopy 306 305) b1
    obtain ⟨ok2, -, pq2, rr2, mo2, ma2⟩ := stream_spec (okR := okR) (okP := okP)
      (fun _ => ad Num.cDW) P 1 a2
      (by simp [a2, b305]) (fun j hj => okP_of hP _ (by omega) (by omega))
      (fun o ho => okP_ad hP (by unfold Num.cDW Num.NN; omega))
      (fun o o' h1 h2 _ => by omega)
      (fun o o' _ _ => by rw [hPv]; unfold ad addr Num.cDW; omega)
    set b2 := runOps (stream (fun _ => ad Num.cDW) 1) a2
    have c305 : b2.ptrs 305 = P := by
      rw [pq2 305 (by omega) (by omega)]; simp [a2, b305]
    have hrun : runOps (preD m) y =
        ⟨b2.regs, update b2.ptrs 305 (b2.ptrs 305 - ((64 * m : ℕ) : ℤ)), b2.mem⟩ := by
      simp only [preD, runOps_cons, runOps_append]
      exact runOps_pdec_rep 305 (64 * m) b2
    have hok : OpsOK okR okP (preD m) y := by
      simp only [preD, OpsOK_cons, OpsOK_append]
      refine ⟨trivial, ok1, trivial, ok2, OpsOK_pdec_rep 305 (64 * m) b2 fun j hj => ?_⟩
      rw [c305]; exact okP_of hP _ (by omega) (by omega)
    have mW : ∀ a, a ≠ ad Num.cDW → b2.mem a = b1.mem a := fun a ha => ma2 a fun o _ => ha
    have mA : ∀ a, (∀ c, a ≠ ad c) → b2.mem a = y.mem a := fun a ha => by
      rw [mW a (ha _), ma1 a fun o _ => ha _]; rfl
    have hbr := RegBound.run_ops _ hb hok
    refine ⟨hb, hok, ?_⟩
    rw [hrun] at hbr ⊢
    obtain ⟨hp310, hp201, hp304⟩ := hpa
    have hpq : ∀ q, q ≠ 305 → q ≠ 306 → q ≠ 301 →
        (St.mk b2.regs (update b2.ptrs 305 (b2.ptrs 305 - ((64 * m : ℕ) : ℤ))) b2.mem).ptrs q =
          y.ptrs q := fun q h1 h2 h3 => by
      simp only [St.mk_ptrs, update_of_ne h1]
      rw [pq2 q h2 h3]
      simp only [a2, opEff_pcopy, St.mk_ptrs, update_of_ne h2]
      rw [pq1 q h2 h3]
      simp only [a1, opEff_pcopy, St.mk_ptrs, update_of_ne h2]
    have hrr : ∀ r, r ≠ 300 → b2.regs r = y.regs r := fun r hr => by
      rw [rr2 r hr]; show b1.regs r = _; rw [rr1 r hr]; rfl
    refine ⟨hbr, ?_, ?_, fun j h1 h2 => ?_, fun o ho z' hz' => ?_, fun j h1 h2 => ?_, ?_,
      fun k hk hkz => ?_, ⟨fun r hr hr2 => ?_, fun q hq => ?_, fun k i hk hk4 => ?_⟩, ?_, ?_, ?_⟩
    · simp only [St.mk_ptrs, update_self, c305, P]
      unfold addr; push_cast; ring
    · simp only [St.mk_regs]; rw [hrr 250 (by norm_num)]; exact h250
    · simp only [St.mk_mem]
      rw [mW _ (fun h => by have := ad_inj h; unfold Num.cM Num.cDW at this; omega),
        ma1 _ (fun o _ h => by
          unfold dstDM at h; have := ad_inj h; unfold Num.cM Num.cDM at this; omega)]
      exact hM j h1 h2
    · simp only [St.mk_mem]
      rw [mA _ (fun c => addr_ne_ad (by norm_num))]; exact hDM o ho z' hz'
    · simp only [St.mk_mem]
      rw [mW _ (fun h => by have := ad_inj h; unfold Num.cDM Num.cDW at this; omega)]
      have e2 : ad (Num.cDM j) = dstDM (j - 1) := by unfold dstDM; congr 2; omega
      rw [e2, mo1 (j - 1) (by omega)]
      show y.mem _ = _
      rw [hPdef, addr_add, hDM (j - 1) (by omega) z hz, Nat.sub_add_cancel h1]
    · simp only [St.mk_mem]
      have := mo2 0 (by omega)
      rw [this]
      show b1.mem (P - 64 * ((0 : ℕ) : ℤ)) = _
      rw [ma1 _ (fun o ho => by rw [hPv]; unfold dstDM ad addr Num.cDM; omega)]
      show y.mem _ = _
      rw [show P - 64 * ((0 : ℕ) : ℤ) = addr 9 (z * m + 0) by simp [P]]
      rw [hDM 0 (by omega) z hz, ← EV.enumCov_one]
    · simp only [St.mk_mem]
      rw [mA _ (fun c => addr_ne_ad (by norm_num))]; exact h4 k hk hkz
    · simp only [St.mk_regs]; rw [hrr r (by omega)]; exact hfr.1 r hr hr2
    · rw [hpq q (by omega) (by omega) (by omega)]; exact hfr.2.1 q hq
    · simp only [St.mk_mem]
      rw [mA _ (fun c => addr_ne_ad (by omega))]; exact hfr.2.2 k i hk hk4
    · rw [hpq 310 (by omega) (by omega) (by omega)]; exact hp310
    · rw [hpq 201 (by omega) (by omega) (by omega)]; exact hp201
    · intro q hq; simp only [List.mem_singleton] at hq; subst hq
      rw [hpq 304 (by omega) (by omega) (by omega)]; exact hp304 304 (by simp)
  -- part B
  have hML : ∀ j, 1 ≤ j → j ≤ m → rationalLength (enumSum C w j 0 ∅) ≤ Lev n m e F :=
    fun j _ hj => by
      obtain ⟨⟨a, b, c⟩, -⟩ := enum_written C x hCd hxd hj
      exact len_of_written a b c
  have hDML : ∀ j, 1 ≤ j → j ≤ m → rationalLength (enumCov C w v j 0 ∅) ≤ Lev n m e F :=
    fun j _ hj => by
      obtain ⟨-, h⟩ := enum_written C x hCd hxd hj
      obtain ⟨a, b, c⟩ := h v
      exact len_of_written a b c
  have hDWL : rationalLength (degW C w v) ≤ Lev n m e F := by
    have := hDML 1 le_rfl hm1; rwa [EV.enumCov_one] at this
  have tB : Triple (RegBound okR okP) (Num.numDer ad 302 300 301 K m) PA PB (450 * (m + 1) ^ 2) := by
    intro y ⟨hb, h305, h250, hM, hDM, hDMj, hDW, h4, hfr, hpa⟩
    obtain ⟨y', t, ex, ht, hout, -, hMp, -, -, hfr', hr', hp'⟩ :=
      Num.numDer_exec (okR := okR) (okP := okP) ad ad_inj (q := 302) (r1 := 300) (r2 := 301)
        (by decide) K m (fun j => enumSum C w j 0 ∅) (fun j => enumCov C w v j 0 ∅) (degW C w v)
        (Lev n m e F) hb hM hDMj hDW hML hDML hDWL hR (fun c hc => okP_ad hP hc)
    obtain ⟨hp310, hp201, hp304⟩ := hpa
    refine ⟨y', t, ex, ⟨Exec.finish ex, by rw [hp' 305 (by omega)]; exact h305,
      by rw [hr' 250 (by omega) (by omega)]; exact h250, fun j h1 h2 => ?_, fun o ho z' hz' => ?_,
      ?_, fun k hk hkz => ?_, ⟨fun r hr hr2 => ?_, fun q hq => ?_, fun k i hk hk4 => ?_⟩, ?_, ?_,
      ?_⟩, ht⟩
    · rw [hMp j h1 h2]; exact hM j h1 h2
    · rw [hfr' _ (fun c => addr_ne_ad (by norm_num))]; exact hDM o ho z' hz'
    · rw [hout]; unfold surrogateDerivValue; rw [noEdgesQ_false C hn hCpos]
    · rw [hfr' _ (fun c => addr_ne_ad (by norm_num))]; exact h4 k hk hkz
    · rw [hr' r (by omega) (by omega)]; exact hfr.1 r hr hr2
    · rw [hp' q (by omega)]; exact hfr.2.1 q hq
    · rw [hfr' _ (fun c => addr_ne_ad (by omega))]; exact hfr.2.2 k i hk hk4
    · rw [hp' 310 (by omega)]; exact hp310
    · rw [hp' 201 (by omega)]; exact hp201
    · intro q hq
      have : q = 304 := by simpa using hq
      subst this
      rw [hp' 304 (by omega)]; exact hp304 304 hq
  -- part C
  have tC : Triple (RegBound okR okP) (ops [.pset 303 (ad Num.cDout), .load 307 303, .store 304 307])
      PB (fun y => VInv okR okP C s x σ1 (z + 1) y ∧
        PtrAt 310 201 [304] (fun _ => addr 4 0) (2 * n) z y) 3 := by
    refine Triple.ops fun y ⟨hb, h305, h250, hM, hDM, hout, h4, hfr, hpa⟩ => ?_
    obtain ⟨hp310, hp201, hp304⟩ := hpa
    have h304 : y.ptrs 304 = addr 4 z := by rw [hp304 304 (by simp), addr_add, Nat.zero_add]
    have hok : OpsOK okR okP [.pset 303 (ad Num.cDout), .load 307 303, .store 304 307] y := by
      simp only [OpsOK_cons, OpsOK_nil, WOK, and_true, true_and]
      exact okP_ad hP (by unfold Num.cDout Num.NN; omega)
    have hmem : ∀ a, (runOps [.pset 303 (ad Num.cDout), .load 307 303, .store 304 307] y).mem a =
        if a = addr 4 z then (surrogateDerivValue C s w v : ℝ) else y.mem a := by
      intro a
      simp only [runOps_cons, runOps_nil, opEff_pset, opEff_load, opEff_store, St.mk_regs,
        St.mk_ptrs, St.mk_mem, update_self, update_of_ne (show (304 : ℕ) ≠ 303 by decide), h304,
        hout, Function.update_apply]
    refine ⟨hb, hok, ⟨⟨RegBound.run_ops _ hb hok, ?_, ?_, fun j h1 h2 => ?_, fun o ho z' hz' => ?_,
      fun k hk hkz => ?_, ⟨fun r hr hr2 => ?_, fun q hq => ?_, fun k i hk hk4 => ?_⟩⟩, ?_, ?_, ?_⟩⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact h305
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact h250
    · rw [hmem, if_neg (ad_ne_addr (by norm_num))]; exact hM j h1 h2
    · rw [hmem, if_neg (addr_ne_of_ne_k (by norm_num) (by norm_num) (by norm_num))]
      exact hDM o ho z' hz'
    · rw [hmem]
      by_cases hkz' : k = z
      · subst hkz'; rw [if_pos rfl]
      · rw [if_neg (addr_ne_of_ne_i hkz')]; exact h4 k hk (by omega)
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hfr.1 r hr hr2
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hfr.2.1 q hq
    · rw [hmem, if_neg (addr_ne_of_ne_k (by omega) (by norm_num) hk4)]; exact hfr.2.2 k i hk hk4
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hp310
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hp201
    · intro q hq
      have : q = 304 := by simpa using hq
      subst this
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hp304 304 hq
  refine (tA.seqs_cons (tB.seqs_cons (tC.seqs_cons (Triple.seqs_nil fun y h => h.1.1)))).conseq
    (fun _ h => h) (fun _ h => h) ?_
  unfold vCost; omega

/-- **Main theorem.** The concrete `evalSub s` meets RAMOPT's `EvalSpec`, for nonnegative dyadic
data (`DyEntry e F`), a positive matrix and `n ≥ 1`; register values need only be rationals of
length `≤ LU n s e F`, pointers integers of absolute value `≤ PBe n m`. -/
theorem evalSub_spec {n e F : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ)
    (hn : 1 ≤ n) (hCpos : ∀ i j, 0 < C i j) (hCd : ∀ i c, EV.DyEntry e F (C i c))
    (hR : ∀ q : ℚ, rationalLength q ≤ LU n s e F → okR q)
    (hP : ∀ z : ℤ, |z| ≤ PBe n (matrixDegree s) → okP z) :
    EvalSpec okR okP (evalSub s) C s (fun x => ∀ v, EV.DyEntry e F (x v)) (evalCost n s) := by
  intro x hx σ1 hσ1 hCR hXR h200 h201
  set m := matrixDegree s with hmdef
  have N2 : (0 : ℤ) ≤ (n : ℤ) * n := by positivity
  have NM : (0 : ℤ) ≤ 2 * (n : ℤ) * m := by positivity
  have hRev : ∀ v : ℝ, 0 ≤ v → v ≤ EV.evVmax n m F → EV.IsDy (EV.evE m e) v → okR v :=
    fun v h0 h1 hd => by
      obtain ⟨-, -, -, -, q, hq, hl⟩ := EV.written_length h0 h1 hd
      rw [← hq]
      exact hR q (hl.trans (Lev_le_numBound _ _ _))
  have t1 := sq_spec (okR := okR) (okP := okP) σ1 hσ1 h200
    (fun j hj => okP_of hP _ (by omega) (by
      have : ((j : ℕ) : ℤ) ≤ ((n * n : ℕ) : ℤ) := by exact_mod_cast hj
      push_cast at this; omega))
  have t2 := copy_spec (okR := okR) (okP := okP) (m := m) σ1 hP
  have t3 := ev_spec (okR := okR) (okP := okP) C x hCd hx hRev hP σ1 hCR hXR h200
  have t4 := st4_spec C s x hn hCpos hCd hx hR hP σ1 h201
  have t5 : Triple (RegBound okR okP) (forLoop 310 201 [304] (vbody (degreeCutoff s) m))
      (fun y => VInv okR okP C s x σ1 0 y ∧ y.ptrs 201 = (2 * n : ℕ) ∧
        ∀ q ∈ [304], y.ptrs q = addr 4 0)
      (fun y => VInv okR okP C s x σ1 (2 * n) y ∧
        PtrAt 310 201 [304] (fun _ => addr 4 0) (2 * n) (2 * n) y)
      ((2 * n) * (vCost m + 64 * 1 + 3) + 2) :=
    forLoop_spec (VInv okR okP C s x σ1) (by simp) (by simp) (by simp) (by omega)
      (fun z y y' hy' hrg hm hp ⟨_, h305, h250, hM, hDM, h4, hfr⟩ =>
        ⟨hy', by rw [← hp 305 (by simp) (by omega)]; exact h305, by rw [← hrg]; exact h250,
          fun j h1 h2 => by rw [← hm]; exact hM j h1 h2,
          fun o ho z' hz' => by rw [← hm]; exact hDM o ho z' hz',
          fun k hk hkz => by rw [← hm]; exact h4 k hk hkz,
          ⟨fun r hr hr2 => by rw [← hrg]; exact hfr.1 r hr hr2,
            fun q hq => by rw [← hp q (by simp; omega) (by omega)]; exact hfr.2.1 q hq,
            fun k i hk hk4 => by rw [← hm]; exact hfr.2.2 k i hk hk4⟩⟩)
      (fun z y h => h.1)
      (fun j hj => okP_of hP _ (by omega) (by omega))
      (fun q hq j hj => by
        have : q = 304 := by simpa using hq
        subst this
        exact okP_of hP _ (by unfold addr; omega) (by unfold addr; omega))
      (fun z hz => vbody_spec C s x hn hCpos hCd hx hR hP σ1 z hz)
  refine (t1.seqs_cons (t2.seqs_cons (t3.seqs_cons (t4.seqs_cons (t5.seqs_cons
    (Triple.seqs_nil fun y h => h.1.1)))))).conseq (fun _ h => h)
    (fun y ⟨⟨hb, _, h250, _, _, h4, hfr⟩, _⟩ => ⟨hb, hfr, h250, fun k hk => h4 k hk hk⟩) le_rfl

end BG

end

end DetPermanentApprox.RAM

end

-- ===== Sol_BGLUE_glue =====
section

/-!
BGLUE: phase B with the concrete subprograms `evalSub s` and `expSub s` plugged in.
The only remaining assumptions are the `okR`/`okP` admissibility conditions, the per-round
`RoundOK` conditions, and the dyadic form (`DyEntry e F`) of the iterates `x`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function DetPermanentApprox.Main

noncomputable section

namespace BG

/-- Rational-length bound needed by `evalSub` and `expSub`. -/
def LB (n s e F : ℕ) : ℕ :=
  LU n s e F + 2 * expBoundL (Alg.expDegree n s) (LU n s e F) (csQ s)

theorem phaseB_concrete {okR : ℝ → Prop} {okP : ℤ → Prop} {n e F : ℕ}
    (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) {PB : ℕ} {GB : ℝ}
    (hn : 1 ≤ n) (hCpos : ∀ i j, 0 < C i j) (hCd : ∀ i j, EV.DyEntry e F (C i j))
    (hR : ∀ q : ℚ, rationalLength q ≤ LB n s e F → okR q)
    (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB) (hPBe : PBe n (matrixDegree s) ≤ PB)
    (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hXok : ∀ k < Alg.rounds n p s, ∀ v, EV.DyEntry e F ((trajectory C p s k).x v))
    (hOK : ∀ k < Alg.rounds n p s, RoundOK okR C p s (trajectory C p s k) GB)
    (hRc : ∀ k ≤ Alg.rounds n p s, okR ((Alg.rounds n p s - k : ℕ) : ℝ)) (hR0 : okR 0)
    (hR1 : okR 1) (hRv : okR (Alg.optValue C p s : ℝ))
    (hRk : okR ((3 * degreeCutoff s / 8 : ℚ) : ℝ)) (hRt : okR ((targetMarginal s : ℚ) : ℝ))
    (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hC0 : ∀ i j : Fin n, σ0.mem (addr 0 (i * n + j)) = (C i j : ℝ))
    (hp200 : σ0.ptrs 200 = n) (hp201 : σ0.ptrs 201 = 2 * n)
    (h208 : σ0.regs 208 = (Alg.rounds n p s : ℝ))
    (h209 : σ0.regs 209 = 2 ^ Alg.gradPrec n p s) (h210 : σ0.regs 210 = 1 / 2 ^ Alg.stepExp n p s)
    (h211 : σ0.regs 211 = 2 ^ (2 * Alg.boxInt n p s))
    (h212 : σ0.regs 212 = 1 / 2 ^ (2 * Alg.boxInt n p s)) :
    Triple (RegBound okR okP) (phaseBProg s (evalSub s) (expSub s)) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ σ.regs 223 = (Alg.optValue C p s : ℝ))
      (phaseBCost n p s (evalCost n s) (expCost n s) GB) := by
  have hPz : ∀ z : ℤ, |z| ≤ PB → okP z := fun z hz => hP z (abs_le.1 hz).1 (abs_le.1 hz).2
  have hEval := evalSub_spec (okR := okR) (okP := okP) C s hn hCpos hCd
    (fun q hq => hR q (by unfold LB; omega)) (fun z hz => hPz z (hz.trans hPBe))
  have hExp := expSub_spec (okR := okR) (okP := okP) C s (fun x => ∀ v, EV.DyEntry e F (x v))
    (LU n s e F) (fun x hx => surrogate_len C s x hn hCpos hCd hx)
    (fun q hq => hR q (by unfold LB; omega))
    (fun z h0 h1 => hP z (by omega) (by nlinarith)) hn
  exact phaseB_spec C p s hEval hExp hPB hP hXok hOK hRc hR0 hR1 hRv hRk hRt σ0 hσ0 hC0 hp200
    hp201 h208 h209 h210 h211 h212

end BG

end

end DetPermanentApprox.RAM

end


