-- Prove2me | Definitions.hex_5b.hex_46.Def_KCF_Sim_F
-- name    : KCF_Sim_F
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:40:54.678085+00:00
-- url     : https://prove2.me/theorems/5b462410-d30d-4929-82ef-9f69800566b8
-- title:
--   Preprocess, interpret, normalize: the composite program
-- statement:
--   The composite program first runs a statement program $S$ that writes an input $y$ (as the initial register file of a simulated machine) at address $b$, then interprets a given program $P$ on it, and finally emits the one-word answer $[1]$ if the simulated output is $[1]$, $[0]$ if it is $[0]$, and $[2]$ otherwise. This file proves that the composite program executes correctly, with cost equal to the preprocessing cost plus $(3|P|+40)(t+1)$ plus a constant, where $t$ is the number of simulated steps.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (randomized algorithms on the integer RAM, running time O*(T)), p. 8; used in the proof of Theorem 5.2 (k-coloring as a special case of k-list-coloring), p. 26.

import Mathlib
import Definitions.hex_81.hex_bb.Def_KCF_Sim_D
import Definitions.hex_64.hex_75.Def_KCF_Sim_E
import Definitions.hex_58.hex_f6.Def_KCF_RAM_Lib
import Definitions.hex_ad.hex_c8.Def_KCF_RAM_Top

open Classical

/-! # Running a decision program on a preprocessed input -/

namespace KColoringFaster.RAM
open CongruencyTU

/-- The decision read off a simulated output block `V0, V1, …`: `1` for `[1]`, `0` for `[0]`,
`2` otherwise. -/
def zOf (a b : ℤ) : ℤ := if a = 1 then (if b = 1 then 1 else if b = 0 then 0 else 2) else 2

/-- Normalize the simulated output (block at `base = R20`) into the one-word buffer at `24`. -/
def FIN : St := St.seqs [.asg 21 (.c 2),
  St.ifEq (.rd (.v 20)) (.c 1)
    (St.ifEq (.rd (.add (.v 20) (.c 1))) (.c 1) (.asg 21 (.c 1))
      (St.ifEq (.rd (.add (.v 20) (.c 1))) (.c 0) (.asg 21 (.c 0)) .skip)) .skip,
  .asg 19 (.c 24), .wr (.c 24) (.c 1), .wr (.c 25) (.v 21)]

theorem postS_mk (W : ℕ) (z : ℤ) (σ : ℕ → ℤ) (h1 : σ 19 = 24) (h2 : σ 24 = 1) (h3 : σ 25 = z)
    (hW : 64 < 2 ^ W) : PostS W [z] σ :=
  ⟨24, h1, by simp, by norm_num, by omega, by simp [h2], fun i hi => by
    simp at hi; subst hi; simpa using h3⟩

theorem FIN_ht (W base : ℕ) (V0 V1 : ℤ) (hb : 26 ≤ base) (hW : 2 * base + 100 < 2 ^ W) :
    SHT W FIN (fun σ => σ 20 = base ∧ σ base = V0 ∧ σ (base + 1) = V1) (PostS W [zOf V0 V1]) 200 := by
  apply SHT.of_wp (by decide) _ (by decide)
  rintro σ ⟨h20, h0, h1⟩
  have e1 : ((base : ℤ) + 1).toNat = base + 1 := by omega
  have e0 : ((base : ℤ)).toNat = base := by omega
  have hb1 : ((base : ℤ) + 1).natAbs < 2 ^ W := by omega
  have h64 : 64 < 2 ^ W := by omega
  have hP : ∀ z : ℤ, zOf V0 V1 = z → ∀ τ : ℕ → ℤ,
      PostS W [zOf V0 V1] (Function.update (Function.update (Function.update τ 19 24) 24 1) 25 z) := by
    intro z hz τ; rw [hz]
    exact postS_mk W z _ (by simp) (by simp) (by simp) h64
  have t24 : (24 : ℤ).toNat = 24 := rfl
  have t25 : (25 : ℤ).toNat = 25 := rfl
  simp (disch := omega) only [FIN, St.seqs, St.ifEq, wp, Ex.ok, Ex.eval, upd_ne, h20, e0, e1,
    h0, h1, Function.update_self, t24, t25]
  repeat' (first | apply And.intro | intro)
  all_goals first | omega | exact hb1 | exact hP _ (by unfold zOf; split_ifs <;> omega) _

/-- Prologue, transfer and a statement program. -/
theorem pre_ht (S : St) (x : List ℤ) (W T : ℕ) (Q : (ℕ → ℤ) → Prop) (hx : 1 ≤ x.length)
    (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W) (hS : SHT W S (PreS x) Q T) :
    HT W (.seq prologue (.seq (Code.ofList xfer) S.code))
      (fun r => InputAt x r ∧ AbsLe (2 ^ (bitSize x + 8)) r)
      (fun r => ∃ σ', Q σ' ∧ A16 σ' r) (proCost x.length + 3 + T) := by
  have hp := prologue_ht x (2 ^ (bitSize x + 8)) W hx (bound_M x) hM
  have hxf : HT W (Code.ofList xfer) (ProDone x) (PreS x) 3 := by
    apply HT.of_forall
    rintro r0 ⟨h10, h11, h12, hin, hz⟩
    have hb := HT.ops W xfer r0 (by simp [xfer, HT.isDet, isBasic])
      (by simp only [xfer, stepsOK_cons, stepsOK_nil, and_true]
          exact ⟨StepsOK.auto W _ _ (by simp), StepsOK.auto W _ _ (by simp),
            StepsOK.auto W _ _ (by simp)⟩)
    refine hb.post ?_
    rintro r rfl
    have hinB : inBase x.length = 16 * x.length + 64 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [xfer, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h10]
    · simp (disch := omega) only [xfer, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h11]
    · simp (disch := omega) only [xfer, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h12]
    · intro j hj
      simp (disch := omega) only [xfer, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      exact hin j hj
    · intro a ha
      simp (disch := omega) only [xfer, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      exact hz a ha
  have hmain : HT W S.code (PreS x) (fun r => ∃ σ', Q σ' ∧ A16 σ' r) T := by
    apply HT.of_forall
    intro r0 hr0
    exact (hS r0 hr0).pre (fun r e j _ => by rw [e])
  exact (hp.seq (hxf.seq hmain)).cost (by omega)

/-- Set up the interpreter registers: `R1 = 0` (pc), `R2 = |P| - 1`, `R3 = R20` (base). -/
def simInit (P : Program) : List Instr := [.const 1 0, .const 2 ((P.length : ℤ) - 1), .copy 3 20]

theorem simInit_ht (W : ℕ) (P : Program) (r0 : ℕ → ℤ) (hW : P.length + 1 < 2 ^ W) :
    HT W (Code.ofList (simInit P)) (fun r => r = r0)
      (fun r => r 1 = 0 ∧ r 2 = (P.length : ℤ) - 1 ∧ r 3 = r0 20 ∧
        ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 3 → r j = r0 j) 3 := by
  have hb := HT.ops W (simInit P) r0 (by simp [simInit, HT.isDet, isBasic])
    (by simp only [simInit, stepsOK_cons, stepsOK_nil, and_true]
        exact ⟨StepsOK.val W _ _ _ (by simp), StepsOK.val W _ _ _ (by omega),
          StepsOK.auto W _ _ (by simp)⟩)
  refine hb.post ?_
  rintro r rfl
  refine ⟨?_, ?_, ?_, fun j j1 j2 j3 => ?_⟩
  · simp (disch := omega) only [simInit, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
  · simp (disch := omega) only [simInit, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
  · simp (disch := omega) only [simInit, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
  · simp (disch := omega) only [simInit, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]

/-- After the preprocessing statement: the simulated input `y` sits at `base = R20`, zeros above. -/
def BuildPost (y : List ℤ) (base : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ 20 = base ∧ σ base = y.length ∧ (∀ j, j < y.length → σ (base + 1 + j) = y.getD j 0) ∧
    ∀ j, y.length < j → σ (base + j) = 0

/-- The composite program: preprocess with `S`, interpret `P`, normalize, emit. -/
def simCode (S : St) (P : Program) : Code :=
  .seq (.seq prologue (.seq (Code.ofList xfer) S.code))
    (.seq (Code.ofList (simInit P)) (.seq (SIM P) (.seq FIN.code emit)))

theorem simCode_run (S : St) (P : Program) (x y : List ℤ) (W TB M base : ℕ) (c : ℕ → Bool) (t : ℕ)
    (hx : 1 ≤ x.length) (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W)
    (hS : SHT W S (PreS x) (BuildPost y base) TB)
    (hiM : ∀ ins ∈ P, insMax ins ≤ M) (hPM : P.length + 1 ≤ M) (hb : 26 ≤ base) (hbM : base ≤ M)
    (h100 : 100 ≤ M) (hW : 4 * M + 4 < 2 ^ W)
    (hh : isHalted P ((step P noOracle (cs c 0))^[t] (initState y)) = true)
    (hbd : ∀ u ≤ t, ∀ j, (((step P noOracle (cs c 0))^[u] (initState y)).reg j).natAbs ≤ M) :
    ∃ m', Exec W c (simCode S P) (initMS x) m' ∧
      EmPost [zOf (((step P noOracle (cs c 0))^[t] (initState y)).reg 0)
        (((step P noOracle (cs c 0))^[t] (initState y)).reg 1)] m'.reg ∧
      m'.cost ≤ proCost x.length + 3 + TB + 3 + (3 * P.length + 40) * (t + 1) + 200 + emCost 1 := by
  set V := ((step P noOracle (cs c 0))^[t] (initState y)).reg with hV
  have hpre : InputAt x (initMS x).reg ∧ AbsLe (2 ^ (bitSize x + 8)) (initMS x).reg := by
    refine ⟨inputAt_init x, ?_⟩
    refine (absLe_of_allBnd (initMS_bnd x)).mono ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m1, e1, ⟨σ1, ⟨b20, b0, b1, bz⟩, hA1⟩, k1, c1⟩ := pre_ht S x W TB _ hx hM hS c (initMS x) hpre
  obtain ⟨m2, e2, ⟨r21, r22, r23, r2o⟩, k2, c2⟩ :=
    simInit_ht W P m1.reg (by omega) c m1 rfl
  have hR : SimR P base (initState y) m2.reg := by
    refine ⟨by rw [r21]; rfl, r22, by rw [r23, ← hA1 20 (by norm_num), b20], fun j => ?_⟩
    rw [r2o _ (by omega) (by omega) (by omega), ← hA1 _ (by omega)]
    simp only [initState]
    by_cases j0 : j = 0
    · subst j0; simpa using b0
    · rw [if_neg j0]
      by_cases hj : j - 1 < y.length
      · have := b1 (j - 1) hj; rw [show base + 1 + (j - 1) = base + j by omega] at this; exact this
      · rw [List.getD_eq_default _ _ (by omega)]; exact bz j (by omega)
  have hc2 : m2.coinsRead = 0 + (initState y).coinsRead := by
    rw [c2, c1]; rfl
  obtain ⟨m3, e3, ⟨f2, f3, fv⟩, c3, k3, fr3⟩ :=
    SIM_run (W := W) P base 0 M c hiM hPM (by omega) hbM hW t (initState y) m2 hh hbd hR hc2
  have h20 : m3.reg 20 = base := by
    rw [fr3 20 (by norm_num) (by omega), r2o 20 (by norm_num) (by norm_num) (by norm_num),
      ← hA1 20 (by norm_num), b20]
  have hfin := FIN_ht W base (V 0) (V 1) hb (by omega) m3.reg
    ⟨h20, by simpa using fv 0, fv 1⟩ c m3 (fun _ _ => rfl)
  obtain ⟨m4, e4, ⟨σ4, ⟨B, h19, hBl, h16, hBW, hB0, hbuf⟩, hA4⟩, k4, c4⟩ := hfin
  obtain ⟨m5, e5, hpost, k5, c5⟩ := emit_ht [zOf (V 0) (V 1)] W c m4
    ⟨B, by rw [← hA4 19 (by norm_num), h19], hBl, h16, hBW, by rw [← hA4 B h16, hB0],
      fun i hi => by rw [← hA4 (B + 1 + i) (by omega), hbuf i hi]⟩
  refine ⟨m5, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3 (.seq _ _ _ _ _ e4 e5))),
    hpost, ?_⟩
  have : (initMS x).cost = 0 := rfl
  simp only [List.length_singleton] at k5
  omega

end KColoringFaster.RAM


