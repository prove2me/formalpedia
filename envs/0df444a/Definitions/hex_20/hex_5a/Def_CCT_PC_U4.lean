-- Prove2me | Definitions.hex_20.hex_5a.Def_CCT_PC_U4
-- name    : CCT_PC_U4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:43:18.970218+00:00
-- url     : https://prove2.me/theorems/205a73dd-ec0f-56e4-b2f0-0c14df7d42f9
-- title:
--   Plain compilation of the flow-oracle reduction, support unit 4
-- statement:
--   Support unit 4 of the verified compilation of the rooted reduction into a plain word program, used to prove `compile_flow_oracle`: each oracle call is replaced by a nested run of a given fixed-pair flow program inside a dictionary-based virtual machine. It bundles the Lean modules `PCDW_6`, `PCD`, `PCE1`, `PCG4`, `PCG5`, `PCG3` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1 (Theorem 1.1: each oracle call replaced by a fixed-pair flow algorithm) and Section 4; verified plain-program implementation.

import Definitions.hex_59.hex_02.Def_CCT_PC_U3
import Theorems.hex_3e.hex_ad.Thm_ChenCapacityTerminals_Exact_global_candidate_optimal
import Definitions.hex_79.hex_a4.Def_ChenCapacityTerminals_Exact_FlowCompilation
import Theorems.hex_0e.hex_9d.Thm_ChenCapacityTerminals_Exact_exists_lawfulWordOracle
import Definitions.hex_72.hex_92.Def_ChenCapacityTerminals_Exact_RootedHeadline

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wrootedS (hW : 3 ≤ W) (S : List TrulySubcubicAPSP.Instr)
    (hPS : PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1)) (τ : IntegerQuery → ℕ) (τmax : ℕ)
    (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (r : ℕ) (A : St W)
    (time : ℕ) (tr : List IntegerQuery) (out : ℤ → BitVec W)
    (h0 : DInv J0 A (fun _ => 0) 0) (h1 : DInv J1 A (fun _ => 0) 0) (hDZ : pcdDZ A)
    (hN : A.v wN = BitVec.ofNat W G.n) (hM : A.v wM = BitVec.ofNat W G.arcs.length)
    (hL : A.v wL = BitVec.ofNat W (3 + 3 * G.arcs.length))
    (hT : A.v fT = BitVec.ofNat W (r + 1))
    (he : ∀ j, A.e j = BitVec.ofInt W ((inputWords G (some r)).getD j 0))
    (hr : WordRun P O 0 (loadWords W (inputWords G (some r))) time tr out)
    (hτ : ∀ Q ∈ tr, pcdSRun S W O Q (τ Q) ∧ τ Q ≤ τmax)
    (hbig : 300 * (6 * (3 + 3 * G.arcs.length + G.n + time) + τmax + 100) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (rootedBS S P) A t [] A' ∧
      (∀ v < G.n, A'.e (3 + 3 * G.arcs.length + v) = out ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)) ∧
      (∀ j : ℕ, ¬ (3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n) → A'.e j = A.e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time + 0) + 10) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time + 0) + 2) ^ 2) +
        pcdTraceCost S τ G.n tr := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  set m := G.arcs.length with hm
  set n := G.n with hn
  set L := 3 + 3 * m with hLd
  set Ntot := L + n + time + 0 with hNtot
  have hsm : 300 * (Ntot + 1) ≤ 2 ^ (W - 3) := by rw [hNtot]; omega
  have hLt : L < 2 ^ (W - 1) := by rw [hp1]; linarith
  set A1 := A.setv wMODE (A.v fT) with hA1
  have hM1 : A1.v wM = BitVec.ofNat W m := by simp [hA1, hM, show wM ≠ wMODE by decide]
  have hN1 : A1.v wN = BitVec.ofNat W n := by simp [hA1, hN, show wN ≠ wMODE by decide]
  have hL1 : A1.v wL = BitVec.ofNat W L := by simp [hA1, hL, show wL ≠ wMODE by decide]
  have he1 : ∀ j, A1.e j = BitVec.ofInt W ((inputWords G (some r)).getD j 0) := by simp [hA1, he]
  have hDZ1 : pcdDZ A1 := ⟨fun i => by rw [hA1, St.setv_a]; exact hDZ.1 i,
    fun i => by rw [hA1, St.setv_a]; exact hDZ.2 i⟩
  obtain ⟨t2, A2, E2, haX, he2, hv2, ha2, -, -, ht2⟩ :=
    wpassS (O := O) (by omega) S hPS τ τmax P hP hlen false aX (by decide) A1 m n
      (inputWords G (some r)) time tr out
      (vm_dinv_setv h0 _ (by decide) _) (vm_dinv_setv h1 _ (by decide) _) hM1 hN1 hL1
      (fun j hj => by rw [he1, inputWords_getD_ge _ _ _ hj]; simp)
      (hmap_of hW1 false A1 L _ (inputWords_length _ _) hLt
        (hws_fwd A1 G (some r) (some r) (by simp [hA1, hT, modeWord]; rw [← BitVec.ofInt_natCast]; push_cast; rfl) he1))
      hr hτ hDZ1 (vbound_of hW (by omega) (by omega))
  have hN2 : A2.v wN = BitVec.ofNat W n := by rw [hv2 _ (by decide), hN1]
  have hL2 : A2.v wL = BitVec.ofNat W L := by rw [hv2 _ (by decide), hL1]
  obtain ⟨t3, A3, E3, he3, ht3⟩ :=
    finishR_spec W O A2 n L hN2 hL2 (win_of hW (N := Ntot) (by omega) hsm) (by rw [hp1]; linarith)
  refine ⟨2 + (t2 + (t3 + 0)), A3,
    (HExec.seqs_cons' (HExec.mov _ _ _) (HExec.seqs_cons' (E2 : HExec O (passS S false aX P) _ _ _ _)
      (HExec.seqs_cons' E3 (HExec.seqs_nil _)))).cast rfl (by simp), ?_, ?_, ?_⟩
  · intro v hv
    rw [he3, if_pos ⟨by omega, by omega⟩, show L + v - L = v by omega, haX v hv]
  · intro j hj
    rw [he3, if_neg hj, he2]; simp [hA1]
  · generalize pcdTraceCost S τ n tr = TC at ht2 ⊢
    set S := (Nat.size Ntot + 2) ^ 2 with hS
    set Q := (KP P + 100000) * S with hQ
    have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hQ1 : 100000 * S ≤ Q := by rw [hQ, Nat.add_mul]; exact Nat.le_add_left _ _
    have b2 : t2 ≤ (2 * Ntot + 2) * Q + TC :=
      le_trans ht2 (Nat.add_le_add_right
        (Nat.mul_le_mul (by omega) (le_of_eq (by rw [hQ, hS, hNtot]; rfl))) _)
    have b3 : t3 ≤ (Ntot + 1) * Q := by
      have : (Ntot + 1) * 100 ≤ (Ntot + 1) * Q := Nat.mul_le_mul_left _ (by omega)
      omega
    have e1 : (5 * Ntot + 10) * Q = 5 * (Ntot * Q) + 10 * Q := by ring
    have e2 : (2 * Ntot + 2) * Q = 2 * (Ntot * Q) + 2 * Q := by ring
    have e3 : (Ntot + 1) * Q = Ntot * Q + Q := by ring
    rw [e1]; rw [e2] at b2; rw [e3] at b3
    generalize Ntot * Q = NQ at *
    omega

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem pcd_global (hW : 3 ≤ W) (S : List TrulySubcubicAPSP.Instr)
    (hPS : PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1)) (τ : IntegerQuery → ℕ) (τmax : ℕ)
    (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (hG : G.Valid)
    (time1 time2 : ℕ) (tr1 tr2 : List IntegerQuery) (out1 out2 : ℤ → BitVec W)
    (hr1 : WordRun P O 0 (loadWords W (inputWords G (some 0))) time1 tr1 out1)
    (hr2 : WordRun P O 0 (loadWords W (inputWords G.reverse (some 0))) time2 tr2 out2)
    (ho1 : ∀ v < G.n, (out1 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (ho2 : ∀ v < G.n, (out2 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (hτ : ∀ Q ∈ tr1 ++ tr2, pcdSRun S W O Q (τ Q) ∧ τ Q ≤ τmax)
    (hbig : 300 * (6 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + τmax + 100 +
      (G.arcs.map IntegerArc.capacity).sum) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (wrapS S P) (initSt W (inputWords G none)) t [] A' ∧
      (∀ j : ℕ, A'.e j = if 3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n then
          BitVec.ofNat W (if j - (3 + 3 * G.arcs.length) ∈
            (if sumIn G.arcs (wordShore out1 (3 + 3 * G.arcs.length) G.n) ≤
                sumOut G.arcs (wordShore out2 (3 + 3 * G.arcs.length) G.n)
              then wordShore out1 (3 + 3 * G.arcs.length) G.n
              else Finset.range G.n \ wordShore out2 (3 + 3 * G.arcs.length) G.n) then 1 else 0)
        else (initSt W (inputWords G none)).e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2000) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2) +
        pcdTraceCost S τ G.n (tr1 ++ tr2) := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  have hcs := Nat.zero_le (G.arcs.map IntegerArc.capacity).sum
  obtain ⟨t1, A1, E1, d0, d1, hN, hM, hL, hT, hD, he, ha, ht1⟩ :=
    whdr (O := O) hW (inputWords G none) G.n G.arcs.length 0
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp [modeWord])
      (by rw [hp1]; omega) (by rw [hp1]; omega) (by rw [hp1]; omega)
      (win_of hW (N := 0) (by omega) (by omega))
  have hDZ : pcdDZ A1 := ⟨fun i => by rw [ha 2 (by decide)]; rfl,
    fun i => by rw [ha 10 (by decide)]; rfl⟩
  obtain ⟨t2, A2, E2, he2, ht2⟩ :=
    wglobalS (O := O) hW S hPS τ τmax P hP hlen G hG A1 time1 time2 tr1 tr2 out1 out2 d0 d1 hDZ
      hN hM hL (fun j => by rw [he]; rfl) hr1 hr2 ho1 ho2 hτ hbig
  refine ⟨t1 + ((t2 + 1) + 0), A2,
    (HExec.seqs_cons' E1 (HExec.seqs_cons' (HExec.iteT _ _ _ _ _ _ _ (hD.mpr rfl) E2)
      (HExec.seqs_nil _))).cast rfl (by simp), ?_, ?_⟩
  · intro j; rw [he2 j, he]
  · set Q := (KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2
    have : 1000 ≤ 1990 * Q := by
      have : 1 ≤ Q := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      omega
    have e1 : (5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2000) * Q =
      (5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 10) * Q + 1990 * Q := by ring
    omega

theorem pcd_rooted (hW : 3 ≤ W) (S : List TrulySubcubicAPSP.Instr)
    (hPS : PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1)) (τ : IntegerQuery → ℕ) (τmax : ℕ)
    (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (r : ℕ) (hr : r < G.n)
    (time : ℕ) (tr : List IntegerQuery) (out : ℤ → BitVec W)
    (hrun : WordRun P O 0 (loadWords W (inputWords G (some r))) time tr out)
    (hτ : ∀ Q ∈ tr, pcdSRun S W O Q (τ Q) ∧ τ Q ≤ τmax)
    (hbig : 300 * (6 * (3 + 3 * G.arcs.length + G.n + time) + τmax + 100) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (wrapS S P) (initSt W (inputWords G (some r))) t [] A' ∧
      (∀ v < G.n, A'.e (3 + 3 * G.arcs.length + v) = out ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)) ∧
      (∀ j : ℕ, ¬ (3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n) →
        A'.e j = (initSt W (inputWords G (some r))).e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time + 0) + 2000) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time + 0) + 2) ^ 2) +
        pcdTraceCost S τ G.n tr := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  obtain ⟨t1, A1, E1, d0, d1, hN, hM, hL, hT, hD, he, ha, ht1⟩ :=
    whdr (O := O) hW (inputWords G (some r)) G.n G.arcs.length (r + 1)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp [modeWord])
      (by rw [hp1]; omega) (by rw [hp1]; omega) (by rw [hp1]; omega)
      (win_of hW (N := 0) (by omega) (by omega))
  have hDZ : pcdDZ A1 := ⟨fun i => by rw [ha 2 (by decide)]; rfl,
    fun i => by rw [ha 10 (by decide)]; rfl⟩
  obtain ⟨t2, A2, E2, hv2, hz2, ht2⟩ :=
    wrootedS (O := O) hW S hPS τ τmax P hP hlen G r A1 time tr out d0 d1 hDZ hN hM hL hT
      (fun j => by rw [he]; rfl) hrun hτ hbig
  refine ⟨t1 + ((t2 + 5) + 0), A2,
    (HExec.seqs_cons' E1 (HExec.seqs_cons' (HExec.iteF _ _ _ _ _ _ _
      (fun h => by have := hD.mp h; omega) E2) (HExec.seqs_nil _))).cast rfl (by simp), hv2,
    fun j hj => by rw [hz2 j hj, he], ?_⟩
  set Q := (KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time + 0) + 2) ^ 2
  have : 1000 ≤ 1990 * Q := by
    have : 1 ≤ Q := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  have e1 : (5 * (3 + 3 * G.arcs.length + G.n + time + 0) + 2000) * Q =
    (5 * (3 + 3 * G.arcs.length + G.n + time + 0) + 10) * Q + 1990 * Q := by ring
  omega

theorem pcd_insGood_of_hv {ins : WordInstruction} (h : HV.InsGood W ins) : InsGood W ins := by
  cases ins with
  | scalar i => cases i <;> exact h
  | flow a b => exact h

theorem pcd_KP_eq (P : WordProgram) : KP P = HV.KP P := rfl

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCE

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.HL
  TrulySubcubicAPSP

def plainIns : WordInstruction → Instr
  | .scalar i => i
  | .flow _ _ => .reject

def plainOf (P : WordProgram) : List Instr := P.map plainIns

theorem pce_getD (P : WordProgram) (pc : ℕ) (i : Instr) (h : P[pc]? = some (.scalar i)) :
    (plainOf P).getD pc .reject = i := by
  unfold plainOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl

theorem pce_exec {W : ℕ} {O : IntegerQuery → IntegerAnswer} (P : WordProgram) :
    ∀ {pc : ℕ} {m : ℤ → BitVec W} {time : ℕ} {tr : List IntegerQuery} {out : ℤ → BitVec W},
      WordRun P O pc m time tr out → tr = [] → exec (plainOf P) time pc m = some (true, out) := by
  intro pc m time tr out h
  induction h with
  | halt pc m h =>
    intro _
    simp only [exec, pce_getD P pc _ h]
  | scalar pc pc' m m' out time trace i h step rest ih =>
    intro htr
    have E := ih htr
    have hg := pce_getD P pc i h
    cases i with
    | one a =>
      simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      simp only [exec, hg]; exact E
    | add a b c =>
      simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      simp only [exec, hg]; exact E
    | sub a b c =>
      simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      simp only [exec, hg]; exact E
    | mul a b c =>
      simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      simp only [exec, hg]; exact E
    | load a b =>
      simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      simp only [exec, hg]; exact E
    | store a b =>
      simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      simp only [exec, hg]; exact E
    | bltz a l =>
      simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      simp only [exec, hg]; exact E
    | accept => simp [scalarNext] at step
    | reject => simp [scalarNext] at step
  | flow pc m out time trace request response h valid rest ih =>
    intro htr; simp at htr

theorem pce_hs {W : ℕ} (hW : 0 < W) {O : IntegerQuery → IntegerAnswer} {s : HS} (words : List ℤ)
    {t : ℕ} {A' : St W} (h : HExec O s (initSt W words) t [] A') :
    ∃ out, exec (plainOf (Stmt.prog hcfg s.compile)) (t + 1) 0 (loadWords W words) = some (true, out) ∧
      Rep out A' := by
  obtain ⟨m', hex, hrep⟩ := HExec.sim h _ (initSt_rep (W := W) words)
  have hrun := Stmt.prog_run hcfg hW hex
  exact ⟨m', pce_exec _ hrun rfl, hrep⟩

theorem pce_exec_mono {W : ℕ} (P : List Instr) :
    ∀ (t t' pc : ℕ) (m : ℤ → BitVec W) (r : Bool × (ℤ → BitVec W)), t ≤ t' →
      exec P t pc m = some r → exec P t' pc m = some r := by
  intro t
  induction t with
  | zero => intro t' pc m r _ h; simp [exec] at h
  | succ t ih =>
    intro t' pc m r ht h
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    have ht2 : t ≤ t'' := by omega
    simp only [exec] at h ⊢
    split at h
    all_goals first
      | exact ih _ _ _ _ ht2 h
      | exact h

theorem pce_out_e {W : ℕ} {out : ℤ → BitVec W} {A' : St W} (h : Rep out A') (n : ℕ) :
    out n = A'.e n := h.2.2 n

end ChenCapacityTerminals.Exact.PCE


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.PCG

open ChenCapacityTerminals.Exact TrulySubcubicAPSP

def plainT (S : List Instr) (P : WordProgram) : List Instr :=
  PCE.plainOf (HL.Stmt.prog HV.hcfg (HV.PCA.PCDW.wrapS S P).compile)

theorem pcg_global_plain {W : ℕ} {O : IntegerQuery → IntegerAnswer} (hW : 3 ≤ W) (S : List Instr)
    (hPS : HV.PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1)) (τ : IntegerQuery → ℕ) (τmax : ℕ)
    (P : WordProgram) (hPg : HV.PMag P < 2 ^ (W - 1)) (G : IntegerInput) (hG : G.Valid)
    (time1 time2 : ℕ) (tr1 tr2 : List IntegerQuery) (out1 out2 : ℤ → BitVec W)
    (hr1 : WordRun P O 0 (loadWords W (inputWords G (some 0))) time1 tr1 out1)
    (hr2 : WordRun P O 0 (loadWords W (inputWords G.reverse (some 0))) time2 tr2 out2)
    (hout1 : WordOutput G (some 0) out1) (hout2 : WordOutput G.reverse (some 0) out2)
    (hτ : ∀ Q ∈ tr1 ++ tr2, HV.PCA.pcdSRun S W O Q (τ Q) ∧ τ Q ≤ τmax)
    (hbig : 300 * (6 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + τmax + 100 +
      (G.arcs.map IntegerArc.capacity).sum) ≤ 2 ^ (W - 3)) :
    ∃ t : ℕ, t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2000) *
        ((HV.PCA.KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2) +
        HV.PCA.pcdTraceCost S τ G.n (tr1 ++ tr2) ∧
      PlainRun (plainT S P) W (t + 1 + (3 + 3 * G.arcs.length) + G.n) G none := by
  classical
  have hPg' := HV.pgood (W := W) P hPg
  have hL : ∀ md : Option ℕ, (inputWords G md).length = 3 + 3 * G.arcs.length :=
    fun md => HV.inputWords_length G md
  have ho1 : ∀ v < G.n, (out1 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1 := by
    have := hout1.1; simp only [hL] at this; exact this
  have ho2 : ∀ v < G.n, (out2 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1 := by
    have := hout2.1; simp only [HV.inputWords_length, HV.rev_len, HV.rev_n] at this; exact this
  obtain ⟨t, A', E, heA, htA⟩ := HV.PCA.PCDW.pcd_global (O := O) hW S hPS τ τmax P
    (fun ins hi => HV.PCA.PCDW.pcd_insGood_of_hv (hPg'.1 ins hi)) hPg'.2 G hG time1 time2 tr1 tr2
    out1 out2 hr1 hr2 ho1 ho2 hτ hbig
  obtain ⟨m', hex, hrep⟩ := PCE.pce_hs (by omega) (inputWords G none) E
  refine ⟨t, htA, t + 1, m', hex, ?_, by rw [hL]⟩

  have hn : 2 ≤ G.n := hG.1
  have hone : 1 < (2 : ℕ) ^ W := Nat.one_lt_two_pow (by omega)
  have hGV : G.network.Valid := by
    intro e he
    simp only [IntegerInput.network, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    have h := hG.2 e0 he0
    exact ⟨by simpa only [IntegerInput.network, Finset.mem_range] using h.1,
      by simpa only [IntegerInput.network, Finset.mem_range] using h.2, by positivity⟩
  have hzero : (0 : ℕ) ∈ G.network.vertices := by
    simp only [IntegerInput.network, Finset.mem_range]; omega
  set X := wordShore out1 (3 + 3 * G.arcs.length) G.n with hXd
  set Y := wordShore out2 (3 + 3 * G.arcs.length) G.n with hYd
  have hX : OptimalRoot G.network 0 X := by
    have := hout1.2; simp only [CorrectShore, hL] at this; exact this
  have hY : OptimalRoot (reverseNetwork G.network) 0 Y := by
    have := hout2.2
    simp only [CorrectShore, HV.inputWords_length, HV.rev_len, HV.rev_n,
      IntegerInput.reverse_network] at this
    exact this
  have hopt := global_candidate_optimal G.network 0 hzero hGV X Y hX hY
  set X' := if cut G.network X ≤ cut G.network (G.network.vertices \ Y) then X
    else G.network.vertices \ Y with hX'd
  have hc : (cut G.network X ≤ cut G.network (G.network.vertices \ Y)) ↔
      HV.sumIn G.arcs X ≤ HV.sumOut G.arcs Y := by
    rw [HV.cut_sumIn G hG, HV.cut_sumOut G hG, Nat.cast_le]
  have hvert : G.network.vertices = Finset.range G.n := rfl
  have hX'' : (if HV.sumIn G.arcs X ≤ HV.sumOut G.arcs Y then X else Finset.range G.n \ Y) = X' := by
    rw [hX'd]
    by_cases h : HV.sumIn G.arcs X ≤ HV.sumOut G.arcs Y
    · rw [if_pos h, if_pos (hc.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hc.mp h'))]; rfl
  have hval : ∀ v < G.n, m' ((3 + 3 * G.arcs.length + v : ℕ) : ℤ) =
      BitVec.ofNat W (if v ∈ X' then 1 else 0) := by
    intro v hv
    rw [PCE.pce_out_e hrep, heA, if_pos ⟨by omega, by omega⟩,
      show 3 + 3 * G.arcs.length + v - (3 + 3 * G.arcs.length) = v by omega, hX'']
  have hsub : X' ⊆ Finset.range G.n := by
    rw [hX'd]; split_ifs
    · exact hX.1.1
    · exact Finset.sdiff_subset
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [hL]
    rw [hval v hv]
    by_cases h : v ∈ X' <;> simp [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hone]
  · show OptimalGlobal G.network (wordShore m' (inputWords G none).length G.n)
    have hshore : wordShore m' (inputWords G none).length G.n = X' := by
      ext v
      simp only [wordShore, Finset.mem_filter, Finset.mem_range, hL]
      by_cases hv : v < G.n
      · simp only [hv, true_and]
        rw [hval v hv]
        by_cases h : v ∈ X' <;> simp [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hone]
      · have hnot : v ∉ X' := fun hm => by have := hsub hm; simp at this; omega
        simp [hv, hnot]
    rw [hshore]; exact hopt

end ChenCapacityTerminals.Exact.PCG


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.PCG

open ChenCapacityTerminals.Exact TrulySubcubicAPSP

theorem pcg_rooted_plain {W : ℕ} {O : IntegerQuery → IntegerAnswer} (hW : 3 ≤ W) (S : List Instr)
    (hPS : HV.PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1)) (τ : IntegerQuery → ℕ) (τmax : ℕ)
    (P : WordProgram) (hPg : HV.PMag P < 2 ^ (W - 1)) (G : IntegerInput) (r : ℕ) (hr : r < G.n)
    (time : ℕ) (tr : List IntegerQuery) (out : ℤ → BitVec W)
    (hrun : WordRun P O 0 (loadWords W (inputWords G (some r))) time tr out)
    (hout : WordOutput G (some r) out)
    (hτ : ∀ Q ∈ tr, HV.PCA.pcdSRun S W O Q (τ Q) ∧ τ Q ≤ τmax)
    (hbig : 300 * (6 * (3 + 3 * G.arcs.length + G.n + time) + τmax + 100) ≤ 2 ^ (W - 3)) :
    ∃ t : ℕ, t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time + 0) + 2000) *
        ((HV.PCA.KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time + 0) + 2) ^ 2) +
        HV.PCA.pcdTraceCost S τ G.n tr ∧
      PlainRun (plainT S P) W (t + 1 + (3 + 3 * G.arcs.length) + G.n) G (some r) := by
  have hPg' := HV.pgood (W := W) P hPg
  have hL : ∀ md : Option ℕ, (inputWords G md).length = 3 + 3 * G.arcs.length :=
    fun md => HV.inputWords_length G md
  obtain ⟨t, A', E, hvA, -, htA⟩ := HV.PCA.PCDW.pcd_rooted (O := O) hW S hPS τ τmax P
    (fun ins hi => HV.PCA.PCDW.pcd_insGood_of_hv (hPg'.1 ins hi)) hPg'.2 G r hr time tr out hrun hτ hbig
  obtain ⟨m', hex, hrep⟩ := PCE.pce_hs (by omega) (inputWords G (some r)) E
  refine ⟨t, htA, t + 1, m', hex, ?_, by rw [hL]⟩
  have heq : ∀ v < G.n, m' ((3 + 3 * G.arcs.length + v : ℕ) : ℤ) =
      out ((3 + 3 * G.arcs.length + v : ℕ) : ℤ) := fun v hv => by
    rw [PCE.pce_out_e hrep, hvA v hv]
  have hws : wordShore m' (inputWords G (some r)).length G.n =
      wordShore out (inputWords G (some r)).length G.n := by
    unfold wordShore; apply Finset.filter_congr; intro v hv
    rw [Finset.mem_range] at hv; rw [hL, heq v hv]
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [hL, heq v hv]; have := hout.1 v hv; simp only [hL] at this; exact this
  · show CorrectShore G (some r) (wordShore m' (inputWords G (some r)).length G.n)
    rw [hws]; exact hout.2

end ChenCapacityTerminals.Exact.PCG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCG

open ChenCapacityTerminals.Exact

theorem pcg_cost_le (S : List TrulySubcubicAPSP.Instr) (τ : IntegerQuery → ℕ) (n X : ℕ)
    (tr : List IntegerQuery)
    (hX : ∀ Q ∈ tr, HV.PCA.pcdX (τ Q) Q.graph.arcs.length Q.graph.n n ≤ X) :
    (HV.PCA.pcdTraceCost S τ n tr : ℝ) ≤
      (tr.map fun Q => ((2 * HV.PCA.pcdK S : ℕ) : ℝ) *
        ((τ Q : ℝ) + 4 + 3 * Q.graph.arcs.length + Q.graph.n + n + 64) *
        ((Nat.size X : ℝ) + 2) ^ 2).sum := by
  unfold HV.PCA.pcdTraceCost
  rw [Nat.cast_list_sum, List.map_map]
  apply List.sum_le_sum
  intro Q hQ
  simp only [Function.comp_apply]
  unfold HV.PCA.pcdCost
  have hs : Nat.size (HV.PCA.pcdX (τ Q) Q.graph.arcs.length Q.graph.n n) ≤ Nat.size X :=
    Nat.size_le_size (hX Q hQ)
  have hs' : ((Nat.size (HV.PCA.pcdX (τ Q) Q.graph.arcs.length Q.graph.n n) : ℝ) + 2) ^ 2 ≤
      ((Nat.size X : ℝ) + 2) ^ 2 := by
    have : (Nat.size (HV.PCA.pcdX (τ Q) Q.graph.arcs.length Q.graph.n n) : ℝ) ≤ Nat.size X := by
      exact_mod_cast hs
    gcongr
  push_cast
  have hK : (0 : ℝ) ≤ HV.PCA.pcdK S := by positivity
  have h1 : (τ Q : ℝ) + 4 * Q.graph.arcs.length + 2 * Q.graph.n + n + 64 ≤
      2 * ((τ Q : ℝ) + 4 + 3 * Q.graph.arcs.length + Q.graph.n + n + 64) := by
    have : (0 : ℝ) ≤ τ Q := by positivity
    have : (0 : ℝ) ≤ Q.graph.arcs.length := by positivity
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  have h0 : (0 : ℝ) ≤ (τ Q : ℝ) + 4 * Q.graph.arcs.length + 2 * Q.graph.n + n + 64 := by positivity
  calc (HV.PCA.pcdK S : ℝ) * ((τ Q : ℝ) + 4 * Q.graph.arcs.length + 2 * Q.graph.n + n + 64) *
        ((Nat.size (HV.PCA.pcdX (τ Q) Q.graph.arcs.length Q.graph.n n) : ℝ) + 2) ^ 2
      ≤ (HV.PCA.pcdK S : ℝ) * (2 * ((τ Q : ℝ) + 4 + 3 * Q.graph.arcs.length + Q.graph.n + n + 64)) *
        ((Nat.size X : ℝ) + 2) ^ 2 := by gcongr
    _ = _ := by ring

end ChenCapacityTerminals.Exact.PCG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCM

open ChenCapacityTerminals.Exact

theorem pcm_exec_succ (P : List TrulySubcubicAPSP.Instr) {W : ℕ} :
    ∀ (t pc : ℕ) (m : ℤ → BitVec W) (x : Bool × (ℤ → BitVec W)),
      TrulySubcubicAPSP.exec P t pc m = some x → TrulySubcubicAPSP.exec P (t + 1) pc m = some x := by
  intro t
  induction t with
  | zero => intro pc m x h; simp [TrulySubcubicAPSP.exec] at h
  | succ t ih =>
    intro pc m x h
    rw [TrulySubcubicAPSP.exec] at h ⊢
    cases hI : P.getD pc .reject <;> rw [hI] at h <;> simp only at h ⊢ <;> first | exact ih _ _ _ h | exact h

theorem pcm_exec_mono (P : List TrulySubcubicAPSP.Instr) {W : ℕ} (pc : ℕ) (m : ℤ → BitVec W)
    (x : Bool × (ℤ → BitVec W)) (t : ℕ) (h : TrulySubcubicAPSP.exec P t pc m = some x) :
    ∀ k, TrulySubcubicAPSP.exec P (t + k) pc m = some x := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih => rw [← Nat.add_assoc]; exact pcm_exec_succ P _ _ _ _ ih

theorem pcm_exec_det (P : List TrulySubcubicAPSP.Instr) {W : ℕ} (pc : ℕ) (m : ℤ → BitVec W)
    (x y : Bool × (ℤ → BitVec W)) (t s : ℕ) (hx : TrulySubcubicAPSP.exec P t pc m = some x)
    (hy : TrulySubcubicAPSP.exec P s pc m = some y) : x = y := by
  rcases le_total t s with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pcm_exec_mono P pc m x t hx k] at hy; exact Option.some.inj hy
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pcm_exec_mono P pc m y s hy k] at hx; exact (Option.some.inj hx).symm

def decodeAns {W : ℕ} (Q : IntegerQuery) (m : ℤ → BitVec W) : IntegerAnswer :=
  ⟨(List.range Q.graph.arcs.length).map (fun i => (m ((queryWords Q).length + i : ℕ)).toNat),
    (Finset.range Q.graph.n).filter (fun v =>
      (m ((queryWords Q).length + Q.graph.arcs.length + v : ℕ)).toNat = 1)⟩

theorem pcm_decode_correct {W : ℕ} (Q : IntegerQuery) (m : ℤ → BitVec W)
    (h : FlowWordOutput Q m) : (decodeAns Q m).Correct Q := by
  obtain ⟨A, hA, hf, hs⟩ := h
  have : decodeAns Q m = A := by
    cases A; simp only [decodeAns] at *; rw [hf, hs]
  rw [this]; exact hA

def SolverRun (S : List TrulySubcubicAPSP.Instr) (W : ℕ) (Q : IntegerQuery) (ticks : ℕ)
    (m : ℤ → BitVec W) : Prop :=
  TrulySubcubicAPSP.exec S ticks 0 (TrulySubcubicAPSP.loadWords W (queryWords Q)) = some (true, m) ∧
    FlowWordOutput Q m

noncomputable def oracleS (S : List TrulySubcubicAPSP.Instr) (W : ℕ) (Q : IntegerQuery) :
    IntegerAnswer := by
  classical
  exact if h : ∃ p : ℕ × (ℤ → BitVec W), SolverRun S W Q p.1 p.2 then decodeAns Q h.choose.2
    else exists_lawfulWordOracle.choose Q

theorem pcm_oracleS_lawful (S : List TrulySubcubicAPSP.Instr) (W : ℕ) :
    LawfulWordOracle (oracleS S W) := by
  classical
  intro Q hQ
  unfold oracleS
  split_ifs with h
  · exact pcm_decode_correct Q _ h.choose_spec.2
  · exact exists_lawfulWordOracle.choose_spec Q hQ

theorem pcm_oracleS_eq (S : List TrulySubcubicAPSP.Instr) (W : ℕ) (Q : IntegerQuery) (ticks : ℕ)
    (m : ℤ → BitVec W) (h : SolverRun S W Q ticks m) : oracleS S W Q = decodeAns Q m := by
  classical
  have hex : ∃ p : ℕ × (ℤ → BitVec W), SolverRun S W Q p.1 p.2 := ⟨(ticks, m), h⟩
  unfold oracleS
  rw [dif_pos hex]
  have := pcm_exec_det S 0 _ _ _ _ _ hex.choose_spec.1 h.1
  have hm : hex.choose.2 = m := by
    have := congrArg Prod.snd this; simpa using this
  rw [hm]

theorem pcm_plain_solver (S : List TrulySubcubicAPSP.Instr) (W time : ℕ) (Q : IntegerQuery)
    (h : PlainFlowRun S W time Q) :
    ∃ ticks m, SolverRun S W Q ticks m ∧
      time = ticks + (queryWords Q).length + Q.graph.n + Q.graph.arcs.length := by
  obtain ⟨ticks, m, h1, h2, h3⟩ := h
  exact ⟨ticks, m, ⟨h1, h2⟩, h3⟩

end ChenCapacityTerminals.Exact.PCM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCG

open ChenCapacityTerminals.Exact TrulySubcubicAPSP

theorem pcg_trace_valid (P : WordProgram) (O : IntegerQuery → IntegerAnswer) {W : ℕ}
    {pc : ℕ} {m : ℤ → BitVec W} {time : ℕ} {tr : List IntegerQuery} {out : ℤ → BitVec W}
    (h : WordRun P O pc m time tr out) : ∀ Q ∈ tr, Q.Valid := by
  induction h with
  | halt => intro Q hQ; simp at hQ
  | scalar _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | flow _ _ _ _ _ _ _ _ valid _ ih =>
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact valid
    · exact ih Q hQ

noncomputable def pcgTau (S : List Instr) (W : ℕ) (Q : IntegerQuery) : ℕ := by
  classical
  exact if h : ∃ t, ∃ m : ℤ → BitVec W, exec S t 0 (loadWords W (queryWords Q)) = some (true, m)
    then Nat.find h else 0

theorem pcg_tau (S : List Instr) (W time : ℕ) (Q : IntegerQuery) (h : PlainFlowRun S W time Q) :
    pcgTau S W Q ≤ time ∧ HV.PCA.pcdSRun S W (PCM.oracleS S W) Q (pcgTau S W Q) := by
  classical
  obtain ⟨ticks, m, hsr, htime⟩ := PCM.pcm_plain_solver S W time Q h
  have hex : ∃ t, ∃ m : ℤ → BitVec W, exec S t 0 (loadWords W (queryWords Q)) = some (true, m) :=
    ⟨ticks, m, hsr.1⟩
  have hdef : pcgTau S W Q = Nat.find hex := by
    unfold pcgTau; rw [dif_pos hex]
  have hmin : Nat.find hex ≤ ticks := Nat.find_min' hex ⟨m, hsr.1⟩
  obtain ⟨m0, hm0⟩ := Nat.find_spec hex
  have hdet := PCM.pcm_exec_det S 0 _ _ _ _ _ hm0 hsr.1
  have hm : m0 = m := by have := congrArg Prod.snd hdet; simpa using this
  refine ⟨by rw [hdef]; omega, Nat.find hex, m0, ?_, by rw [hdef], ?_⟩
  · exact hm0
  · rw [PCM.pcm_oracleS_eq S W Q ticks m hsr, hm]; rfl

end ChenCapacityTerminals.Exact.PCG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCM

open ChenCapacityTerminals.Exact

noncomputable def pcmScale (C : ℝ) (p q n : ℕ) : ℕ := (⌈C⌉₊ + 2) * n ^ (p + q + 8)

theorem pcm_numeric_class (C : ℝ) (p q n s : ℕ) (Q : IntegerQuery) (hQ : Q.Valid) (hn : 2 ≤ n)
    (hs : s ≤ n + n ^ 2) (hnQ : (Q.graph.n : ℝ) ≤ C * n) (hmQ : (Q.graph.arcs.length : ℝ) ≤ C * s)
    (hcap : ∀ e ∈ Q.graph.arcs, (e.capacity : ℝ) ≤ C * (n : ℝ) ^ (p + q + 6)) :
    FlowNumericClass Q (pcmScale C p q n) 1 1 := by
  set K := ⌈C⌉₊ with hK
  have hCK : C ≤ (K : ℝ) := Nat.le_ceil C
  have hn1 : 1 ≤ n := by omega
  have hpow1 : 1 ≤ n ^ (p + q + 8) := Nat.one_le_pow _ _ (by omega)
  have hn2 : 64 * n ^ 2 ≤ n ^ (p + q + 8) := by
    have h6 : 64 ≤ n ^ 6 := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ n ^ 6 := Nat.pow_le_pow_left hn 6
    have h1 : 1 ≤ n ^ (p + q) := Nat.one_le_pow _ _ (by omega)
    calc 64 * n ^ 2 ≤ n ^ 6 * n ^ 2 * n ^ (p + q) := by
          have := Nat.mul_le_mul_right (n ^ 2) h6
          calc 64 * n ^ 2 ≤ n ^ 6 * n ^ 2 := this
            _ = n ^ 6 * n ^ 2 * 1 := by ring
            _ ≤ n ^ 6 * n ^ 2 * n ^ (p + q) := Nat.mul_le_mul_left _ h1
      _ = n ^ (p + q + 8) := by ring
  have hnQ' : Q.graph.n ≤ K * n := by
    have : (Q.graph.n : ℝ) ≤ (K * n : ℕ) := by
      push_cast; exact hnQ.trans (mul_le_mul_of_nonneg_right hCK (by positivity))
    exact_mod_cast this
  have hmQ' : Q.graph.arcs.length ≤ K * s := by
    have : (Q.graph.arcs.length : ℝ) ≤ (K * s : ℕ) := by
      push_cast; exact hmQ.trans (mul_le_mul_of_nonneg_right hCK (by positivity))
    exact_mod_cast this
  refine ⟨hQ, ?_, ?_, ?_⟩
  · unfold pcmScale
    calc 2 ≤ (K + 2) * 1 := by omega
      _ ≤ (K + 2) * n ^ (p + q + 8) := Nat.mul_le_mul_left _ hpow1
  · rw [pow_one]
    unfold pcmScale
    have h3 : n + s ≤ 3 * n ^ 2 := by nlinarith
    calc Q.graph.n + Q.graph.arcs.length ≤ K * n + K * s := Nat.add_le_add hnQ' hmQ'
      _ = K * (n + s) := by ring
      _ ≤ K * (3 * n ^ 2) := Nat.mul_le_mul_left _ h3
      _ ≤ K * n ^ (p + q + 8) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (K + 2) * n ^ (p + q + 8) := Nat.mul_le_mul_right _ (by omega)
  · intro e he
    rw [pow_one]
    have h := hcap e he
    have hle : n ^ (p + q + 6) ≤ n ^ (p + q + 8) := Nat.pow_le_pow_right (by omega) (by omega)
    have : (e.capacity : ℝ) ≤ ((K + 2) * n ^ (p + q + 8) : ℕ) := by
      push_cast
      have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (p + q + 6) := by positivity
      have hle' : ((n : ℝ) ^ (p + q + 6)) ≤ (n : ℝ) ^ (p + q + 8) := by exact_mod_cast hle
      calc (e.capacity : ℝ) ≤ C * (n : ℝ) ^ (p + q + 6) := h
        _ ≤ (K : ℝ) * (n : ℝ) ^ (p + q + 6) := mul_le_mul_of_nonneg_right hCK h0
        _ ≤ ((K : ℝ) + 2) * (n : ℝ) ^ (p + q + 8) :=
          mul_le_mul (by linarith) hle' h0 (by positivity)
    unfold pcmScale; exact_mod_cast this

theorem pcm_log2_lt_pow (x : ℕ) : x < 2 ^ (Nat.log2 x + 1) := by
  rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) x

theorem pcm_log2_scale (C : ℝ) (p q n : ℕ) (hn : 1 ≤ n) :
    Nat.log2 (pcmScale C p q n) + 1 ≤
      (Nat.log2 (⌈C⌉₊ + 2) + p + q + 10) * (Nat.log2 n + 1) := by
  set a := Nat.log2 (⌈C⌉₊ + 2)
  set L := Nat.log2 n
  have h1 : ⌈C⌉₊ + 2 < 2 ^ (a + 1) := pcm_log2_lt_pow _
  have h2 : n < 2 ^ (L + 1) := pcm_log2_lt_pow _
  have h3 : n ^ (p + q + 8) ≤ 2 ^ ((L + 1) * (p + q + 8)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h2.le _
  have hlt : pcmScale C p q n < 2 ^ (a + 1 + (L + 1) * (p + q + 8)) := by
    unfold pcmScale
    calc (⌈C⌉₊ + 2) * n ^ (p + q + 8) < 2 ^ (a + 1) * 2 ^ ((L + 1) * (p + q + 8)) :=
          Nat.mul_lt_mul_of_lt_of_le h1 h3 (Nat.pos_of_ne_zero (by positivity))
      _ = 2 ^ (a + 1 + (L + 1) * (p + q + 8)) := (pow_add _ _ _).symm
  have hne : pcmScale C p q n ≠ 0 := by unfold pcmScale; positivity
  have hlog : Nat.log2 (pcmScale C p q n) < a + 1 + (L + 1) * (p + q + 8) := by
    rw [Nat.log2_eq_log_two]; exact Nat.log_lt_of_lt_pow hne hlt
  have : a + 1 + (L + 1) * (p + q + 8) ≤ (a + p + q + 10) * (L + 1) := by nlinarith
  omega

theorem pcm_scale_le (C : ℝ) (p q n s : ℕ) (hns : n ≤ s) :
    (pcmScale C p q n : ℝ) ≤ ((⌈C⌉₊ + 2 : ℕ) : ℝ) * (s : ℝ) ^ (p + q + 8) := by
  unfold pcmScale
  have : n ^ (p + q + 8) ≤ s ^ (p + q + 8) := Nat.pow_le_pow_left hns _
  have h2 : (⌈C⌉₊ + 2) * n ^ (p + q + 8) ≤ (⌈C⌉₊ + 2) * s ^ (p + q + 8) :=
    Nat.mul_le_mul_left _ this
  exact_mod_cast h2

end ChenCapacityTerminals.Exact.PCM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCG

open ChenCapacityTerminals.Exact

theorem pcg_pow_word (A E : ℕ) : ∃ B0 : ℕ, 0 < B0 ∧ ∀ n W : ℕ, 1 ≤ n →
    W ≥ B0 * (Nat.log2 n + 1) → 3 ≤ W ∧ A * n ^ E ≤ 2 ^ (W - 3) := by
  obtain ⟨c0, hc0d⟩ : ∃ c0, c0 = Nat.log2 (A + 1) + 1 := ⟨_, rfl⟩
  refine ⟨E + c0 + 3, by omega, ?_⟩
  intro n W hn1 hW
  have hc0 : A + 1 < 2 ^ c0 := by rw [hc0d]; exact Nat.lt_log2_self
  obtain ⟨l, hld⟩ : ∃ l, l = Nat.log2 n := ⟨_, rfl⟩
  rw [← hld] at hW
  have hnl : n < 2 ^ (l + 1) := by rw [hld]; exact Nat.lt_log2_self
  have hnE : n ^ E ≤ 2 ^ ((l + 1) * E) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (le_of_lt hnl) E
  have hWl : (l + 1) * E + c0 + 3 ≤ W := by
    have a : c0 + 3 ≤ (c0 + 3) * (l + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have b : (E + c0 + 3) * (l + 1) = (l + 1) * E + (c0 + 3) * (l + 1) := by ring
    omega
  refine ⟨by omega, ?_⟩
  calc A * n ^ E ≤ 2 ^ c0 * 2 ^ ((l + 1) * E) := Nat.mul_le_mul (by omega) hnE
    _ = 2 ^ ((l + 1) * E + c0) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ (W - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)

noncomputable def tauA (CS CP Dsc : ℝ) (kS : ℕ) : ℕ := ⌈CS * (3 * CP + 2) ^ 2 * (4 * Dsc) ^ kS⌉₊

theorem pcg_tau_poly (CS CP Dsc : ℝ) (kS esc : ℕ) (hCS : 0 ≤ CS) (hCP : 0 ≤ CP) (hD : 1 ≤ Dsc)
    (n supp sc τ : ℕ) (Q : IntegerQuery) (hn : 1 ≤ n) (hs : supp ≤ n + n ^ 2)
    (hsc : (sc : ℝ) ≤ Dsc * (n : ℝ) ^ esc)
    (hnQ : (Q.graph.n : ℝ) ≤ CP * n) (hmQ : (Q.graph.arcs.length : ℝ) ≤ CP * supp)
    (hτ : (τ : ℝ) ≤ CS * ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + 1 : ℝ) *
      polylog sc sc kS) :
    τ ≤ tauA CS CP Dsc kS * n ^ (4 + esc * kS) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs' : (supp : ℝ) ≤ n + (n : ℝ) ^ 2 := by exact_mod_cast hs
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hx : ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ≤ (3 * CP + 2) * (n : ℝ) ^ 2 := by
    push_cast
    have : CP * (supp : ℝ) ≤ CP * (n + (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hs' hCP
    have : CP * (n : ℝ) ≤ CP * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hnn hCP
    nlinarith
  have hx0 : (0 : ℝ) ≤ ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) := by positivity
  have hrp : ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + 1 : ℝ) =
      ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
    rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsq : ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (2 : ℕ) ≤
      (3 * CP + 2) ^ 2 * (n : ℝ) ^ 4 := by
    calc _ ≤ ((3 * CP + 2) * (n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx 2
      _ = _ := by ring
  have hpe : (1 : ℝ) ≤ (n : ℝ) ^ esc := one_le_pow₀ hn1
  have hsc0 : (0 : ℝ) ≤ sc := by positivity
  have hlog0 : 0 ≤ Real.log (2 + (sc : ℝ) + sc) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 + (sc : ℝ) + sc) ≤ 4 * Dsc * (n : ℝ) ^ esc := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + (sc : ℝ) + sc by linarith)
    have : (1 : ℝ) ≤ Dsc * (n : ℝ) ^ esc := by nlinarith
    linarith
  have hpl : polylog sc sc kS ≤ (4 * Dsc) ^ kS * (n : ℝ) ^ (esc * kS) := by
    unfold polylog
    calc _ ≤ (4 * Dsc * (n : ℝ) ^ esc) ^ kS := pow_le_pow_left₀ hlog0 hlog kS
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hpl0 : 0 ≤ polylog sc sc kS := by unfold polylog; positivity
  have hce := Nat.le_ceil (CS * (3 * CP + 2) ^ 2 * (4 * Dsc) ^ kS)
  have key : (τ : ℝ) ≤ (tauA CS CP Dsc kS : ℝ) * (n : ℝ) ^ (4 + esc * kS) := by
    rw [hrp] at hτ
    calc (τ : ℝ) ≤ CS * ((3 * CP + 2) ^ 2 * (n : ℝ) ^ 4) * ((4 * Dsc) ^ kS * (n : ℝ) ^ (esc * kS)) := by
          refine le_trans hτ ?_
          gcongr
      _ = CS * (3 * CP + 2) ^ 2 * (4 * Dsc) ^ kS * (n : ℝ) ^ (4 + esc * kS) := by ring
      _ ≤ _ := by unfold tauA; gcongr
  exact_mod_cast key

end ChenCapacityTerminals.Exact.PCG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCM

open ChenCapacityTerminals.Exact

theorem pcm_log_pow_le (J : ℕ) (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ J ≤ ((J : ℝ) / δ + 1) ^ J * x ^ δ := by
  have hx0 : 0 ≤ x := by linarith
  have hxd : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ; simpa using hxd
  · have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
    have hηpos : 0 < δ / J := div_pos hδ hJr
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
    have h1 : Real.log x ≤ x ^ (δ / J) / (δ / J) := Real.log_le_rpow_div hx0 hηpos
    have hxη : 0 ≤ x ^ (δ / J) := Real.rpow_nonneg hx0 _
    have h2 : x ^ (δ / J) / (δ / J) ≤ ((J : ℝ) / δ + 1) * x ^ (δ / J) := by
      have he : x ^ (δ / J) / (δ / J) = ((J : ℝ) / δ) * x ^ (δ / J) := by
        rw [div_div_eq_mul_div]; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (by linarith) hxη
    calc Real.log x ^ J ≤ (((J : ℝ) / δ + 1) * x ^ (δ / J)) ^ J :=
          pow_le_pow_left₀ hlog0 (h1.trans h2) J
      _ = ((J : ℝ) / δ + 1) ^ J * x ^ δ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx0, div_mul_cancel₀ _ hJr.ne']

theorem pcm_log_absorb (D : ℝ) (e k : ℕ) (δ : ℝ) (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ) (y : ℝ), 2 ≤ s → 0 ≤ y → y ≤ D * (s : ℝ) ^ e →
      Real.log (2 + y) ^ k ≤ K * (s : ℝ) ^ δ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlD : 0 ≤ Real.log (2 + D) := Real.log_nonneg (by linarith)
  set c := Real.log (2 + D) / Real.log 2 + e with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨(c + 1) ^ k * ((k : ℝ) / δ + 1) ^ k, by positivity, ?_⟩
  intro s y hs hy0 hy
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hspow : (1 : ℝ) ≤ (s : ℝ) ^ e := one_le_pow₀ (by linarith)
  have h2y : 2 + y ≤ (2 + D) * (s : ℝ) ^ e := by nlinarith
  have hlogs : Real.log 2 ≤ Real.log s := Real.log_le_log (by norm_num) hs2
  have hl1 : Real.log (2 + y) ≤ Real.log (2 + D) + e * Real.log s := by
    calc Real.log (2 + y) ≤ Real.log ((2 + D) * (s : ℝ) ^ e) := Real.log_le_log (by linarith) h2y
      _ = Real.log (2 + D) + e * Real.log s := by
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have hl3 : Real.log (2 + D) ≤ Real.log (2 + D) / Real.log 2 * Real.log s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlogs hlD
  have hmain : Real.log (2 + y) ≤ c * Real.log s := by rw [hc]; nlinarith
  have hly : 0 ≤ Real.log (2 + y) := Real.log_nonneg (by linarith)
  have hls : 0 ≤ Real.log s := le_trans hl2.le hlogs
  have hab := pcm_log_pow_le k δ hδ s (by linarith)
  calc Real.log (2 + y) ^ k ≤ (c * Real.log s) ^ k := pow_le_pow_left₀ hly hmain k
    _ = c ^ k * Real.log s ^ k := mul_pow _ _ _
    _ ≤ (c + 1) ^ k * (((k : ℝ) / δ + 1) ^ k * (s : ℝ) ^ δ) :=
        mul_le_mul (pow_le_pow_left₀ hc0 (by linarith) k) hab (by positivity) (by positivity)
    _ = _ := by ring

theorem pcm_size_le (X : ℕ) : (Nat.size X : ℝ) + 2 ≤ 5 * Real.log (2 + 2 * (X : ℝ)) := by
  have h2 : 2 ^ Nat.size X ≤ 2 * X + 1 := by
    rcases hs : Nat.size X with _ | s
    · simp
    · have : 2 ^ s ≤ X := Nat.lt_size.mp (by omega)
      rw [pow_succ]; omega
  have hX0 : (0 : ℝ) ≤ X := by positivity
  have hr : (2 : ℝ) ^ Nat.size X ≤ 2 + 2 * (X : ℝ) := by
    have : ((2 ^ Nat.size X : ℕ) : ℝ) ≤ ((2 * X + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith
  have hlog : (Nat.size X : ℝ) * Real.log 2 ≤ Real.log (2 + 2 * (X : ℝ)) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hr
  have hl2 : Real.log 2 ≤ Real.log (2 + 2 * (X : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have h6 : (0.6 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hs0 : (0 : ℝ) ≤ Nat.size X := by positivity
  nlinarith

theorem pcm_polylog_nonneg (a b k : ℕ) : 0 ≤ polylog a b k := by
  unfold polylog
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  exact pow_nonneg (Real.log_nonneg (by linarith)) _

end ChenCapacityTerminals.Exact.PCM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCM

open ChenCapacityTerminals.Exact

theorem pcm_list_sum_le (tr : List IntegerQuery) (f : IntegerQuery → ℝ) (a b : ℝ)
    (h : ∀ Q ∈ tr, f Q ≤ a * (((Q.graph.n + Q.graph.arcs.length : ℕ) : ℝ) + 2) + b) :
    (tr.map f).sum ≤ a * ((flowVolume tr : ℝ) + 2 * tr.length) + b * tr.length := by
  induction tr with
  | nil => simp [flowVolume]
  | cons Q tr ih =>
    have h1 := h Q (by simp)
    have h2 := ih (fun Q' hQ' => h Q' (by simp [hQ']))
    have hfv : (flowVolume (Q :: tr) : ℝ) =
        ((Q.graph.n + Q.graph.arcs.length : ℕ) : ℝ) + flowVolume tr := by
      simp [flowVolume]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [hfv]
    have hr : a * (((Q.graph.n + Q.graph.arcs.length : ℕ) : ℝ) + (flowVolume tr : ℝ) +
        2 * ((tr.length + 1 : ℕ) : ℝ)) + b * ((tr.length + 1 : ℕ) : ℝ) =
        (a * (((Q.graph.n + Q.graph.arcs.length : ℕ) : ℝ) + 2) + b) +
        (a * ((flowVolume tr : ℝ) + 2 * tr.length) + b * tr.length) := by push_cast; ring
    rw [hr]; linarith

end ChenCapacityTerminals.Exact.PCM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCM

open ChenCapacityTerminals.Exact

theorem pcm_time_sum (c CS C D : ℝ) (k kS e : ℕ) (ε : ℝ) (hc : 0 ≤ c) (hCS : 0 ≤ CS)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (n m supp sc X : ℕ) (tr : List IntegerQuery) (τ : IntegerQuery → ℕ),
      2 ≤ n → n ≤ supp → (m : ℝ) ≤ D * (supp : ℝ) ^ e → (sc : ℝ) ≤ D * (supp : ℝ) ^ e →
      (X : ℝ) ≤ D * (supp : ℝ) ^ e →
      (flowVolume tr : ℝ) ≤ C * supp * Real.sqrt n * polylog n m k →
      (tr.length : ℝ) ≤ C * Real.sqrt n * polylog n m k →
      (∀ Q ∈ tr, (Q.graph.n : ℝ) ≤ C * n ∧ (Q.graph.arcs.length : ℝ) ≤ C * supp ∧
        (τ Q : ℝ) ≤ CS * ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + ε / 2) *
          polylog sc sc kS) →
      (tr.map fun Q => c * ((τ Q : ℝ) + 4 + 3 * Q.graph.arcs.length + Q.graph.n + n + 64) *
        ((Nat.size X : ℝ) + 2) ^ 2).sum ≤ C' * (supp : ℝ) ^ (1 + ε) * Real.sqrt n := by
  obtain ⟨K1, hK1, h1⟩ := pcm_log_absorb (1 + D) (e + 1) k (ε / 6) (by linarith) (by positivity)
  obtain ⟨K2, hK2, h2⟩ := pcm_log_absorb (2 * D) e kS (ε / 6) (by positivity) (by positivity)
  obtain ⟨K3, hK3, h3⟩ := pcm_log_absorb (2 * D) e 2 (ε / 6) (by positivity) (by positivity)
  have hR0 : 0 ≤ (2 * C + 2) ^ (ε / 2) := Real.rpow_nonneg (by linarith) _
  have hM0 : 0 ≤ c * (25 * K3) * (C * K1) * (3 * CS * (2 * C + 2) ^ (ε / 2) * K2 + 103) := by
    have : 0 ≤ 3 * CS * (2 * C + 2) ^ (ε / 2) * K2 + 103 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hCS) hR0) hK2.le
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg hc (by linarith)) (mul_nonneg hC hK1.le)) this
  refine ⟨c * (25 * K3) * (C * K1) * (3 * CS * (2 * C + 2) ^ (ε / 2) * K2 + 103) + 1,
    by linarith, ?_⟩
  intro n m supp sc X tr τ hn hns hm hsc hX hfv hlen hQ
  have hs2 : 2 ≤ supp := le_trans hn hns
  have hsR : (2 : ℝ) ≤ supp := by exact_mod_cast hs2
  have hsp : (0 : ℝ) < supp := by linarith
  have hnR : (n : ℝ) ≤ supp := by exact_mod_cast hns
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hu1 : 1 ≤ (supp : ℝ) ^ (ε / 6) := Real.one_le_rpow (by linarith) (by positivity)
  have hv1 : 1 ≤ (supp : ℝ) ^ (ε / 2) := Real.one_le_rpow (by linarith) (by positivity)
  have hpow : (supp : ℝ) * ((supp : ℝ) ^ (ε / 6) * (supp : ℝ) ^ (ε / 6) * (supp : ℝ) ^ (ε / 6) *
      (supp : ℝ) ^ (ε / 2)) = (supp : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add hsp, ← Real.rpow_add hsp, ← Real.rpow_add hsp,
      show ε / 6 + ε / 6 + ε / 6 + ε / 2 = ε by ring, Real.rpow_add hsp, Real.rpow_one]
  have hP1 : polylog n m k ≤ K1 * (supp : ℝ) ^ (ε / 6) := by
    unfold polylog
    have hse : (supp : ℝ) ^ e ≤ (supp : ℝ) ^ (e + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hse1 : (supp : ℝ) ≤ (supp : ℝ) ^ (e + 1) := by
      calc (supp : ℝ) = (supp : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    have hDm := mul_le_mul_of_nonneg_left hse hD
    have := h1 supp ((n : ℝ) + m) hs2 (by positivity) (by linarith)
    rw [add_assoc]; exact this
  have hP2 : polylog sc sc kS ≤ K2 * (supp : ℝ) ^ (ε / 6) := by
    unfold polylog
    have := h2 supp (2 * (sc : ℝ)) hs2 (by positivity) (by rw [mul_assoc]; linarith)
    rw [show (2 : ℝ) + sc + sc = 2 + 2 * sc by ring]; exact this
  have hZ : ((Nat.size X : ℝ) + 2) ^ 2 ≤ 25 * K3 * (supp : ℝ) ^ (ε / 6) := by
    have hs := pcm_size_le X
    have := h3 supp (2 * (X : ℝ)) hs2 (by positivity) (by rw [mul_assoc]; linarith)
    calc ((Nat.size X : ℝ) + 2) ^ 2 ≤ (5 * Real.log (2 + 2 * (X : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hs 2
      _ = 25 * Real.log (2 + 2 * (X : ℝ)) ^ 2 := by ring
      _ ≤ 25 * K3 * (supp : ℝ) ^ (ε / 6) := by linarith
  have hP10 := pcm_polylog_nonneg n m k
  have hP20 := pcm_polylog_nonneg sc sc kS
  have hZ0 : 0 ≤ ((Nat.size X : ℝ) + 2) ^ 2 := sq_nonneg _
  have hv0 : 0 ≤ (supp : ℝ) ^ (ε / 2) := by linarith
  have hA0 : 0 ≤ CS * (2 * C + 2) ^ (ε / 2) * (supp : ℝ) ^ (ε / 2) * polylog sc sc kS := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hCS hR0) hv0) hP20
  have hterm : ∀ Q ∈ tr, c * ((τ Q : ℝ) + 4 + 3 * Q.graph.arcs.length + Q.graph.n + n + 64) *
      ((Nat.size X : ℝ) + 2) ^ 2 ≤
      (c * ((Nat.size X : ℝ) + 2) ^ 2 *
        (CS * (2 * C + 2) ^ (ε / 2) * (supp : ℝ) ^ (ε / 2) * polylog sc sc kS + 34)) *
        (((Q.graph.n + Q.graph.arcs.length : ℕ) : ℝ) + 2) +
      c * ((Nat.size X : ℝ) + 2) ^ 2 * n := by
    intro Q hQm
    obtain ⟨hq1, hq2, hq3⟩ := hQ Q hQm
    have hNeq : ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) =
        (Q.graph.n : ℝ) + Q.graph.arcs.length + 2 := by push_cast; ring
    have hNeq2 : ((Q.graph.n + Q.graph.arcs.length : ℕ) : ℝ) + 2 =
        (Q.graph.n : ℝ) + Q.graph.arcs.length + 2 := by push_cast; ring
    have hnQ0 : (0 : ℝ) ≤ Q.graph.n := Nat.cast_nonneg _
    have hmQ0 : (0 : ℝ) ≤ Q.graph.arcs.length := Nat.cast_nonneg _
    have hN1 : (1 : ℝ) ≤ ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) := by
      rw [hNeq]; linarith
    have hCn := mul_le_mul_of_nonneg_left hnR hC
    have hNR : ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ≤ (2 * C + 2) * supp := by
      rw [hNeq]
      have : (2 * C + 2) * (supp : ℝ) = 2 * (C * supp) + 2 * supp := by ring
      linarith
    have hNpow : ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + ε / 2) ≤
        ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) *
          ((2 * C + 2) ^ (ε / 2) * (supp : ℝ) ^ (ε / 2)) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [← Real.mul_rpow (by linarith) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) hNR (by positivity)
    have hτ : (τ Q : ℝ) ≤ CS * (2 * C + 2) ^ (ε / 2) * (supp : ℝ) ^ (ε / 2) * polylog sc sc kS *
        ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) := by
      calc (τ Q : ℝ) ≤ CS * ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + ε / 2) *
            polylog sc sc kS := hq3
        _ ≤ CS * (((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) *
              ((2 * C + 2) ^ (ε / 2) * (supp : ℝ) ^ (ε / 2))) * polylog sc sc kS :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNpow hCS) hP20
        _ = _ := by ring
    rw [hNeq] at hτ
    rw [hNeq2]
    have hin : (τ Q : ℝ) + 4 + 3 * Q.graph.arcs.length + Q.graph.n + n + 64 ≤
        (CS * (2 * C + 2) ^ (ε / 2) * (supp : ℝ) ^ (ε / 2) * polylog sc sc kS + 34) *
          ((Q.graph.n : ℝ) + Q.graph.arcs.length + 2) + n := by
      have hexp : (CS * (2 * C + 2) ^ (ε / 2) * (supp : ℝ) ^ (ε / 2) * polylog sc sc kS + 34) *
          ((Q.graph.n : ℝ) + Q.graph.arcs.length + 2) =
          CS * (2 * C + 2) ^ (ε / 2) * (supp : ℝ) ^ (ε / 2) * polylog sc sc kS *
          ((Q.graph.n : ℝ) + Q.graph.arcs.length + 2) + 34 * ((Q.graph.n : ℝ) + Q.graph.arcs.length + 2) := by ring
      rw [hexp]; linarith
    calc c * ((τ Q : ℝ) + 4 + 3 * Q.graph.arcs.length + Q.graph.n + n + 64) *
          ((Nat.size X : ℝ) + 2) ^ 2 ≤
        c * ((CS * (2 * C + 2) ^ (ε / 2) * (supp : ℝ) ^ (ε / 2) * polylog sc sc kS + 34) *
          ((Q.graph.n : ℝ) + Q.graph.arcs.length + 2) + n) * ((Nat.size X : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hin hc) hZ0
      _ = _ := by ring
  have hsum := pcm_list_sum_le tr _ _ _ hterm

  set P1 := polylog n m k with hP1def
  set P2 := polylog sc sc kS with hP2def
  set Z := ((Nat.size X : ℝ) + 2) ^ 2 with hZdef
  set u := (supp : ℝ) ^ (ε / 6) with hudef
  set v := (supp : ℝ) ^ (ε / 2) with hvdef
  set R0 := (2 * C + 2) ^ (ε / 2) with hR0def
  have hT0 : 0 ≤ C * Real.sqrt n * P1 := mul_nonneg (mul_nonneg hC hsq) hP10
  have hT : C * Real.sqrt n * P1 ≤ C * supp * Real.sqrt n * P1 := by
    calc C * Real.sqrt n * P1 = 1 * (C * Real.sqrt n * P1) := by ring
      _ ≤ supp * (C * Real.sqrt n * P1) := mul_le_mul_of_nonneg_right (by linarith) hT0
      _ = _ := by ring
  have hnL : (n : ℝ) * tr.length ≤ C * supp * Real.sqrt n * P1 := by
    calc (n : ℝ) * tr.length ≤ n * (C * Real.sqrt n * P1) := mul_le_mul_of_nonneg_left hlen hn0
      _ ≤ supp * (C * Real.sqrt n * P1) := mul_le_mul_of_nonneg_right hnR hT0
      _ = _ := by ring
  have hFL : (flowVolume tr : ℝ) + 2 * tr.length ≤ 3 * (C * supp * Real.sqrt n * P1) := by
    linarith
  have hcZ : 0 ≤ c * Z := mul_nonneg hc hZ0
  have hcZA : 0 ≤ c * Z * (CS * R0 * v * P2 + 34) := mul_nonneg hcZ (by linarith)
  have hstep : (tr.map fun Q => c * ((τ Q : ℝ) + 4 + 3 * Q.graph.arcs.length + Q.graph.n + n + 64) *
      Z).sum ≤ c * Z * (3 * (CS * R0 * v * P2) + 103) * (C * supp * Real.sqrt n * P1) := by
    have e1 := mul_le_mul_of_nonneg_left hFL hcZA
    have e2 := mul_le_mul_of_nonneg_left hnL hcZ
    have hr : c * Z * n * (tr.length : ℝ) = c * Z * ((n : ℝ) * tr.length) := by ring
    have hr2 : c * Z * (CS * R0 * v * P2 + 34) * (3 * (C * supp * Real.sqrt n * P1)) +
        c * Z * (C * supp * Real.sqrt n * P1) =
        c * Z * (3 * (CS * R0 * v * P2) + 103) * (C * supp * Real.sqrt n * P1) := by ring
    linarith
  have hB1 : 3 * (CS * R0 * v * P2) + 103 ≤ (3 * CS * R0 * K2 + 103) * (u * v) := by
    have hq : CS * R0 * v * P2 ≤ CS * R0 * v * (K2 * u) :=
      mul_le_mul_of_nonneg_left hP2 (mul_nonneg (mul_nonneg hCS hR0) hv0)
    have huv : 1 ≤ u * v := one_le_mul_of_one_le_of_one_le hu1 hv1
    have : (3 * CS * R0 * K2 + 103) * (u * v) = 3 * (CS * R0 * v * (K2 * u)) + 103 * (u * v) := by
      ring
    rw [this]; linarith
  have hT2 : C * supp * Real.sqrt n * P1 ≤ C * supp * Real.sqrt n * (K1 * u) :=
    mul_le_mul_of_nonneg_left hP1 (mul_nonneg (mul_nonneg hC hsp.le) hsq)
  have hB10 : 0 ≤ 3 * (CS * R0 * v * P2) + 103 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg hCS hR0) hv0) hP20; linarith
  have hfin : c * Z * (3 * (CS * R0 * v * P2) + 103) * (C * supp * Real.sqrt n * P1) ≤
      c * (25 * K3 * u) * ((3 * CS * R0 * K2 + 103) * (u * v)) *
        (C * supp * Real.sqrt n * (K1 * u)) := by
    have hTn : 0 ≤ C * supp * Real.sqrt n * P1 := mul_nonneg (mul_nonneg (mul_nonneg hC hsp.le) hsq) hP10
    have s1 : c * Z ≤ c * (25 * K3 * u) := mul_le_mul_of_nonneg_left hZ hc
    have hK0 : 0 ≤ 3 * CS * R0 * K2 + 103 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hCS) hR0) hK2.le
      linarith
    have h25 : 0 ≤ 25 * K3 * u := mul_nonneg (by linarith) (by linarith)
    have s2 := mul_le_mul s1 hB1 hB10 (mul_nonneg hc h25)
    exact mul_le_mul s2 hT2 hTn (mul_nonneg (mul_nonneg hc h25)
      (mul_nonneg hK0 (mul_nonneg (by linarith) (by linarith))))
  have hfin2 : c * (25 * K3 * u) * ((3 * CS * R0 * K2 + 103) * (u * v)) *
        (C * supp * Real.sqrt n * (K1 * u)) =
      c * (25 * K3) * (C * K1) * (3 * CS * R0 * K2 + 103) * ((supp : ℝ) * (u * u * u * v)) *
        Real.sqrt n := by ring
  rw [hpow] at hfin2
  have hlast : c * (25 * K3) * (C * K1) * (3 * CS * R0 * K2 + 103) * (supp : ℝ) ^ (1 + ε) *
      Real.sqrt n ≤ (c * (25 * K3) * (C * K1) * (3 * CS * R0 * K2 + 103) + 1) *
      (supp : ℝ) ^ (1 + ε) * Real.sqrt n := by
    have : 0 ≤ (supp : ℝ) ^ (1 + ε) * Real.sqrt n :=
      mul_nonneg (Real.rpow_nonneg hsp.le _) hsq
    have hle := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one :
        c * (25 * K3) * (C * K1) * (3 * CS * R0 * K2 + 103) ≤
          c * (25 * K3) * (C * K1) * (3 * CS * R0 * K2 + 103) + 1) this
    calc c * (25 * K3) * (C * K1) * (3 * CS * R0 * K2 + 103) * (supp : ℝ) ^ (1 + ε) *
          Real.sqrt n = c * (25 * K3) * (C * K1) * (3 * CS * R0 * K2 + 103) *
          ((supp : ℝ) ^ (1 + ε) * Real.sqrt n) := by ring
      _ ≤ _ := hle
      _ = _ := by ring
  linarith

end ChenCapacityTerminals.Exact.PCM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCM

open ChenCapacityTerminals.Exact

theorem pcm_shape (C0 C1 D : ℝ) (k e : ℕ) (ε : ℝ) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hD : 0 ≤ D)
    (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (n m supp : ℕ) (base S : ℝ), 2 ≤ n → n ≤ supp →
      (m : ℝ) ≤ D * (supp : ℝ) ^ e →
      base ≤ C0 * ((supp : ℝ) * Real.sqrt n + n + m) * polylog n m k →
      S ≤ C1 * (supp : ℝ) ^ (1 + ε) * Real.sqrt n →
      base + S ≤ C' * ((supp : ℝ) ^ (1 + ε) * Real.sqrt n + ((n + m : ℕ) : ℝ) * polylog n m k) := by
  obtain ⟨K1, hK1, h1⟩ := pcm_log_absorb (1 + D) (e + 1) k ε (by linarith) hε
  refine ⟨C0 * K1 + C1 + C0 + 1, by positivity, ?_⟩
  intro n m supp base S hn hns hm hbase hS
  have hs2 : 2 ≤ supp := le_trans hn hns
  have hsR : (2 : ℝ) ≤ supp := by exact_mod_cast hs2
  have hsp : (0 : ℝ) < supp := by linarith
  have hnR : (n : ℝ) ≤ supp := by exact_mod_cast hns
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hP10 := pcm_polylog_nonneg n m k
  have hP1 : polylog n m k ≤ K1 * (supp : ℝ) ^ ε := by
    unfold polylog
    have hse : (supp : ℝ) ^ e ≤ (supp : ℝ) ^ (e + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hse1 : (supp : ℝ) ≤ (supp : ℝ) ^ (e + 1) := by
      calc (supp : ℝ) = (supp : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    have hDm := mul_le_mul_of_nonneg_left hse hD
    have := h1 supp ((n : ℝ) + m) hs2 (by positivity) (by linarith)
    rw [add_assoc]; exact this
  have hpow : (supp : ℝ) * (supp : ℝ) ^ ε = (supp : ℝ) ^ (1 + ε) := by
    rw [Real.rpow_add hsp, Real.rpow_one]
  set P1 := polylog n m k
  set X := (supp : ℝ) ^ (1 + ε) * Real.sqrt n with hX
  have hX0 : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hsp.le _) hsq
  set Y := ((n + m : ℕ) : ℝ) * P1 with hY
  have hY0 : 0 ≤ Y := mul_nonneg (Nat.cast_nonneg _) hP10
  have hb1 : C0 * ((supp : ℝ) * Real.sqrt n + n + m) * P1 =
      C0 * ((supp : ℝ) * Real.sqrt n * P1) + C0 * Y := by rw [hY]; push_cast; ring
  have hb2 : (supp : ℝ) * Real.sqrt n * P1 ≤ K1 * X := by
    calc (supp : ℝ) * Real.sqrt n * P1 ≤ (supp : ℝ) * Real.sqrt n * (K1 * (supp : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hP1 (mul_nonneg hsp.le hsq)
      _ = K1 * ((supp : ℝ) * (supp : ℝ) ^ ε * Real.sqrt n) := by ring
      _ = K1 * X := by rw [hpow]
  have hb3 := mul_le_mul_of_nonneg_left hb2 hC0
  have hS' : S ≤ C1 * X := by rw [hX]; linarith [show C1 * (supp : ℝ) ^ (1 + ε) * Real.sqrt n =
    C1 * ((supp : ℝ) ^ (1 + ε) * Real.sqrt n) by ring]
  have hfin : (C0 * K1 + C1 + C0 + 1) * (X + Y) =
      C0 * (K1 * X) + C1 * X + C0 * Y + (C0 * K1 * Y + C1 * Y + C0 * X + (X + Y)) := by ring
  have hn1 : 0 ≤ C0 * K1 * Y := mul_nonneg (mul_nonneg hC0 hK1.le) hY0
  have hn2 : 0 ≤ C1 * Y := mul_nonneg hC1 hY0
  have hn3 : 0 ≤ C0 * X := mul_nonneg hC0 hX0
  rw [hfin]
  linarith

end ChenCapacityTerminals.Exact.PCM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCG

open ChenCapacityTerminals.Exact

def FWInst (S : List TrulySubcubicAPSP.Instr) (BS kS : ℕ) (C ε : ℝ) : Prop :=
  ∀ (Q : IntegerQuery) (scale : ℕ), FlowNumericClass Q scale 1 1 →
    ∀ W ≥ BS * (Nat.log2 scale + 1), ∃ time : ℕ,
      (time : ℝ) ≤ C * (Q.graph.n + Q.graph.arcs.length + 2 : ℕ) ^ (1 + ε) *
        polylog scale scale kS ∧
      PlainFlowRun S W time Q

theorem pcg_query (S : List TrulySubcubicAPSP.Instr) (W BS kS : ℕ) (CS1 CSe CP ε : ℝ)
    (p q n supp : ℕ) (Q : IntegerQuery) (hCS1 : 0 ≤ CS1) (hCP : 0 ≤ CP)
    (hS1 : FWInst S BS kS CS1 1) (hSe : FWInst S BS kS CSe (ε / 2))
    (hQ : Q.Valid) (hn : 2 ≤ n) (hs : supp ≤ n + n ^ 2) (hnQ : (Q.graph.n : ℝ) ≤ CP * n)
    (hmQ : (Q.graph.arcs.length : ℝ) ≤ CP * supp)
    (hcap : ∀ e ∈ Q.graph.arcs, (e.capacity : ℝ) ≤ CP * (n : ℝ) ^ (p + q + 6))
    (hW : W ≥ BS * (Nat.log2 (PCM.pcmScale CP p q n) + 1)) :
    HV.PCA.pcdSRun S W (PCM.oracleS S W) Q (pcgTau S W Q) ∧
    pcgTau S W Q ≤ tauA CS1 CP ((⌈CP⌉₊ + 2 : ℕ) : ℝ) kS * n ^ (4 + (p + q + 8) * kS) ∧
    (pcgTau S W Q : ℝ) ≤ CSe * ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + ε / 2) *
      polylog (PCM.pcmScale CP p q n) (PCM.pcmScale CP p q n) kS := by
  have hNC := PCM.pcm_numeric_class CP p q n supp Q hQ hn hs hnQ hmQ hcap
  obtain ⟨t1, ht1, hr1⟩ := hS1 Q _ hNC W hW
  obtain ⟨te, hte, hre⟩ := hSe Q _ hNC W hW
  obtain ⟨hτ1, hrun⟩ := pcg_tau S W t1 Q hr1
  obtain ⟨hτe, -⟩ := pcg_tau S W te Q hre
  refine ⟨hrun, ?_, ?_⟩
  · have hsc := PCM.pcm_scale_le CP p q n n le_rfl
    refine pcg_tau_poly CS1 CP _ kS (p + q + 8) hCS1 hCP (by push_cast; have := Nat.cast_nonneg (α := ℝ) ⌈CP⌉₊; linarith) n supp _ _ Q (by omega) hs
      hsc hnQ hmQ ?_
    exact le_trans (by exact_mod_cast hτ1) ht1
  · exact le_trans (by exact_mod_cast hτe) hte

theorem pcg_big (A0 Aτ D0 Eτ p q N τm cs n : ℕ) (hn : 1 ≤ n) (hN : N ≤ A0 * n ^ D0)
    (hτ : τm ≤ Aτ * n ^ Eτ) (hcs : cs ≤ n ^ (p + q)) :
    300 * (6 * N + τm + 100 + cs) ≤ 300 * (6 * A0 + Aτ + 101) * n ^ (D0 + Eτ + p + q) := by
  set E := D0 + Eτ + p + q
  have e1 : n ^ D0 ≤ n ^ E := Nat.pow_le_pow_right hn (by omega)
  have e2 : n ^ Eτ ≤ n ^ E := Nat.pow_le_pow_right hn (by omega)
  have e3 : n ^ (p + q) ≤ n ^ E := Nat.pow_le_pow_right hn (by omega)
  have e4 : 1 ≤ n ^ E := Nat.one_le_pow _ _ (by omega)
  have f1 : A0 * n ^ D0 ≤ A0 * n ^ E := Nat.mul_le_mul_left _ e1
  have f2 : Aτ * n ^ Eτ ≤ Aτ * n ^ E := Nat.mul_le_mul_left _ e2
  have : 300 * (6 * A0 + Aτ + 101) * n ^ E =
      300 * (6 * (A0 * n ^ E) + Aτ * n ^ E + 100 * n ^ E + n ^ E) := by ring
  rw [this]
  generalize A0 * n ^ E = a at *
  generalize Aτ * n ^ E = b at *
  generalize n ^ E = z at *
  omega

theorem pcg_time_final (c CS C D C0 : ℝ) (k kS e k2 : ℕ) (ε : ℝ) (hc : 0 ≤ c) (hCS : 0 ≤ CS)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hC0 : 0 ≤ C0) (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (n m supp sc X : ℕ) (tr : List IntegerQuery) (τ : IntegerQuery → ℕ)
      (base T : ℝ), 2 ≤ n → n ≤ supp → (m : ℝ) ≤ D * (supp : ℝ) ^ e →
      (sc : ℝ) ≤ D * (supp : ℝ) ^ e → (X : ℝ) ≤ D * (supp : ℝ) ^ e →
      (flowVolume tr : ℝ) ≤ C * supp * Real.sqrt n * polylog n m k →
      (tr.length : ℝ) ≤ C * Real.sqrt n * polylog n m k →
      (∀ Q ∈ tr, (Q.graph.n : ℝ) ≤ C * n ∧ (Q.graph.arcs.length : ℝ) ≤ C * supp ∧
        (τ Q : ℝ) ≤ CS * ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + ε / 2) *
          polylog sc sc kS) →
      base ≤ C0 * ((supp : ℝ) * Real.sqrt n + n + m) * polylog n m k2 →
      T ≤ base + (tr.map fun Q => c * ((τ Q : ℝ) + 4 + 3 * Q.graph.arcs.length + Q.graph.n + n + 64) *
        ((Nat.size X : ℝ) + 2) ^ 2).sum →
      T ≤ C' * ((supp : ℝ) ^ (1 + ε) * Real.sqrt n + ((n + m : ℕ) : ℝ) * polylog n m k2) := by
  obtain ⟨C1, hC1, hsum⟩ := PCM.pcm_time_sum c CS C D k kS e ε hc hCS hC hD hε
  obtain ⟨C', hC', hshape⟩ := PCM.pcm_shape C0 C1 D k2 e ε hC0 hC1.le hD hε
  refine ⟨C', hC', ?_⟩
  intro n m supp sc X tr τ base T hn hns hm hsc hX hfv hlen hQ hbase hT
  have h1 := hsum n m supp sc X tr τ hn hns hm hsc hX hfv hlen hQ
  have h2 := hshape n m supp base _ hn hns hm hbase h1
  linarith

end ChenCapacityTerminals.Exact.PCG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PCG

open ChenCapacityTerminals.Exact

def TimeShape (c CS C D C0 : ℝ) (k kS e k2 : ℕ) (ε C' : ℝ) : Prop :=
  ∀ (n m supp sc X : ℕ) (tr : List IntegerQuery) (τ : IntegerQuery → ℕ)
      (base T : ℝ), 2 ≤ n → n ≤ supp → (m : ℝ) ≤ D * (supp : ℝ) ^ e →
      (sc : ℝ) ≤ D * (supp : ℝ) ^ e → (X : ℝ) ≤ D * (supp : ℝ) ^ e →
      (flowVolume tr : ℝ) ≤ C * supp * Real.sqrt n * polylog n m k →
      (tr.length : ℝ) ≤ C * Real.sqrt n * polylog n m k →
      (∀ Q ∈ tr, (Q.graph.n : ℝ) ≤ C * n ∧ (Q.graph.arcs.length : ℝ) ≤ C * supp ∧
        (τ Q : ℝ) ≤ CS * ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + ε / 2) *
          polylog sc sc kS) →
      base ≤ C0 * ((supp : ℝ) * Real.sqrt n + n + m) * polylog n m k2 →
      T ≤ base + (tr.map fun Q => c * ((τ Q : ℝ) + 4 + 3 * Q.graph.arcs.length + Q.graph.n + n + 64) *
        ((Nat.size X : ℝ) + 2) ^ 2).sum →
      T ≤ C' * ((supp : ℝ) ^ (1 + ε) * Real.sqrt n + ((n + m : ℕ) : ℝ) * polylog n m k2)

noncomputable def DX (CP : ℝ) (Aτ : ℕ) : ℝ := ((Aτ + 16 * ⌈CP⌉₊ + 65 : ℕ) : ℝ) + ((⌈CP⌉₊ + 2 : ℕ) : ℝ)

def EX (Eτ p q : ℕ) : ℕ := Eτ + 1 + (p + q + 8) + p

theorem pcg_mode_bound (S : List TrulySubcubicAPSP.Instr) (CP CS CQ C' ε : ℝ) (hCP : 0 ≤ CP)
    (kP kS Aτ Eτ p q : ℕ)
    (hfin : TimeShape ((2 * HV.PCA.pcdK S : ℕ) : ℝ) CS (2 * CP) (DX CP Aτ) CQ kP kS (EX Eτ p q)
      (kP + 2) ε C')
    (n m supp sc : ℕ) (tr : List IntegerQuery) (τ : IntegerQuery → ℕ) (t wrapT : ℕ)
    (hn : 2 ≤ n) (hns : n ≤ supp) (hm : m ≤ n ^ p)
    (hsc : (sc : ℝ) ≤ ((⌈CP⌉₊ + 2 : ℕ) : ℝ) * (n : ℝ) ^ (p + q + 8))
    (hQ : ∀ Q ∈ tr, (Q.graph.n : ℝ) ≤ CP * n ∧ (Q.graph.arcs.length : ℝ) ≤ CP * supp ∧
      τ Q ≤ Aτ * n ^ Eτ ∧
      (τ Q : ℝ) ≤ CS * ((Q.graph.n + Q.graph.arcs.length + 2 : ℕ) : ℝ) ^ (1 + ε / 2) *
          polylog sc sc kS)
    (hfv : (flowVolume tr : ℝ) ≤ 2 * CP * supp * Real.sqrt n * polylog n m kP)
    (hlen : (tr.length : ℝ) ≤ 2 * CP * Real.sqrt n * polylog n m kP)
    (hbase : ((wrapT + 1 + (3 + 3 * m) + n : ℕ) : ℝ) ≤
      CQ * ((supp : ℝ) * Real.sqrt n + n + m) * polylog n m (kP + 2))
    (ht : t ≤ wrapT + HV.PCA.pcdTraceCost S τ n tr) :
    ((t + 1 + (3 + 3 * m) + n : ℕ) : ℝ) ≤
      C' * ((supp : ℝ) ^ (1 + ε) * Real.sqrt n + ((n + m : ℕ) : ℝ) * polylog n m (kP + 2)) := by
  set c := ⌈CP⌉₊
  set e := EX Eτ p q
  set X := Aτ * n ^ Eτ + 8 * (c * supp) + 8 * (c * n) + n + 64 with hXd
  have hs1 : 1 ≤ supp := by omega
  have hsupp1 : (1 : ℝ) ≤ supp := by exact_mod_cast hs1
  have pw : ∀ a, a ≤ e → supp ^ a ≤ supp ^ e := fun a ha => Nat.pow_le_pow_right hs1 ha
  have pwn : ∀ a, n ^ a ≤ supp ^ a := fun a => Nat.pow_le_pow_left hns a
  have he1 : 1 ≤ supp ^ e := Nat.one_le_pow _ _ (by omega)
  have hsE : supp ≤ supp ^ e := by
    calc supp = supp ^ 1 := (pow_one _).symm
      _ ≤ _ := pw 1 (by simp [e, EX]; omega)
  have hDX : ((Aτ + 16 * c + 65 : ℕ) : ℝ) ≤ DX CP Aτ := by
    unfold DX; have := Nat.cast_nonneg (α := ℝ) (⌈CP⌉₊ + 2); linarith
  have hDX2 : ((⌈CP⌉₊ + 2 : ℕ) : ℝ) ≤ DX CP Aτ := by
    unfold DX; have := Nat.cast_nonneg (α := ℝ) (Aτ + 16 * ⌈CP⌉₊ + 65); linarith
  have hDX1 : (1 : ℝ) ≤ DX CP Aτ := le_trans (by push_cast; linarith) hDX
  have hpe : (1 : ℝ) ≤ (supp : ℝ) ^ e := one_le_pow₀ hsupp1

  have hXn : X ≤ (Aτ + 16 * c + 65) * supp ^ e := by
    have a1 : Aτ * n ^ Eτ ≤ Aτ * supp ^ e :=
      Nat.mul_le_mul_left _ (le_trans (pwn Eτ) (pw Eτ (by simp [e, EX]; omega)))
    have a2 : c * supp ≤ c * supp ^ e := Nat.mul_le_mul_left _ hsE
    have a3 : c * n ≤ c * supp ^ e := Nat.mul_le_mul_left _ (le_trans hns hsE)
    have : (Aτ + 16 * c + 65) * supp ^ e = Aτ * supp ^ e + 16 * (c * supp ^ e) + 65 * supp ^ e := by
      ring
    rw [this, hXd]
    generalize Aτ * supp ^ e = u at *; generalize c * supp ^ e = w at *
    generalize supp ^ e = z at *
    omega
  have hX : (X : ℝ) ≤ DX CP Aτ * (supp : ℝ) ^ e := by
    have : (X : ℝ) ≤ ((Aτ + 16 * c + 65 : ℕ) : ℝ) * (supp : ℝ) ^ e := by exact_mod_cast hXn
    exact le_trans this (mul_le_mul_of_nonneg_right hDX (by positivity))
  have hscD : (sc : ℝ) ≤ DX CP Aτ * (supp : ℝ) ^ e := by
    have h1 : (n : ℝ) ^ (p + q + 8) ≤ (supp : ℝ) ^ e := by
      have := le_trans (pwn (p + q + 8)) (pw (p + q + 8) (by simp [e, EX]; omega))
      exact_mod_cast this
    calc (sc : ℝ) ≤ ((⌈CP⌉₊ + 2 : ℕ) : ℝ) * (n : ℝ) ^ (p + q + 8) := hsc
      _ ≤ DX CP Aτ * (supp : ℝ) ^ e := mul_le_mul hDX2 h1 (by positivity) (by linarith)
  have hmD : (m : ℝ) ≤ DX CP Aτ * (supp : ℝ) ^ e := by
    have : m ≤ supp ^ e := le_trans hm (le_trans (pwn p) (pw p (by simp [e, EX])))
    have : (m : ℝ) ≤ (supp : ℝ) ^ e := by exact_mod_cast this
    nlinarith

  have hXQ : ∀ Q ∈ tr, HV.PCA.pcdX (τ Q) Q.graph.arcs.length Q.graph.n n ≤ X := by
    intro Q hQm
    obtain ⟨a, b, hτQ, -⟩ := hQ Q hQm
    have hcr : CP ≤ (c : ℝ) := Nat.le_ceil CP
    have b' : Q.graph.arcs.length ≤ c * supp := by
      have : (Q.graph.arcs.length : ℝ) ≤ (c : ℝ) * supp :=
        le_trans b (mul_le_mul_of_nonneg_right hcr (by positivity))
      exact_mod_cast this
    have a' : Q.graph.n ≤ c * n := by
      have : (Q.graph.n : ℝ) ≤ (c : ℝ) * n :=
        le_trans a (mul_le_mul_of_nonneg_right hcr (by positivity))
      exact_mod_cast this
    unfold HV.PCA.pcdX; rw [hXd]; omega
  have hcost := pcg_cost_le S τ n X tr hXQ
  have hT : ((t + 1 + (3 + 3 * m) + n : ℕ) : ℝ) ≤ ((wrapT + 1 + (3 + 3 * m) + n : ℕ) : ℝ) +
      (tr.map fun Q => ((2 * HV.PCA.pcdK S : ℕ) : ℝ) *
        ((τ Q : ℝ) + 4 + 3 * Q.graph.arcs.length + Q.graph.n + n + 64) *
        ((Nat.size X : ℝ) + 2) ^ 2).sum := by
    have : ((t + 1 + (3 + 3 * m) + n : ℕ) : ℝ) ≤ ((wrapT + 1 + (3 + 3 * m) + n : ℕ) : ℝ) +
        (HV.PCA.pcdTraceCost S τ n tr : ℝ) := by
      have : t + 1 + (3 + 3 * m) + n ≤ (wrapT + 1 + (3 + 3 * m) + n) + HV.PCA.pcdTraceCost S τ n tr := by
        omega
      exact_mod_cast this
    linarith
  refine hfin n m supp sc X tr τ _ _ hn hns hmD hscD hX hfv hlen ?_ hbase hT
  intro Q hQm
  obtain ⟨a, b, -, d⟩ := hQ Q hQm
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hs0 : (0 : ℝ) ≤ supp := by positivity
  refine ⟨le_trans a ?_, le_trans b ?_, d⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hn0
  · exact mul_le_mul_of_nonneg_right (by linarith) hs0

end ChenCapacityTerminals.Exact.PCG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.PC

open ChenCapacityTerminals.Exact

def RootedHeadlineCap (P : WordProgram) : Prop :=
  (∃ O, LawfulWordOracle O) ∧
  ∀ p q : ℕ, ∃ B : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 < B ∧ 0 < C ∧
    ∀ (G : IntegerInput) (r : ℕ), G.Valid → r < G.n → G.polynomial p q →
      ∀ W ≥ B * (Nat.log2 G.n + 1), ∀ O, LawfulWordOracle O →
        ∃ time trace out,
          WordRun P O 0 (TrulySubcubicAPSP.loadWords W (inputWords G (some r))) time trace out ∧
          WordOutput G (some r) out ∧
          (flowVolume trace : ℝ) ≤ C * supportSize G * Real.sqrt G.n * polylog G.n G.arcs.length k ∧
          (time + (inputWords G (some r)).length + G.n : ℕ) ≤
            C * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
            polylog G.n G.arcs.length k ∧
          (trace.length : ℝ) ≤ C * Real.sqrt G.n * polylog G.n G.arcs.length k ∧
          (∀ Q ∈ trace, (Q.graph.n : ℝ) ≤ C * G.n ∧
            (Q.graph.arcs.length : ℝ) ≤ C * supportSize G) ∧
          (∀ Q ∈ trace, ∀ e ∈ Q.graph.arcs, (e.capacity : ℝ) ≤ C * (G.n : ℝ) ^ (p + q + 6))

theorem RootedHeadlineCap.rooted {P : WordProgram} (h : RootedHeadlineCap P) :
    RootedHeadlineReduction P := by
  refine ⟨h.1, fun p q => ?_⟩
  obtain ⟨B, C, k, hB, hC, hR⟩ := h.2 p q
  refine ⟨B, C, k, hB, hC, fun G r hG hr hp W hW O hO => ?_⟩
  obtain ⟨time, trace, out, h1, h2, h3, h4, h5, h6, -⟩ := hR G r hG hr hp W hW O hO
  exact ⟨time, trace, out, h1, h2, h3, h4, h5, h6⟩

def PCGoal : Prop :=
  ∀ (P : WordProgram) (S : List TrulySubcubicAPSP.Instr),
    RootedHeadlineCap P → FastWordFlow S → ∃ T : List TrulySubcubicAPSP.Instr, HeadlineTime T

end ChenCapacityTerminals.Exact.PC


end


