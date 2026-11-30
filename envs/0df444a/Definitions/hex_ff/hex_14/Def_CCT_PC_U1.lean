-- Prove2me | Definitions.hex_ff.hex_14.Def_CCT_PC_U1
-- name    : CCT_PC_U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:15:32.192286+00:00
-- url     : https://prove2.me/theorems/ff144de6-37d1-5f0b-8a91-36cf532aa3aa
-- title:
--   Plain compilation of the flow-oracle reduction, support unit 1
-- statement:
--   Support unit 1 of the verified compilation of the rooted reduction into a plain word program, used to prove `compile_flow_oracle`: each oracle call is replaced by a nested run of a given fixed-pair flow program inside a dictionary-based virtual machine. It bundles the Lean modules `PCA_VMFlow`, `PCA_VMStub`, `PCA_VM5`, `PCD1`, `PCD2`, `PCD3` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1 (Theorem 1.1: each oracle call replaced by a fixed-pair flow algorithm) and Section 4; verified plain-program implementation.

import Definitions.hex_4d.hex_f9.Def_CCT_PC_U0
import Definitions.hex_79.hex_a4.Def_ChenCapacityTerminals_Exact_FlowCompilation

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem vfKeep.big {W : ℕ} {A A' : St W} {S : List (Fin NV)} (h : vfKeep A A' S)
    (hS : ∀ y ∈ S, y.val < 56) (x : Fin NV) (hx : 56 ≤ x.val) : A'.v x = A.v x :=
  h.1 x (by omega) (by omega) (by omega) (fun hm => by have := hS x hm; omega)

theorem vf_time_bound (count n X Y : ℕ) (hXY : X ≤ Y) (hY : 1 ≤ Y) :
    2 * (1000 * X) + 30 + ((4 + 3 * count) * (1000 * X + 50) + 6 * count + 60) +
      (2 + (4 + 4 * count + 2 * n)) + ((count + n) * (1000 * X + 115) + 20) +
      (8 * (4 + 3 * count + (count + n)) + 20)
      ≤ 5000 * (4 + 4 * count + 2 * n) * Y := by
  have a1 : (4 + 4 * count + 2 * n) * X ≤ (4 + 4 * count + 2 * n) * Y :=
    Nat.mul_le_mul_left _ hXY
  have a2 : (4 + 4 * count + 2 * n) ≤ (4 + 4 * count + 2 * n) * Y := Nat.le_mul_of_pos_right _ hY
  nlinarith [a1, a2]

theorem vf_time_final (t1 t2 t3 t4 t5 s count n X Y creq cresp D : ℕ) (hXY : X ≤ Y) (hY : 1 ≤ Y)
    (ht1 : t1 ≤ creq + cresp + 2 * (cGet * X) + 30)
    (ht2 : t2 ≤ (4 + 3 * count) * (cGet * X + 50) + 6 * count + 60)
    (ht3 : t3 = 2 + (4 + 4 * count + 2 * n)) (ht4 : t4 ≤ s + 20)
    (hs : s ≤ (count + n) * (cGet * X + 115) + cIns * D)
    (ht5 : t5 ≤ 8 * (4 + 3 * count + (count + n)) + 20) :
    t1 + (t2 + (t3 + (t4 + t5))) ≤ creq + cresp + cFlow * (4 + 4 * count + 2 * n) * Y +
      cIns * D := by
  have hT := vf_time_bound count n X Y hXY hY
  have e1 : cFlow = 5000 := rfl
  have e2 : cGet = 1000 := rfl
  rw [e1]; rw [e2] at ht1 ht2 hs
  omega

theorem flowBlock_spec : FlowBlockSpec := by
  intro W O req resp hq1 hq2 hr1 hr2 A mP pc N0 N1 hrel hvalid hbound
  obtain ⟨M0, M1, hd0, hd1, hmP, hpc, hrun, hone, hqb0, hqbe⟩ := hrel
  generalize hQ : readQuery mP req = Q at hvalid hbound ⊢
  obtain ⟨b, hb⟩ : ∃ b, (mP req).toInt = b := ⟨_, rfl⟩
  obtain ⟨count, hcount⟩ : ∃ c, (mP (b + 1)).toNat = c := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ c, (mP b).toNat = c := ⟨_, rfl⟩
  have hlen : Q.graph.arcs.length = count := by rw [← hQ, ← hcount]; simp [readQuery, hb]
  have hQn : Q.graph.n = n := by rw [← hQ, ← hn]; simp [readQuery, hb]
  obtain ⟨qb, hqbN⟩ : ∃ q, (A.v vQB).toInt.toNat = q := ⟨_, rfl⟩
  have hqb : (A.v vQB).toInt = qb := by omega
  rw [hqbN] at hbound
  rw [hlen, hQn] at hbound ⊢
  obtain ⟨hwin, hsz⟩ := hbound
  have hW : 4 ≤ W := by
    by_contra h
    have h0 : W - 3 = 0 := by omega
    rw [h0] at hsz; simp at hsz
  have hW3 : 3 ≤ W := by omega
  have hszZ : (qb : ℤ) + 8 * ((N0 + N1 + (4 + 4 * count + 2 * n) : ℕ) : ℤ) + 8 < 2 ^ (W - 3) := by
    exact_mod_cast hsz
  have h12 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have h23 : (2 : ℤ) ^ (W - 2) = 2 * 2 ^ (W - 3) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨G, hGdef⟩ : ∃ G, G = cGet * (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 1) ^ 2 :=
    ⟨_, rfl⟩
  have hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G := hGdef ▸ vf_G_mono (by omega)
  have hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G := hGdef ▸ vf_G_mono (by omega)
  have hw0 : Win W (4 * N0 + 4) := vf_win_mono (by omega) hwin
  have hw1 : Win W (4 * N1 + 4) := vf_win_mono (by omega) hwin
  have hds : vfDS A M0 M1 N0 N1 := ⟨hd0, hd1⟩
  have hreqM : M0 (BitVec.ofInt W req) = mP req := by
    rw [hmP, vf_vmem_R0 (by omega) hq1 hq2]
  have hrespM : M0 (BitVec.ofInt W resp) = mP resp := by
    rw [hmP, vf_vmem_R0 (by omega) hr1 hr2]
  have key : vfRC O (flowBlock req resp) A [Q] (fun t A' => ∃ N0' N1', N0 ≤ N0' ∧ N1 ≤ N1' ∧
      N0' + N1' ≤ N0 + N1 + (4 + 4 * count + 2 * n) ∧
      VRel A' (writeAnswer mP (mP resp).toInt Q (O Q)) (pc + 1) N0' N1' ∧ VFrame A A' ∧
      t ≤ cC req + cC resp + cFlow * (4 + 4 * count + 2 * n) *
        (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 2) ^ 2 +
        cIns * ((isum N0' - isum N0) + (isum N1' - isum N1))) := by
    rw [show flowBlock req resp = seqs ([.setc vA req, vget vA vBASE, .setc vA resp, vget vA vRB,
      .mov vEP vQB, .setc vOFF 0] ++ ([qword, qword, qword, qword, .add vT vQB vONE,
      .eget vCNT vT, .eget vNN vQB, .setc vC 0, .sub vC vC vCNT,
      .loop vC (seqs [qword, qword, qword, .add vC vC vONE])] ++ ([.mov vAB vEP, .flow vQB vAB] ++
      ([.setc vOFF 0, .mov vEP vAB, .setc vC 0, .sub vC vC vCNT, .sub vC vC vNN,
      .loop vC (seqs [.eget vX vEP, vwriteX vRB vOFF vX, .add vEP vEP vONE, .add vOFF vOFF vONE,
        .add vC vC vONE])] ++
      [.setc vZ 0, .mov vT vQB, .sub vC vQB vEP,
      .loop vC (seqs [.eset vT vZ, .add vT vT vONE, .add vC vC vONE]), .add vPC vPC vONE]))))
      from rfl]
    rw [show [Q] = ([] : List IntegerQuery) ++ ([] ++ ([Q] ++ ([] ++ []))) from rfl]

    refine vfRC.seqs_append _ _ (vf_phase1 (O := O) req resp hds hw0 hG0) ?_
    rintro t1 A1 ⟨ht1, hds1, hB1, hRB1, hEP1, hOFF1, hk1, he1⟩
    have hqb1 : (A1.v vQB).toInt = qb := by rw [hk1.get vQB (by decide), hqb]

    refine vfRC.seqs_append _ _ (vf_phase2 (O := O) hW3 hds1 hw0 hw1 hG0 hG1 (b := b)
      (qb := qb) (count := count) (n := n) (by rw [hB1, hreqM, hb]) hqb1
      (by rw [hEP1, hk1.get vQB (by decide)]) hOFF1 (by rw [hk1.get vONE (by decide), hone])
      (by rw [← hmP]; exact hcount) (by rw [← hmP]; exact hn) (by push_cast at hszZ; omega)) ?_
    rintro t2 A2 ⟨ht2, ⟨hds2, hEP2, hOFF2, he2, hk2⟩, hCNT2, hNN2⟩
    have hqb2 : (A2.v vQB).toInt = qb := by rw [hk2.get vQB (by decide), hqb1]
    have hQ2 : readE A2.e qb = Q := by
      rw [← hQ]
      refine vf_readE_copy hb (fun j h1 h2 => ?_)
      rw [he2 j, if_pos ⟨h1, by rw [hcount] at h2; exact h2⟩, hmP]

    refine vfRC.seqs_append _ _ (vf_phase3 (O := O) (ab := qb + (4 + 3 * count)) hqb2
      (by rw [hEP2]; push_cast; ring) hQ2 hvalid) ?_
    rintro t3 A3 ⟨ht3, hv3, ha3, he3⟩
    rw [hlen, hQn] at ht3
    have hds3 : vfDS A3 M0 M1 N0 N1 :=
      (hds2.setv vAB (A2.v vEP) (by decide) (by decide)).congr (by rw [hv3]) (by rw [hv3])
        (fun t _ => by rw [ha3]; rfl)
    have g3 : ∀ x : Fin NV, x ≠ vAB → A3.v x = A2.v x := fun x hx => by
      rw [hv3, St.setv_v, if_neg hx]
    have hone3 : A3.v vONE = 1 := by
      rw [g3 vONE (by decide), hk2.get vONE (by decide), hk1.get vONE (by decide), hone]

    refine vfRC.seqs_append _ _ (vf_phase4 (O := O) hW3 (Nt := N0 + N1 + (4 + 4 * count + 2 * n))
      (G := G) (rb := (mP resp).toInt) (ab := qb + (4 + 3 * count)) (count := count) (n := n)
      hds3 (by rw [hv3]; simp only [St.setv_v, ↓reduceIte]; rw [hEP2]; push_cast; ring)
      (by rw [g3 vCNT (by decide)]; exact hCNT2) (by rw [g3 vNN (by decide)]; exact hNN2)
      (by rw [g3 vRB (by decide), hk2.get vRB (by decide), hRB1, hrespM]) hone3 he3
      (by omega) hwin (by rw [hGdef]) (by push_cast at hszZ ⊢; omega)
      (by push_cast at hszZ ⊢; omega)) ?_
    rintro t4 A4 ⟨s, ⟨N0', N1', M0', M1', hn0, hn1, hn01, hds4, hmap4, hEP4, hOFF4, hC4, he4,
      hk4, hs⟩, ht4⟩
    have hpc4 : A4.v vPC = BitVec.ofNat W pc := by
      rw [hk4.get vPC (by decide), g3 vPC (by decide), hk2.get vPC (by decide),
        hk1.get vPC (by decide), hpc]

    refine (vf_phase5 (O := O) hW3 (qb := qb) (L := 4 + 3 * count + (count + n)) (pc := pc) hds4
      (by rw [hk4.get vQB (by decide), g3 vQB (by decide), hqb2])
      (by rw [hEP4]; push_cast; ring) (by rw [hk4.get vONE (by decide), hone3]) hpc4
      (by push_cast at hszZ ⊢; omega)).mono ?_
    rintro t5 A5 ⟨ht5, hds5, he5, hpc5, hk5, ha5⟩
    have k3 : vfKeep A2 A3 [vA, vBASE, vRB, vEP, vOFF, vX, vADR, vF, vT, vCNT, vNN, vC, vAB, vZ,
        vPC] :=
      ⟨fun x _ _ _ h4 => g3 x (by rintro rfl; exact h4 (by decide)), fun t _ => by rw [ha3]⟩
    have kAll : vfKeep A A5 [vA, vBASE, vRB, vEP, vOFF, vX, vADR, vF, vT, vCNT, vNN, vC, vAB, vZ,
        vPC] :=
      ((((hk1.sub (by decide)).trans (hk2.sub (by decide))).trans k3).trans
        (hk4.sub (by decide))).trans (hk5.sub (by decide))
    have heA : A5.e = A.e := by
      funext j
      rw [he5 j]
      split_ifs with h
      · exact (hqbe j (by rw [hqbN]; exact h.1)).symm
      · rw [he4]
        simp only [writeE, hlen, hQn]
        rw [if_neg (by omega), if_neg (by omega), he2 j, if_neg (by omega), he1]
    refine ⟨N0', N1', hn0, hn1, by omega, ⟨M0', M1', hds5.1, hds5.2, fun a => ?_, hpc5,
      by rw [kAll.get vRUN (by decide), hrun], by rw [kAll.get vONE (by decide), hone],
      by rw [kAll.get vQB (by decide)]; exact hqb0,
      by rw [kAll.get vQB (by decide), heA]; exact hqbe⟩,
      ⟨fun x hx => kAll.big (by decide) x hx, fun t ht => kAll.2 t ht, heA,
        kAll.get vQB (by decide)⟩, ?_⟩
    · rw [vf_writeAnswer_eq mP A2.e (mP resp).toInt (qb + (4 + 3 * count)), hmap4 a, hlen, hQn,
        ← hmP]
    · have hXY : (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 1) ^ 2 ≤
          (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) _
      have hY : 1 ≤ (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 2) ^ 2 :=
        Nat.one_le_pow _ _ (by omega)
      subst hGdef
      exact vf_time_final _ _ _ _ _ _ _ _ _ _ _ _ _ hXY hY ht1 ht2 ht3 ht4 hs ht5
  obtain ⟨t, A', E, N0', N1', h1, h2, h3, h4, h5, h6⟩ := key
  exact ⟨N0', N1', t, A', h1, h2, h3, E, h4, h5, h6⟩

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false
namespace ChenCapacityTerminals.Exact.HV.PCA
theorem flowBlock_spec_stub : FlowBlockSpec := flowBlock_spec
end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def KP (P : WordProgram) : ℕ := 8 * P.length + 200 + (P.map insC).sum

def VOut (A : St W) (m : ℤ → BitVec W) (N0 N1 : ℕ) : Prop :=
  ∃ M0 M1 : BitVec W → BitVec W,
    DInv J0 A M0 N0 ∧ DInv J1 A M1 N1 ∧ (∀ a, m a = VMem W M0 M1 a) ∧ A.v vONE = 1 ∧
    0 ≤ (A.v vQB).toInt ∧ ∀ j, (A.v vQB).toInt.toNat ≤ j → A.e j = 0

theorem vm_disp (hW : 1 ≤ W) (P : WordProgram) (hlen : P.length < 2 ^ (W - 1)) {A : St W}
    {m : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A m pc N0 N1) {ins : WordInstruction}
    (hi : P[pc]? = some ins) :
    ∃ B, VRel B m pc N0 N1 ∧ VFrame A B ∧ pc < P.length ∧ ins ∈ P ∧
      ∀ t tr B', HExec O (block ins) B t tr B' →
        HExec O (.seq (.mov vDIS vPC) (chain P)) A (2 + (t + 8 * pc + 2)) tr B' := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hi
  have hmem : ins ∈ P := List.mem_iff_getElem?.mpr ⟨pc, hi⟩
  obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := id h
  set A1 := A.setv vDIS (A.v vPC) with hA1
  have s1 : Same A A1 := ⟨rfl, rfl, fun x _ hx => by simp [hA1, hx]⟩
  obtain ⟨B, hs, hB⟩ := chain_disp (O := O) hW P pc ins hi (by omega) A1 (by simp [hA1, hp])
    (by simp [hA1, ho, show vONE ≠ vDIS by decide])
  refine ⟨B, h.same (s1.trans hs), VFrame.same (s1.trans hs), hlt, hmem, fun t tr B' hb => ?_⟩
  exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.mov _ _ _) (hB t tr B' hb)).pcaCast rfl (by simp)

theorem win_mono {a b : ℕ} (h : a ≤ b) (hw : Win W b) : Win W a := by unfold Win at *; omega

theorem insC_le {P : WordProgram} {ins : WordInstruction} (h : ins ∈ P) :
    insC ins ≤ (P.map insC).sum := List.le_sum_of_mem (List.mem_map_of_mem h)

theorem vm_run (hW : 1 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (Nmax QB : ℕ) (hB : VBound W Nmax QB) :
    ∀ pc m time trace out, WordRun P O pc m time trace out →
    ∀ (A : St W) (N0 N1 : ℕ), VRel A m pc N0 N1 → (A.v vQB).toInt.toNat = QB →
      N0 + N1 + time ≤ Nmax →
      ∃ t A' N0' N1', HExec O (vmLoop P) A t trace A' ∧ VOut A' out N0' N1' ∧ VFrame A A' ∧
        N0 ≤ N0' ∧ N1 ≤ N1' ∧ N0' + N1' ≤ Nmax ∧
        t + cIns * (isum N0 + isum N1) ≤
          time * (KP P + cFlow * (Nat.size Nmax + 2) ^ 2) + cIns * (isum N0' + isum N1') := by
  have hrun : ∀ (A : St W) (m : ℤ → BitVec W) (pc N0 N1 : ℕ), VRel A m pc N0 N1 →
      (A.v vRUN).toInt < 0 := by
    intro A m pc N0 N1 h
    obtain ⟨-, -, -, -, -, -, hr, -⟩ := h
    rw [hr, toInt_ofInt_inR hW ⟨by
      have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
      omega, by have : (0 : ℤ) < 2 ^ (W - 1) := by positivity
                omega⟩]; omega
  have hKP : ∀ ins ∈ P, 8 * P.length + 200 + insC ins ≤ KP P := by
    intro ins hi; have := insC_le hi; unfold KP; omega
  intro pc m time trace out hr
  induction hr with
  | halt pc m h =>
    intro A N0 N1 hv hq hN
    obtain ⟨B, hvB, hfB, hlt, hmem, hE⟩ := vm_disp (O := O) hW P hlen hv h
    set B' := B.setv vRUN (BitVec.ofInt W 0) with hB'
    have E1 := hE _ _ _ (HExec.setc vRUN 0 B)
    have hstop : ¬ (B'.v vRUN).toInt < 0 := by simp [hB']
    refine ⟨_, B', N0, N1, HExec.loopT _ _ _ _ _ _ _ _ _ (hrun A m pc N0 N1 hv) E1
        (HExec.loopF _ _ _ hstop), ?_, ?_, le_rfl, le_rfl, by omega, ?_⟩
    · obtain ⟨M0, M1, h0, h1, hm, -, -, ho, hq0, hz⟩ := hvB
      exact ⟨M0, M1, vm_dinv_setv h0 _ (by decide) _, vm_dinv_setv h1 _ (by decide) _, hm,
        by simp [hB', ho, show vONE ≠ vRUN by decide],
        by simp [hB', show vQB ≠ vRUN by decide, hq0],
        by simpa [hB', show vQB ≠ vRUN by decide] using hz⟩
    · refine hfB.trans ⟨fun x hx => ?_, fun _ _ => rfl, rfl, by simp [hB', show vQB ≠ vRUN by decide]⟩
      have : x ≠ vRUN := fun e => by rw [e] at hx; revert hx; decide
      simp [hB', this]
    · have := hKP _ hmem
      rw [cC_0]; omega
  | scalar pc pc' m m' out time trace i h step rest ih =>
    intro A N0 N1 hv hq hN
    obtain ⟨B, hvB, hfB, hlt, hmem, hE⟩ := vm_disp (O := O) hW P hlen hv h
    have hw : Win W (4 * N0 + 8) := win_mono (by omega) hB.1
    obtain ⟨N0'', t1, A2, hN1, hN2, E1, hv2, hf2, ht1⟩ :=
      vm_scalar (O := O) hW i (hP _ hmem) step hvB hw
    have hq2 : (A2.v vQB).toInt.toNat = QB := by rw [hf2.2.2.2, hfB.2.2.2, hq]
    obtain ⟨t2, A3, N0', N1', E2, ho, hf3, h1, h2, h3, ht2⟩ :=
      ih A2 N0'' N1 hv2 hq2 (by omega)
    refine ⟨_, A3, N0', N1', (HExec.loopT _ _ _ _ _ _ _ _ _ (hrun A m pc N0 N1 hv) (hE _ _ _ E1)
        E2).pcaCast rfl (by simp), ho, (hfB.trans hf2).trans hf3, by omega, h2, h3, ?_⟩
    have hk := hKP _ hmem
    have hs : (Nat.size N0 + 1) ^ 2 ≤ (Nat.size Nmax + 2) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.size_le_size (show N0 ≤ Nmax by omega); omega) 2
    have hs2 : cGet * (Nat.size N0 + 1) ^ 2 ≤ cGet * (Nat.size Nmax + 2) ^ 2 :=
      Nat.mul_le_mul_left _ hs
    rw [add_mul, one_mul]
    generalize time * (KP P + cFlow * (Nat.size Nmax + 2) ^ 2) = TK at *
    generalize cGet * (Nat.size N0 + 1) ^ 2 = g at *
    unfold cFlow
    generalize (Nat.size Nmax + 2) ^ 2 = S at *
    simp only [cGet, cIns] at *
    omega
  | flow pc m out time trace req resp h valid rest ih =>
    intro A N0 N1 hv hq hN
    obtain ⟨B, hvB, hfB, hlt, hmem, hE⟩ := vm_disp (O := O) hW P hlen hv h
    have hg : InR W req ∧ InR W resp := hP _ hmem
    set c := 4 + 4 * (readQuery m req).graph.arcs.length + 2 * (readQuery m req).graph.n with hc
    have hqB : (B.v vQB).toInt.toNat = QB := by rw [hfB.2.2.2, hq]
    have hbd : VBound W (N0 + N1 + c) (B.v vQB).toInt.toNat := by
      rw [hqB]; obtain ⟨b1, b2⟩ := hB; exact ⟨win_mono (by omega) b1, by omega⟩
    obtain ⟨N0'', N1'', t1, A2, hN1, hN2, hN3, E1, hv2, hf2, ht1⟩ :=
      flowBlock_spec_stub W O req resp hg.1.1 hg.1.2 hg.2.1 hg.2.2 B m pc N0 N1 hvB valid hbd
    have hq2 : (A2.v vQB).toInt.toNat = QB := by rw [hf2.2.2.2, hqB]
    obtain ⟨t2, A3, N0', N1', E2, ho, hf3, h1, h2, h3, ht2⟩ :=
      ih A2 N0'' N1'' hv2 hq2 (by omega)
    refine ⟨_, A3, N0', N1', (HExec.loopT _ _ _ _ _ _ _ _ _ (hrun A m pc N0 N1 hv) (hE _ _ _ E1)
        E2).pcaCast rfl (by simp), ho, (hfB.trans hf2).trans hf3, by omega, by omega, h3, ?_⟩
    have hk := hKP _ hmem
    simp only [insC] at hk
    have hc4 : 4 ≤ c := by omega
    have hs : (Nat.size (N0 + N1 + c) + 2) ^ 2 ≤ (Nat.size Nmax + 2) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.size_le_size (show N0 + N1 + c ≤ Nmax by omega); omega) 2
    have e1 : cFlow * c * (Nat.size (N0 + N1 + c) + 2) ^ 2 ≤ c * (cFlow * (Nat.size Nmax + 2) ^ 2) := by
      rw [mul_comm cFlow c, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    have e2 : KP P ≤ c * KP P := Nat.le_mul_of_pos_left _ (by omega)
    have i1 := isum_mono hN1
    have i2 := isum_mono hN2
    have e3 : time + 4 + 4 * (readQuery m req).graph.arcs.length + 2 * (readQuery m req).graph.n =
        time + c := by omega
    rw [e3, add_mul, mul_add c]
    rw [← hc] at ht1
    generalize time * (KP P + cFlow * (Nat.size Nmax + 2) ^ 2) = TK at *
    generalize c * KP P = cK at *
    generalize c * (cFlow * (Nat.size Nmax + 2) ^ 2) = cF at *
    generalize cFlow * c * (Nat.size (N0 + N1 + c) + 2) ^ 2 = F at *
    simp only [cIns] at *
    omega

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def pcdN : Fin NV := 56

def pcdR : Fin NV := 63

def pcdTemps : List (Fin NV) := [vT, vX, vC, vF, vA, vZ]

def pcdSV : List (Fin NV) := (List.finRange 64).filter (fun x => decide (x.val < 56 ∧ x ∉ pcdTemps))

def pcdSave : List (Fin NV) → List HS
  | [] => []
  | x :: xs => .eset vT x :: .add vT vT vX :: pcdSave xs

def pcdRest : List (Fin NV) → List HS
  | [] => []
  | x :: xs => .eget x vT :: .eset vT vZ :: .add vT vT vX :: pcdRest xs

def pcdSaveA (t : Fin NA) : HS :=
  seqs [.setc vF 0, .setc vC 0, .sub vC vC pcdN,
    .loop vC (seqs [.aget vA t vF, .eset vT vA, .add vT vT vX, .add vF vF vX, .add vC vC vX])]

def pcdRestA (t : Fin NA) : HS :=
  seqs [.setc vF 0, .setc vC 0, .sub vC vC pcdN,
    .loop vC (seqs [.eget vA vT, .aset t vF vA, .eset vT vZ, .add vT vT vX, .add vF vF vX,
      .add vC vC vX])]

def pcdNorm : HS :=
  seqs [.add vT vAB vCNT, .setc vC 0, .sub vC vC vNN,
    .loop vC (seqs [.eget vA vT, .sub vF vA vONE, .sub vX vONE vA, .setc vZ 0,
      .ite vF .skip (.ite vX .skip (.setc vZ 1)), .eset vT vZ, .add vT vT vONE, .add vC vC vONE])]

def pcdPre : List HS :=
  [.add vT vAB vCNT, .add vT vT vNN, .eset vT pcdR, .mov pcdR vT, .setc vX 1, .add vT vT vX]

def pcdArgs : List HS :=
  [.mov SPI.bW0 vQB, .sub SPI.bLEN vAB vQB, .add SPI.bN vCNT vNN, .add SPI.bQB vT vX,
    .mov SP.PCB.pcbOB vAB]

def pcdMid : List HS := [.mov vT pcdR, .setc vX 1, .add vT vT vX, .setc vZ 0]

def pcdPost : List HS := [.mov vT pcdR, .eget pcdR vT, .eset vT vZ]

def nestS (S : List TrulySubcubicAPSP.Instr) : HS :=
  seqs [seqs pcdPre, seqs (pcdSave pcdSV), pcdSaveA 0, pcdSaveA 1, seqs pcdArgs,
    SP.PCB.bbCallE S, seqs pcdMid, seqs (pcdRest pcdSV), pcdRestA 0, pcdRestA 1, seqs pcdPost,
    pcdNorm]

def flowBlockS (S : List TrulySubcubicAPSP.Instr) (req resp : ℤ) : HS :=
  seqs [ .setc vA req, vget vA vBASE,
         .setc vA resp, vget vA vRB,
         .mov vEP vQB, .setc vOFF 0,
         qword, qword, qword, qword,
         .add vT vQB vONE, .eget vCNT vT,
         .eget vNN vQB,
         .setc vC 0, .sub vC vC vCNT,
         .loop vC (seqs [ qword, qword, qword, .add vC vC vONE ]),
         .mov vAB vEP,
         nestS S,
         .setc vOFF 0, .mov vEP vAB,
         .setc vC 0, .sub vC vC vCNT, .sub vC vC vNN,
         .loop vC (seqs [ .eget vX vEP, vwriteX vRB vOFF vX, .add vEP vEP vONE,
                          .add vOFF vOFF vONE, .add vC vC vONE ]),
         .setc vZ 0, .mov vT vQB, .sub vC vQB vEP,
         .loop vC (seqs [ .eset vT vZ, .add vT vT vONE, .add vC vC vONE ]),
         .add vPC vPC vONE ]

def blockS (S : List TrulySubcubicAPSP.Instr) : WordInstruction → HS
  | .flow req resp => flowBlockS S req resp
  | .scalar i => block (.scalar i)

def chainS (S : List TrulySubcubicAPSP.Instr) : List WordInstruction → HS
  | [] => .skip
  | ins :: rest =>
    .seq (.sub vE vDIS vONE) (.ite vE (blockS S ins) (.seq (.mov vDIS vE) (chainS S rest)))

def vmLoopS (S : List TrulySubcubicAPSP.Instr) (P : WordProgram) : HS :=
  .loop vRUN (.seq (.mov vDIS vPC) (chainS S P))

theorem pcd_sv_nodup : pcdSV.Nodup := by decide

theorem pcd_sv_mem (x : Fin NV) : x ∈ pcdSV ↔ x.val < 56 ∧ x ∉ pcdTemps := by
  unfold pcdSV; simp

theorem pcd_sv_len : pcdSV.length = 50 := by decide

theorem pcd_sv_ne (x : Fin NV) (h : x ∈ pcdSV) : x ≠ vT ∧ x ≠ vX ∧ x ≠ vZ ∧ x ≠ pcdR := by
  rw [pcd_sv_mem] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact h2 (by decide)
  · exact h2 (by decide)
  · exact h2 (by decide)
  · revert h1; decide

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem pcd_getD_ne (xs : List (Fin NV)) (y : Fin NV) (hy : y ∉ xs) (hy0 : y ≠ 0) (i : ℕ) :
    xs.getD i 0 ≠ y := by
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[i]? with
  | none => simpa using hy0.symm
  | some z =>
    simp only [Option.getD_some]
    rintro rfl
    exact hy (List.mem_of_getElem? h)

theorem pcd_nat_ofNat (hW : 1 ≤ W) {p : ℕ} (hp : p < 2 ^ (W - 1)) (A : St W) (x : Fin NV)
    (h : A.v x = BitVec.ofNat W p) : 0 ≤ (A.v x).toInt ∧ A.nat x = p := by
  refine ⟨by rw [h, wx_toInt_ofNat hW hp]; omega, ?_⟩
  unfold St.nat; rw [h, wx_nat_ofNat hW hp]

theorem pcd_save (hW : 1 ≤ W) : ∀ (xs : List (Fin NV)) (A : St W) (p : ℕ), vT ∉ xs →
    A.v vT = BitVec.ofNat W p → A.v vX = 1 → p + xs.length < 2 ^ (W - 1) →
    ∃ A', HExec O (seqs (pcdSave xs)) A (2 * xs.length) [] A' ∧
      A'.v = Function.update A.v vT (BitVec.ofNat W (p + xs.length)) ∧ A'.a = A.a ∧
      ∀ j, A'.e j = if p ≤ j ∧ j < p + xs.length then A.v (xs.getD (j - p) 0) else A.e j
  | [], A, p, _, hT, _, _ => by
    refine ⟨A, HExec.skip A, ?_, rfl, fun j => by rw [if_neg (by simp)]⟩
    funext y; by_cases hy : y = vT
    · subst hy; simp [hT]
    · simp [Function.update, hy]
  | x :: xs, A, p, hxs, hT, hX, hb => by
    have hxT : x ≠ vT := fun h => hxs (h ▸ List.mem_cons_self ..)
    have hxsT : vT ∉ xs := fun h => hxs (List.mem_cons_of_mem _ h)
    simp only [List.length_cons] at hb ⊢
    obtain ⟨h0, hn⟩ := pcd_nat_ofNat hW (p := p) (by omega) A vT hT
    have E1 := HExec.eset (O := O) vT x A h0
    rw [hn] at E1
    set A1 := A.sete p (A.v x) with hA1
    have E2 := HExec.add (O := O) vT vT vX A1
    set A2 := A1.setv vT (A1.v vT + A1.v vX) with hA2
    have hT2 : A2.v vT = BitVec.ofNat W (p + 1) := by
      simp only [hA2, St.setv_v, if_true, hA1, St.sete_v, hT, hX, wx_ofNat_succ]
    have hX2 : A2.v vX = 1 := by
      simp only [hA2, St.setv_v, show vX ≠ vT by decide, if_false, hA1, St.sete_v, hX]
    obtain ⟨A', E3, hv, ha, he⟩ := pcd_save hW xs A2 (p + 1) hxsT hT2 hX2 (by omega)
    refine ⟨A', (HExec.seq0 E1 (HExec.seq0 E2 E3)).pcaCast (by ring) rfl, ?_, ?_, ?_⟩
    · rw [hv]; funext y
      by_cases hy : y = vT
      · subst hy; simp; congr 1; omega
      · simp [Function.update, hy, hA2, hA1]
    · rw [ha]; rfl
    · intro j
      rw [he j]
      have hne : ∀ i, xs.getD i 0 ≠ vT := pcd_getD_ne xs vT hxsT (by decide)
      by_cases h1 : p + 1 ≤ j ∧ j < p + 1 + xs.length
      · rw [if_pos h1, if_pos ⟨by omega, by omega⟩]
        simp only [hA2, St.setv_v, if_neg (hne _), hA1, St.sete_v]
        rw [show j - p = (j - (p + 1)) + 1 by omega, List.getD_cons_succ]
      · rw [if_neg h1]
        simp only [hA2, St.setv_e, hA1, St.sete_e]
        by_cases h2 : j = p
        · subst h2; rw [if_pos rfl, if_pos ⟨le_rfl, by omega⟩]; simp
        · rw [if_neg h2, if_neg (by omega)]

theorem pcd_rest (hW : 1 ≤ W) : ∀ (xs : List (Fin NV)) (A : St W) (p : ℕ), xs.Nodup →
    vT ∉ xs → vX ∉ xs → vZ ∉ xs →
    A.v vT = BitVec.ofNat W p → A.v vX = 1 → A.v vZ = 0 → p + xs.length < 2 ^ (W - 1) →
    ∃ A', HExec O (seqs (pcdRest xs)) A (3 * xs.length) [] A' ∧
      A'.v vT = BitVec.ofNat W (p + xs.length) ∧
      (∀ i (h : i < xs.length), A'.v xs[i] = A.e (p + i)) ∧
      (∀ y, y ∉ xs → y ≠ vT → A'.v y = A.v y) ∧ A'.a = A.a ∧
      ∀ j, A'.e j = if p ≤ j ∧ j < p + xs.length then 0 else A.e j
  | [], A, p, _, _, _, _, hT, _, _, _ => by
    refine ⟨A, HExec.skip A, by simpa using hT, fun i h => by simp at h, fun _ _ _ => rfl, rfl,
      fun j => by rw [if_neg (by simp)]⟩
  | x :: xs, A, p, hnd, hxsT, hxsX, hxsZ, hT, hX, hZ, hb => by
    have hxT : x ≠ vT := fun h => hxsT (h ▸ List.mem_cons_self ..)
    have hxX : x ≠ vX := fun h => hxsX (h ▸ List.mem_cons_self ..)
    have hxZ : x ≠ vZ := fun h => hxsZ (h ▸ List.mem_cons_self ..)
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hxn : x ∉ xs := (List.nodup_cons.mp hnd).1
    simp only [List.length_cons] at hb ⊢
    obtain ⟨h0, hn⟩ := pcd_nat_ofNat hW (p := p) (by omega) A vT hT
    have E1 := HExec.eget (O := O) x vT A h0
    rw [hn] at E1
    set A1 := A.setv x (A.e p) with hA1
    have hT1 : A1.v vT = BitVec.ofNat W p := by simp [hA1, hxT.symm, hT]
    obtain ⟨h01, hn1⟩ := pcd_nat_ofNat hW (p := p) (by omega) A1 vT hT1
    have E2 := HExec.eset (O := O) vT vZ A1 h01
    rw [hn1] at E2
    set A2 := A1.sete p (A1.v vZ) with hA2
    have E3 := HExec.add (O := O) vT vT vX A2
    set A3 := A2.setv vT (A2.v vT + A2.v vX) with hA3
    have hT3 : A3.v vT = BitVec.ofNat W (p + 1) := by
      simp only [hA3, St.setv_v, if_true, hA2, St.sete_v, hA1, if_neg hxX.symm, if_neg hxT.symm,
        hX, hT, wx_ofNat_succ]
    have hX3 : A3.v vX = 1 := by
      simp only [hA3, St.setv_v, show vX ≠ vT by decide, if_false, hA2, St.sete_v, hA1,
        if_neg hxX.symm, hX]
    have hZ3 : A3.v vZ = 0 := by
      simp only [hA3, St.setv_v, show vZ ≠ vT by decide, if_false, hA2, St.sete_v, hA1,
        if_neg hxZ.symm, hZ]
    obtain ⟨A', E4, hv1, hv2, hv3, ha, he⟩ := pcd_rest hW xs A3 (p + 1) hnd'
      (fun h => hxsT (List.mem_cons_of_mem _ h)) (fun h => hxsX (List.mem_cons_of_mem _ h))
      (fun h => hxsZ (List.mem_cons_of_mem _ h)) hT3 hX3 hZ3 (by omega)
    have heA3 : ∀ j, A3.e j = if j = p then 0 else A.e j := by
      intro j
      simp only [hA3, St.setv_e, hA2, St.sete_e, hA1, St.setv_v, if_neg hxZ.symm, hZ]
    refine ⟨A', (HExec.seq0 E1 (HExec.seq0 E2 (HExec.seq0 E3 E4))).pcaCast (by ring) rfl,
      by rw [hv1]; congr 1; omega, ?_, ?_, by rw [ha]; rfl, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [hv3 x hxn hxT]
        simp [hA3, hxT, hA2, hA1]
      | succ i =>
        simp only [List.getElem_cons_succ]
        rw [hv2 i (by simpa using hi), heA3, if_neg (by omega)]
        congr 1; ring
    · intro y hy hyT
      have hyx : y ≠ x := fun h => hy (h ▸ List.mem_cons_self ..)
      rw [hv3 y (fun h => hy (List.mem_cons_of_mem _ h)) hyT]
      simp [hA3, hyT, hA2, hA1, hyx]
    · intro j
      rw [he j, heA3]
      by_cases h1 : p + 1 ≤ j ∧ j < p + 1 + xs.length
      · rw [if_pos h1, if_pos ⟨by omega, by omega⟩]
      · rw [if_neg h1]
        by_cases h2 : j = p
        · rw [if_pos h2, if_pos ⟨by omega, by omega⟩]
        · rw [if_neg h2, if_neg (by omega)]

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def pcdAV (y : Fin NV) : Prop := y ≠ vT ∧ y ≠ vF ∧ y ≠ vC ∧ y ≠ vA

theorem pcd_saveA (hW : 1 ≤ W) (t : Fin NA) (A : St W) (p nw : ℕ)
    (hT : A.v vT = BitVec.ofNat W p) (hX : A.v vX = 1) (hN : A.v pcdN = BitVec.ofNat W nw)
    (hwin : Win W nw) (hb : p + nw < 2 ^ (W - 1)) :
    ∃ t' A', HExec O (pcdSaveA t) A t' [] A' ∧ t' ≤ nw * 40 + 20 ∧
      A'.v vT = BitVec.ofNat W (p + nw) ∧ (∀ y, pcdAV y → A'.v y = A.v y) ∧ A'.a = A.a ∧
      ∀ j, A'.e j = if p ≤ j ∧ j < p + nw then A.a t (j - p) else A.e j := by
  have hnw : nw < 2 ^ (W - 1) := by omega
  have hc0 := cC_0
  have hcA := cA_le t
  suffices H : vfRC O (pcdSaveA t) A [] (fun t' A' => t' ≤ nw * 40 + 20 ∧
      A'.v vT = BitVec.ofNat W (p + nw) ∧ (∀ y, pcdAV y → A'.v y = A.v y) ∧ A'.a = A.a ∧
      ∀ j, A'.e j = if p ≤ j ∧ j < p + nw then A.a t (j - p) else A.e j) by
    obtain ⟨t', A', E, h⟩ := H; exact ⟨t', A', E, h⟩
  unfold pcdSaveA
  simp only [seqs]
  refine vfRC.step (HExec.setc vF 0 A) ?_
  refine vfRC.step (HExec.setc vC 0 _) ?_
  refine vfRC.step (HExec.sub vC vC pcdN _) ?_
  set A1 := ((A.setv vF (BitVec.ofInt W 0)).setv vC (BitVec.ofInt W 0)) with hA1
  set A2 := A1.setv vC (A1.v vC - A1.v pcdN) with hA2
  have hC2 : A2.v vC = BitVec.ofInt W (((0 : ℕ) : ℤ) - nw) := by
    simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte, hN]
    exact wx_cnt0 nw
  refine vfRC.seq0 (vf_loop (O := O) vC _ nw
    (fun k tt B => B.v vT = BitVec.ofNat W (p + k) ∧ B.v vF = BitVec.ofNat W k ∧
      B.v vC = BitVec.ofInt W ((k : ℤ) - nw) ∧ (∀ y, pcdAV y → B.v y = A.v y) ∧ B.a = A.a ∧
      (∀ j, B.e j = if p ≤ j ∧ j < p + k then A.a t (j - p) else A.e j) ∧ tt ≤ k * 40)
    (fun k tt B hk h => by rw [h.2.2.1]; exact wx_cnt_toInt hW hk hnw) ?_ 0 A2 ⟨?_, ?_, hC2,
      ?_, rfl, fun j => by rw [if_neg (by omega)]; rfl, by simp⟩) ?_
  · intro k hk tt B ⟨hTB, hFB, hCB, hvB, haB, heB, ht⟩
    have hXB : B.v vX = 1 := by rw [hvB vX (by unfold pcdAV; decide), hX]
    have hpk : p + k < 2 ^ (W - 1) := by omega
    obtain ⟨hF0, hFn⟩ := pcd_nat_ofNat hW (p := k) (by omega) B vF hFB
    refine vfRC.step (HExec.aget vA t vF B hF0 (by rw [hFn]; exact wx_win_mono hk.le hwin)) ?_
    rw [hFn]
    set B1 := B.setv vA (B.a t k) with hB1
    obtain ⟨hT0, hTn⟩ := pcd_nat_ofNat hW (p := p + k) hpk B1 vT
      (by simp [hB1, show vT ≠ vA by decide, hTB])
    refine vfRC.step (HExec.eset vT vA B1 hT0) ?_
    rw [hTn]
    refine vfRC.step (HExec.add vT vT vX _) ?_
    refine vfRC.step (HExec.add vF vF vX _) ?_
    refine vfRC.step (HExec.add vC vC vX _) (vfRC.skip ?_)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, ↓reduceIte, hB1, hTB, hXB]
      rw [wx_ofNat_succ]; congr 1
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, ↓reduceIte, hB1, hFB, hXB]
      rw [wx_ofNat_succ]
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, ↓reduceIte, hB1, hCB, hXB]
      rw [wx_cnt_step]
    · intro y hy
      obtain ⟨h1, h2, h3, h4⟩ := hy
      simp only [St.setv_v, St.sete_v, hB1, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      exact hvB y ⟨h1, h2, h3, h4⟩
    · simp only [St.setv_a, St.sete_a, hB1]; exact haB
    · intro j
      simp only [St.setv_e, St.sete_e, hB1, St.setv_v, ↓reduceIte, haB]
      by_cases hj : j = p + k
      · rw [if_pos hj, if_pos ⟨by omega, by omega⟩, hj]; congr 1; omega
      · rw [if_neg hj, heB j]
        by_cases hj2 : p ≤ j ∧ j < p + k
        · rw [if_pos hj2, if_pos ⟨hj2.1, by omega⟩]
        · rw [if_neg hj2, if_neg (by omega)]
    · rw [Nat.add_mul, one_mul]; omega
  · simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte, hT, Nat.add_zero]
  · simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte]; simp
  · intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := hy
    simp only [hA2, hA1, St.setv_v, if_neg h2, if_neg h3]
  · rintro t3 B ⟨s, ⟨hTB, -, -, hvB, haB, heB, ht⟩, hts⟩
    refine vfRC.skip ⟨?_, hTB, hvB, haB, heB⟩
    omega

theorem pcd_restA (hW : 1 ≤ W) (t : Fin NA) (A : St W) (p nw : ℕ)
    (hT : A.v vT = BitVec.ofNat W p) (hX : A.v vX = 1) (hZ : A.v vZ = 0)
    (hN : A.v pcdN = BitVec.ofNat W nw) (hwin : Win W nw) (hb : p + nw < 2 ^ (W - 1)) :
    ∃ t' A', HExec O (pcdRestA t) A t' [] A' ∧ t' ≤ nw * 40 + 20 ∧
      A'.v vT = BitVec.ofNat W (p + nw) ∧ (∀ y, pcdAV y → A'.v y = A.v y) ∧
      (∀ s i, A'.a s i = if s = t ∧ i < nw then A.e (p + i) else A.a s i) ∧
      ∀ j, A'.e j = if p ≤ j ∧ j < p + nw then 0 else A.e j := by
  have hnw : nw < 2 ^ (W - 1) := by omega
  have hc0 := cC_0
  have hcA := cA_le t
  suffices H : vfRC O (pcdRestA t) A [] (fun t' A' => t' ≤ nw * 40 + 20 ∧
      A'.v vT = BitVec.ofNat W (p + nw) ∧ (∀ y, pcdAV y → A'.v y = A.v y) ∧
      (∀ s i, A'.a s i = if s = t ∧ i < nw then A.e (p + i) else A.a s i) ∧
      ∀ j, A'.e j = if p ≤ j ∧ j < p + nw then 0 else A.e j) by
    obtain ⟨t', A', E, h⟩ := H; exact ⟨t', A', E, h⟩
  unfold pcdRestA
  simp only [seqs]
  refine vfRC.step (HExec.setc vF 0 A) ?_
  refine vfRC.step (HExec.setc vC 0 _) ?_
  refine vfRC.step (HExec.sub vC vC pcdN _) ?_
  set A1 := ((A.setv vF (BitVec.ofInt W 0)).setv vC (BitVec.ofInt W 0)) with hA1
  set A2 := A1.setv vC (A1.v vC - A1.v pcdN) with hA2
  have hC2 : A2.v vC = BitVec.ofInt W (((0 : ℕ) : ℤ) - nw) := by
    simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte, hN]
    exact wx_cnt0 nw
  refine vfRC.seq0 (vf_loop (O := O) vC _ nw
    (fun k tt B => B.v vT = BitVec.ofNat W (p + k) ∧ B.v vF = BitVec.ofNat W k ∧
      B.v vC = BitVec.ofInt W ((k : ℤ) - nw) ∧ (∀ y, pcdAV y → B.v y = A.v y) ∧
      (∀ s i, B.a s i = if s = t ∧ i < k then A.e (p + i) else A.a s i) ∧
      (∀ j, B.e j = if p ≤ j ∧ j < p + k then 0 else A.e j) ∧ tt ≤ k * 40)
    (fun k tt B hk h => by rw [h.2.2.1]; exact wx_cnt_toInt hW hk hnw) ?_ 0 A2 ⟨?_, ?_, hC2,
      ?_, fun s i => by rw [if_neg (by omega)]; rfl, fun j => by rw [if_neg (by omega)]; rfl,
      by simp⟩) ?_
  · intro k hk tt B ⟨hTB, hFB, hCB, hvB, haB, heB, ht⟩
    have hXB : B.v vX = 1 := by rw [hvB vX (by unfold pcdAV; decide), hX]
    have hZB : B.v vZ = 0 := by rw [hvB vZ (by unfold pcdAV; decide), hZ]
    have hpk : p + k < 2 ^ (W - 1) := by omega
    obtain ⟨hT0, hTn⟩ := pcd_nat_ofNat hW (p := p + k) hpk B vT hTB
    refine vfRC.step (HExec.eget vA vT B hT0) ?_
    rw [hTn]
    set B1 := B.setv vA (B.e (p + k)) with hB1
    obtain ⟨hF0, hFn⟩ := pcd_nat_ofNat hW (p := k) (by omega) B1 vF
      (by simp [hB1, show vF ≠ vA by decide, hFB])
    refine vfRC.step (HExec.aset t vF vA B1 hF0 (by rw [hFn]; exact wx_win_mono hk.le hwin)) ?_
    rw [hFn]
    set B2 := B1.seta t k (B1.v vA) with hB2
    obtain ⟨hT0', hTn'⟩ := pcd_nat_ofNat hW (p := p + k) hpk B2 vT
      (by simp [hB2, hB1, show vT ≠ vA by decide, hTB])
    refine vfRC.step (HExec.eset vT vZ B2 hT0') ?_
    rw [hTn']
    refine vfRC.step (HExec.add vT vT vX _) ?_
    refine vfRC.step (HExec.add vF vF vX _) ?_
    refine vfRC.step (HExec.add vC vC vX _) (vfRC.skip ?_)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, St.seta_v, ↓reduceIte, hB2,
        hB1, hTB, hXB]
      rw [wx_ofNat_succ]; congr 1
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, St.seta_v, ↓reduceIte, hB2,
        hB1, hFB, hXB]
      rw [wx_ofNat_succ]
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, St.seta_v, ↓reduceIte, hB2,
        hB1, hCB, hXB]
      rw [wx_cnt_step]
    · intro y hy
      obtain ⟨h1, h2, h3, h4⟩ := hy
      simp only [St.setv_v, St.sete_v, St.seta_v, hB2, hB1, if_neg h1, if_neg h2, if_neg h3,
        if_neg h4]
      exact hvB y ⟨h1, h2, h3, h4⟩
    · intro s i
      simp only [St.setv_a, St.sete_a, hB2, St.seta_a, hB1, St.setv_v, ↓reduceIte, haB]
      by_cases hs : s = t
      · subst hs
        by_cases hi : i = k
        · rw [if_pos ⟨rfl, hi⟩, if_pos ⟨rfl, by omega⟩, hi, heB, if_neg (by omega)]
        · rw [if_neg (fun h => hi h.2)]
          by_cases hik : i < k
          · rw [if_pos ⟨rfl, hik⟩, if_pos ⟨rfl, by omega⟩]
          · rw [if_neg (fun h => hik h.2), if_neg (fun h => by omega)]
      · rw [if_neg (fun h => hs h.1), if_neg (fun h => hs h.1), if_neg (fun h => hs h.1)]
    · intro j
      simp only [St.setv_e, St.sete_e, St.seta_e, hB2, hB1, St.setv_v, St.seta_v,
        show vZ ≠ vA by decide, if_false, hZB]
      by_cases hj : j = p + k
      · rw [if_pos hj, if_pos ⟨by omega, by omega⟩]
      · rw [if_neg hj, heB j]
        by_cases hj2 : p ≤ j ∧ j < p + k
        · rw [if_pos hj2, if_pos ⟨hj2.1, by omega⟩]
        · rw [if_neg hj2, if_neg (by omega)]
    · rw [Nat.add_mul, one_mul]; omega
  · simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte, hT, Nat.add_zero]
  · simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte]; simp
  · intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := hy
    simp only [hA2, hA1, St.setv_v, if_neg h2, if_neg h3]
  · rintro t3 B ⟨s, ⟨hTB, -, -, hvB, haB, heB, ht⟩, hts⟩
    refine vfRC.skip ⟨?_, hTB, hvB, haB, heB⟩
    omega

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem pcd_isone (hW : 2 ≤ W) (x : BitVec W) (h1 : ¬ (x - 1).toInt < 0)
    (h2 : ¬ (1 - x).toInt < 0) : x = 1 := by
  have e : 1 - x = -(x - 1) := by rw [neg_sub]
  rw [e] at h2
  generalize hd : x - 1 = d at h1 h2
  by_cases hm : d = BitVec.intMin W
  · exfalso; apply h1; rw [hm, BitVec.toInt_intMin]
    have h3 : 2 ^ (W - 1) % 2 ^ W = 2 ^ (W - 1) :=
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [h3]; have := @Nat.one_le_two_pow (W - 1); omega
  · rw [BitVec.toInt_neg_of_ne_intMin hm] at h2
    have : d.toInt = (0 : BitVec W).toInt := by simp; omega
    have := BitVec.toInt_inj.mp this
    rw [this] at hd
    exact (sub_eq_zero.mp hd)

def pcdNrm (x : BitVec W) : BitVec W := if x = 1 then 1 else 0

theorem pcd_ite01 (hW : 2 ≤ W) (B : St W) (x : BitVec W) (hF : B.v vF = x - 1)
    (hX : B.v vX = 1 - x) :
    ∃ t', HExec O (.ite vF .skip (.ite vX .skip (.setc vZ 1))) (B.setv vZ (BitVec.ofInt W 0)) t'
      [] (B.setv vZ (pcdNrm x)) ∧ t' ≤ 14 := by
  have hc1 := cC_1
  have hF' : (B.setv vZ (BitVec.ofInt W 0)).v vF = x - 1 := by
    simp only [St.setv_v, show vF ≠ vZ by decide, if_false, hF]
  have hX' : (B.setv vZ (BitVec.ofInt W 0)).v vX = 1 - x := by
    simp only [St.setv_v, show vX ≠ vZ by decide, if_false, hX]
  by_cases hx : x = 1
  · subst hx
    have E := HExec.iteF (O := O) vF .skip (.ite vX .skip (.setc vZ 1)) _ _ _ []
      (by rw [hF']; simp)
      (HExec.iteF vX .skip (.setc vZ 1) _ _ _ [] (by rw [hX']; simp)
        (HExec.setc vZ 1 (B.setv vZ (BitVec.ofInt W 0))))
    refine ⟨cC 1 + 5 + 5, ?_, by omega⟩
    rw [vf_setv_setv] at E
    simpa [pcdNrm] using E
  · have hn : (B.setv vZ (pcdNrm x)) = B.setv vZ (BitVec.ofInt W 0) := by
      unfold pcdNrm; rw [if_neg hx]; simp
    rw [hn]
    by_cases h1 : (x - 1).toInt < 0
    · exact ⟨_, HExec.iteT _ _ _ _ _ _ _ (by rw [hF']; exact h1) (HExec.skip _), by omega⟩
    · have h2 : (1 - x).toInt < 0 := by
        by_contra h2; exact hx (pcd_isone hW x h1 h2)
      exact ⟨_, HExec.iteF _ _ _ _ _ _ _ (by rw [hF']; exact h1)
        (HExec.iteT _ _ _ _ _ _ _ (by rw [hX']; exact h2) (HExec.skip _)), by omega⟩

def pcdNV (y : Fin NV) : Prop :=
  y ≠ vT ∧ y ≠ vC ∧ y ≠ vA ∧ y ≠ vF ∧ y ≠ vX ∧ y ≠ vZ

theorem pcd_norm (hW : 2 ≤ W) (A : St W) (ab cnt n : ℕ)
    (hAB : A.v vAB = BitVec.ofNat W ab) (hCN : A.v vCNT = BitVec.ofNat W cnt)
    (hNN : A.v vNN = BitVec.ofNat W n) (hONE : A.v vONE = 1)
    (hb : ab + cnt + n < 2 ^ (W - 1)) :
    ∃ t' A', HExec O pcdNorm A t' [] A' ∧ t' ≤ n * 40 + 20 ∧
      (∀ y, pcdNV y → A'.v y = A.v y) ∧ A'.a = A.a ∧
      ∀ j, A'.e j = if ab + cnt ≤ j ∧ j < ab + cnt + n then pcdNrm (A.e j) else A.e j := by
  have hW1 : 1 ≤ W := by omega
  have hn : n < 2 ^ (W - 1) := by omega
  have hc0 := cC_0
  suffices H : vfRC O pcdNorm A [] (fun t' A' => t' ≤ n * 40 + 20 ∧
      (∀ y, pcdNV y → A'.v y = A.v y) ∧ A'.a = A.a ∧
      ∀ j, A'.e j = if ab + cnt ≤ j ∧ j < ab + cnt + n then pcdNrm (A.e j) else A.e j) by
    obtain ⟨t', A', E, h⟩ := H; exact ⟨t', A', E, h⟩
  unfold pcdNorm
  simp only [seqs]
  refine vfRC.step (HExec.add vT vAB vCNT A) ?_
  refine vfRC.step (HExec.setc vC 0 _) ?_
  refine vfRC.step (HExec.sub vC vC vNN _) ?_
  set A1 := ((A.setv vT (A.v vAB + A.v vCNT)).setv vC (BitVec.ofInt W 0)) with hA1
  set A2 := A1.setv vC (A1.v vC - A1.v vNN) with hA2
  have hC2 : A2.v vC = BitVec.ofInt W (((0 : ℕ) : ℤ) - n) := by
    simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte, hNN]
    exact wx_cnt0 n
  refine vfRC.seq0 (vf_loop (O := O) vC _ n
    (fun k tt B => B.v vT = BitVec.ofNat W (ab + cnt + k) ∧
      B.v vC = BitVec.ofInt W ((k : ℤ) - n) ∧ (∀ y, pcdNV y → B.v y = A.v y) ∧ B.a = A.a ∧
      (∀ j, B.e j = if ab + cnt ≤ j ∧ j < ab + cnt + k then pcdNrm (A.e j) else A.e j) ∧
      tt ≤ k * 40)
    (fun k tt B hk h => by rw [h.2.1]; exact wx_cnt_toInt hW1 hk hn) ?_ 0 A2 ⟨?_, hC2,
      ?_, rfl, fun j => by rw [if_neg (by omega)]; rfl, by simp⟩) ?_
  · intro k hk tt B ⟨hTB, hCB, hvB, haB, heB, ht⟩
    have hONEB : B.v vONE = 1 := by rw [hvB vONE (by unfold pcdNV; decide), hONE]
    have hpk : ab + cnt + k < 2 ^ (W - 1) := by omega
    obtain ⟨hT0, hTn⟩ := pcd_nat_ofNat hW1 (p := ab + cnt + k) hpk B vT hTB
    refine vfRC.step (HExec.eget vA vT B hT0) ?_
    rw [hTn]
    set x := B.e (ab + cnt + k) with hx
    have hxA : x = A.e (ab + cnt + k) := by rw [hx, heB, if_neg (by omega)]
    refine vfRC.step (HExec.sub vF vA vONE _) ?_
    refine vfRC.step (HExec.sub vX vONE vA _) ?_
    refine vfRC.step (HExec.setc vZ 0 _) ?_
    set B3 := ((B.setv vA x).setv vF ((B.setv vA x).v vA - (B.setv vA x).v vONE)).setv vX
      (((B.setv vA x).setv vF ((B.setv vA x).v vA - (B.setv vA x).v vONE)).v vONE -
        ((B.setv vA x).setv vF ((B.setv vA x).v vA - (B.setv vA x).v vONE)).v vA) with hB3
    have hF3 : B3.v vF = x - 1 := by
      simp (config := { decide := true }) only [hB3, St.setv_v, ↓reduceIte, hONEB]
    have hX3 : B3.v vX = 1 - x := by
      simp (config := { decide := true }) only [hB3, St.setv_v, ↓reduceIte, hONEB]
    obtain ⟨ti, Ei, hti⟩ := pcd_ite01 (O := O) hW B3 x hF3 hX3
    refine vfRC.step Ei ?_
    set B5 := B3.setv vZ (pcdNrm x) with hB5
    have hT5 : B5.v vT = BitVec.ofNat W (ab + cnt + k) := by
      simp (config := { decide := true }) only [hB5, hB3, St.setv_v, ↓reduceIte, hTB]
    obtain ⟨hT0', hTn'⟩ := pcd_nat_ofNat hW1 (p := ab + cnt + k) hpk B5 vT hT5
    refine vfRC.step (HExec.eset vT vZ B5 hT0') ?_
    rw [hTn']
    refine vfRC.step (HExec.add vT vT vONE _) ?_
    refine vfRC.step (HExec.add vC vC vONE _) (vfRC.skip ?_)
    have hONE5 : B5.v vONE = 1 := by
      simp (config := { decide := true }) only [hB5, hB3, St.setv_v, ↓reduceIte, hONEB]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, ↓reduceIte, hT5, hONE5]
      rw [wx_ofNat_succ]; rfl
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, ↓reduceIte, hONE5]
      simp (config := { decide := true }) only [hB5, hB3, St.setv_v, ↓reduceIte, hCB]
      rw [wx_cnt_step]
    · intro y hy
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
      simp only [St.setv_v, St.sete_v, hB5, hB3, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
        if_neg h5, if_neg h6]
      exact hvB y ⟨h1, h2, h3, h4, h5, h6⟩
    · simp only [St.setv_a, St.sete_a, hB5, hB3]; exact haB
    · intro j
      simp only [St.setv_e, St.sete_e, hB5, hB3, St.setv_v, ↓reduceIte]
      by_cases hj : j = ab + cnt + k
      · rw [if_pos hj, if_pos ⟨by omega, by omega⟩, hj, hxA]
      · rw [if_neg hj, heB j]
        by_cases hj2 : ab + cnt ≤ j ∧ j < ab + cnt + k
        · rw [if_pos hj2, if_pos ⟨hj2.1, by omega⟩]
        · rw [if_neg hj2, if_neg (by omega)]
    · rw [Nat.add_mul, one_mul]; omega
  · simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte, hAB, hCN,
      Nat.add_zero]
    rw [BitVec.ofNat_add]
  · intro y hy
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
    simp only [hA2, hA1, St.setv_v, if_neg h1, if_neg h2]
  · rintro t3 B ⟨s, ⟨-, -, hvB, haB, heB, ht⟩, hts⟩
    refine vfRC.skip ⟨?_, hvB, haB, heB⟩
    omega

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def pcdAns (Q : IntegerQuery) (m : ℤ → BitVec W) : IntegerAnswer :=
  ⟨(List.range Q.graph.arcs.length).map (fun i => (m ((queryWords Q).length + i : ℕ)).toNat),
    (Finset.range Q.graph.n).filter (fun v =>
      (m ((queryWords Q).length + Q.graph.arcs.length + v : ℕ)).toNat = 1)⟩

theorem pcd_arcWords_len (xs : List IntegerArc) : (arcWords xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [arcWords] at ih ⊢; omega

theorem pcd_qwords_len (Q : IntegerQuery) :
    (queryWords Q).length = 4 + 3 * Q.graph.arcs.length := by
  simp [queryWords, pcd_arcWords_len]; omega

theorem pcd_arcWords_getD : ∀ (xs : List IntegerArc) (i r : ℕ) (hi : i < xs.length), r < 3 →
    (arcWords xs).getD (3 * i + r) 0 =
      [((xs[i]).tail : ℤ), ((xs[i]).head : ℤ), ((xs[i]).capacity : ℤ)].getD r 0
  | [], i, r, hi, _ => by simp at hi
  | a :: xs, 0, r, _, hr => by
    simp only [arcWords, List.flatMap_cons, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add]
    rw [List.getD_append _ _ _ _ (by simp; omega)]
  | a :: xs, i + 1, r, hi, hr => by
    have ih := pcd_arcWords_getD xs i r (by simp at hi; omega) hr
    simp only [arcWords, List.flatMap_cons, List.getElem_cons_succ] at ih ⊢
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_cons, List.length_nil]
    rw [show 3 * (i + 1) + r - (0 + 1 + 1 + 1) = 3 * i + r by omega]
    exact ih

theorem pcd_ofInt_toNat (x : BitVec W) : BitVec.ofInt W ((x.toNat : ℕ) : ℤ) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem pcd_qwords_e (e : ℕ → BitVec W) (qb j : ℕ)
    (hj : j < 4 + 3 * (e (qb + 1)).toNat) :
    BitVec.ofInt W ((queryWords (readE e qb)).getD j 0) = e (qb + j) := by
  by_cases h4 : j < 4
  · unfold queryWords readE
    simp only
    rw [List.getD_append _ _ _ _ (by simp; omega)]
    interval_cases j <;> simp [pcd_ofInt_toNat]
  · obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 3 ∧ j = 4 + (3 * i + r) :=
      ⟨(j - 4) / 3, (j - 4) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    have hi : i < (e (qb + 1)).toNat := by omega
    unfold queryWords readE
    simp only
    rw [List.getD_append_right _ _ _ _ (by simp), show 4 + (3 * i + r) - List.length
      [((e qb).toNat : ℤ), (((List.range (e (qb + 1)).toNat).map _).length : ℤ),
        ((e (qb + 2)).toNat : ℤ), ((e (qb + 3)).toNat : ℤ)] = 3 * i + r by simp]
    rw [pcd_arcWords_getD _ i r (by simpa using hi) hr]
    simp only [List.getElem_map, List.getElem_range]
    interval_cases r
    · simp; congr 1; omega
    · simp; congr 1; omega
    · simp; congr 1; omega

theorem pcd_toNat_one (hW : 2 ≤ W) (y : BitVec W) : y.toNat = 1 ↔ y = 1 := by
  have h1 : (1 : BitVec W).toNat = 1 := by
    rw [show (1 : BitVec W) = BitVec.ofNat W 1 from rfl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, h1]
  · rintro rfl; exact h1

theorem pcd_writeE (hW : 2 ≤ W) (e e' : ℕ → BitVec W) (ab : ℕ) (Q : IntegerQuery)
    (m : ℤ → BitVec W)
    (he' : ∀ j, e' j = if ab ≤ j ∧ j < ab + Q.graph.arcs.length then
        m (((queryWords Q).length + (j - ab) : ℕ) : ℤ)
      else if ab + Q.graph.arcs.length ≤ j ∧ j < ab + Q.graph.arcs.length + Q.graph.n then
        pcdNrm (m (((queryWords Q).length + (j - ab) : ℕ) : ℤ))
      else e j) :
    e' = writeE e ab Q (pcdAns Q m) := by
  funext j
  rw [he' j]
  unfold writeE pcdAns
  simp only
  by_cases h1 : ab ≤ j ∧ j < ab + Q.graph.arcs.length
  · rw [if_pos h1, if_pos h1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : ab + Q.graph.arcs.length ≤ j ∧ j < ab + Q.graph.arcs.length + Q.graph.n
    · rw [if_pos h2, if_pos h2]
      have hv : j - ab - Q.graph.arcs.length ∈ (Finset.range Q.graph.n).filter (fun v =>
          (m ((queryWords Q).length + Q.graph.arcs.length + v : ℕ)).toNat = 1) ↔
          m (((queryWords Q).length + (j - ab) : ℕ) : ℤ) = 1 := by
        rw [Finset.mem_filter, Finset.mem_range,
          show (queryWords Q).length + Q.graph.arcs.length + (j - ab - Q.graph.arcs.length) =
            (queryWords Q).length + (j - ab) by omega, pcd_toNat_one hW]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨by omega, h⟩
      unfold pcdNrm
      by_cases hm : m (((queryWords Q).length + (j - ab) : ℕ) : ℤ) = 1
      · rw [if_pos hm, if_pos (hv.mpr hm)]; rfl
      · rw [if_neg hm, if_neg (fun h => hm (hv.mp h))]; rfl
    · rw [if_neg h2, if_neg h2]

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem pcd_ofNat_sub (a b : ℕ) : BitVec.ofNat W (a + b) - BitVec.ofNat W a = BitVec.ofNat W b := by
  rw [BitVec.ofNat_add]; simp

def pcdFront : List HS := [seqs pcdPre, seqs (pcdSave pcdSV), pcdSaveA 0, pcdSaveA 1, seqs pcdArgs]

theorem pcd_front (hW : 2 ≤ W) (A : St W) (qb len count n nw : ℕ)
    (hQB : A.v vQB = BitVec.ofNat W qb) (hAB : A.v vAB = BitVec.ofNat W (qb + len))
    (hCN : A.v vCNT = BitVec.ofNat W count) (hNN : A.v vNN = BitVec.ofNat W n)
    (hN : A.v pcdN = BitVec.ofNat W nw) (hwin : Win W nw)
    (hb : qb + len + count + n + 52 + 2 * nw < 2 ^ (W - 1)) :
    ∃ t B, HExec O (seqs pcdFront) A t [] B ∧ t ≤ 80 * nw + 200 ∧
      B.v SPI.bW0 = BitVec.ofNat W qb ∧ B.v SPI.bLEN = BitVec.ofNat W len ∧
      B.v SPI.bN = BitVec.ofNat W (count + n) ∧
      B.v SPI.bQB = BitVec.ofNat W (qb + len + count + n + 52 + 2 * nw) ∧
      B.v SP.PCB.pcbOB = BitVec.ofNat W (qb + len) ∧
      B.v pcdR = BitVec.ofNat W (qb + len + count + n) ∧
      (∀ y : Fin NV, 56 ≤ y.val → y ≠ pcdR → B.v y = A.v y) ∧ B.a = A.a ∧
      (∀ j, (j < qb + len + count + n ∨ qb + len + count + n + 51 + 2 * nw ≤ j) →
        B.e j = A.e j) ∧
      B.e (qb + len + count + n) = A.v pcdR ∧
      (∀ i < 50, B.e (qb + len + count + n + 1 + i) = A.v (pcdSV.getD i 0)) ∧
      (∀ i < nw, B.e (qb + len + count + n + 51 + i) = A.a 0 i) ∧
      (∀ i < nw, B.e (qb + len + count + n + 51 + nw + i) = A.a 1 i) := by
  have hW1 : 1 ≤ W := by omega
  set P0 := qb + len + count + n with hP0
  have hc1 := cC_1

  have E1 := HExec.add (O := O) vT vAB vCNT A
  set A1 := A.setv vT (A.v vAB + A.v vCNT) with hA1
  have E2 := HExec.add (O := O) vT vT vNN A1
  set A2 := A1.setv vT (A1.v vT + A1.v vNN) with hA2
  have hT2 : A2.v vT = BitVec.ofNat W P0 := by
    simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte, hAB, hCN, hNN]
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  obtain ⟨h0, hn0⟩ := pcd_nat_ofNat hW1 (p := P0) (by omega) A2 vT hT2
  have E3 := HExec.eset (O := O) vT pcdR A2 h0
  rw [hn0] at E3
  set A3 := A2.sete P0 (A2.v pcdR) with hA3
  have E4 := HExec.mov (O := O) pcdR vT A3
  set A4 := A3.setv pcdR (A3.v vT) with hA4
  have E5 := HExec.setc (O := O) vX 1 A4
  set A5 := A4.setv vX (BitVec.ofInt W 1) with hA5
  have E6 := HExec.add (O := O) vT vT vX A5
  set A6 := A5.setv vT (A5.v vT + A5.v vX) with hA6
  have Epre : HExec O (seqs pcdPre) A (1 + (1 + (1 + (2 + (cC 1 + (1 + 0)))))) [] A6 :=
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_cons E4
      (HExec.seqs_cons E5 (HExec.seqs_cons E6 (HExec.seqs_nil _))))))
  have hX6 : A6.v vX = 1 := by
    simp (config := { decide := true }) only [hA6, hA5, St.setv_v, ↓reduceIte]; simp
  have hT6 : A6.v vT = BitVec.ofNat W (P0 + 1) := by
    simp (config := { decide := true }) only [hA6, hA5, hA4, hA3, St.setv_v, St.sete_v,
      ↓reduceIte, hT2]
    rw [← wx_ofNat_succ]; simp
  have hv6 : ∀ y, y ≠ vT → y ≠ pcdR → y ≠ vX → A6.v y = A.v y := by
    intro y h1 h2 h3
    simp [hA6, hA5, hA4, hA3, hA2, hA1, h1, h2, h3]
  have hR6 : A6.v pcdR = BitVec.ofNat W P0 := by
    simp (config := { decide := true }) only [hA6, hA5, hA4, hA3, St.setv_v, St.sete_v,
      ↓reduceIte, hT2]
  have he6 : ∀ j, A6.e j = if j = P0 then A.v pcdR else A.e j := by
    intro j
    simp (config := { decide := true }) only [hA6, hA5, hA4, hA3, hA2, hA1, St.setv_e,
      St.sete_e, St.setv_v, ↓reduceIte]

  have hsvT : vT ∉ pcdSV := fun h => (pcd_sv_ne _ h).1 rfl
  obtain ⟨A7, E7, hv7, ha7, he7⟩ := pcd_save (O := O) hW1 pcdSV A6 (P0 + 1) hsvT hT6 hX6
    (by rw [pcd_sv_len]; omega)
  rw [pcd_sv_len] at E7 hv7 he7
  have hT7 : A7.v vT = BitVec.ofNat W (P0 + 51) := by rw [hv7]; simp
  have hX7 : A7.v vX = 1 := by rw [hv7]; simp [show vX ≠ vT by decide, hX6]
  have hN7 : A7.v pcdN = BitVec.ofNat W nw := by
    rw [hv7]; simp [show pcdN ≠ vT by decide]
    rw [hv6 _ (by decide) (by decide) (by decide), hN]

  obtain ⟨t8, A8, E8, ht8, hT8, hv8, ha8, he8⟩ := pcd_saveA (O := O) hW1 0 A7 (P0 + 51) nw hT7
    hX7 hN7 hwin (by omega)
  obtain ⟨t9, A9, E9, ht9, hT9, hv9, ha9, he9⟩ := pcd_saveA (O := O) hW1 1 A8 (P0 + 51 + nw) nw
    hT8 (by rw [hv8 vX (by unfold pcdAV; decide), hX7])
    (by rw [hv8 pcdN (by unfold pcdAV; decide), hN7]) hwin (by omega)

  have hv9' : ∀ y, pcdAV y → y ≠ pcdR → y ≠ vX → A9.v y = A.v y := by
    intro y hy h2 h3
    rw [hv9 y hy, hv8 y hy, hv7]
    simp only [Function.update, dif_neg hy.1]
    exact hv6 y hy.1 h2 h3
  have E10 := HExec.mov (O := O) SPI.bW0 vQB A9
  set B1 := A9.setv SPI.bW0 (A9.v vQB) with hB1
  have E11 := HExec.sub (O := O) SPI.bLEN vAB vQB B1
  set B2 := B1.setv SPI.bLEN (B1.v vAB - B1.v vQB) with hB2
  have E12 := HExec.add (O := O) SPI.bN vCNT vNN B2
  set B3 := B2.setv SPI.bN (B2.v vCNT + B2.v vNN) with hB3
  have E13 := HExec.add (O := O) SPI.bQB vT vX B3
  set B4 := B3.setv SPI.bQB (B3.v vT + B3.v vX) with hB4
  have E14 := HExec.mov (O := O) SP.PCB.pcbOB vAB B4
  set B5 := B4.setv SP.PCB.pcbOB (B4.v vAB) with hB5
  have Eargs : HExec O (seqs pcdArgs) A9 (2 + (1 + (1 + (1 + (2 + 0))))) [] B5 :=
    HExec.seqs_cons E10 (HExec.seqs_cons E11 (HExec.seqs_cons E12 (HExec.seqs_cons E13
      (HExec.seqs_cons E14 (HExec.seqs_nil _)))))
  have q9 : A9.v vQB = BitVec.ofNat W qb := by
    rw [hv9' vQB (by unfold pcdAV; decide) (by decide) (by decide), hQB]
  have ab9 : A9.v vAB = BitVec.ofNat W (qb + len) := by
    rw [hv9' vAB (by unfold pcdAV; decide) (by decide) (by decide), hAB]
  have c9 : A9.v vCNT = BitVec.ofNat W count := by
    rw [hv9' vCNT (by unfold pcdAV; decide) (by decide) (by decide), hCN]
  have n9 : A9.v vNN = BitVec.ofNat W n := by
    rw [hv9' vNN (by unfold pcdAV; decide) (by decide) (by decide), hNN]
  have x9 : A9.v vX = 1 := by
    rw [hv9 vX (by unfold pcdAV; decide), hv8 vX (by unfold pcdAV; decide), hX7]
  have r9 : A9.v pcdR = BitVec.ofNat W P0 := by
    rw [hv9 pcdR (by unfold pcdAV; decide), hv8 pcdR (by unfold pcdAV; decide), hv7]
    simp only [Function.update, dif_neg (show pcdR ≠ vT by decide)]
    exact hR6
  refine ⟨_, B5, HExec.seqs_cons Epre (HExec.seqs_cons E7 (HExec.seqs_cons E8
    (HExec.seqs_cons E9 (HExec.seqs_cons Eargs (HExec.seqs_nil _))))), by omega, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := { decide := true }) only [hB5, hB4, hB3, hB2, hB1, St.setv_v, ↓reduceIte, q9]
  · simp (config := { decide := true }) only [hB5, hB4, hB3, hB2, hB1, St.setv_v, ↓reduceIte, q9,
      ab9]
    exact pcd_ofNat_sub qb len
  · simp (config := { decide := true }) only [hB5, hB4, hB3, hB2, hB1, St.setv_v, ↓reduceIte, c9,
      n9]
    rw [← BitVec.ofNat_add]
  · simp (config := { decide := true }) only [hB5, hB4, hB3, hB2, hB1, St.setv_v, ↓reduceIte, hT9,
      x9]
    rw [wx_ofNat_succ]; congr 1; omega
  · simp (config := { decide := true }) only [hB5, hB4, hB3, hB2, hB1, St.setv_v, ↓reduceIte, ab9]
  · have : B5.v pcdR = A9.v pcdR := by
      simp (config := { decide := true }) only [hB5, hB4, hB3, hB2, hB1, St.setv_v, ↓reduceIte]
    rw [this, r9]
  · intro y hy hyR
    have h16 : y ≠ SPI.bW0 := fun h => by rw [h] at hy; revert hy; decide
    have h17 : y ≠ SPI.bLEN := fun h => by rw [h] at hy; revert hy; decide
    have h18 : y ≠ SPI.bN := fun h => by rw [h] at hy; revert hy; decide
    have h19 : y ≠ SPI.bQB := fun h => by rw [h] at hy; revert hy; decide
    have h20 : y ≠ SP.PCB.pcbOB := fun h => by rw [h] at hy; revert hy; decide
    have hAV : pcdAV y := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at hy <;> revert hy <;> decide
    have hyX : y ≠ vX := fun h => by rw [h] at hy; revert hy; decide
    simp only [hB5, hB4, hB3, hB2, hB1, St.setv_v, if_neg h16, if_neg h17, if_neg h18,
      if_neg h19, if_neg h20]
    exact hv9' y hAV hyR hyX
  · simp only [hB5, hB4, hB3, hB2, hB1, St.setv_a]; rw [ha9, ha8, ha7]; rfl
  · intro j hj
    simp only [hB5, hB4, hB3, hB2, hB1, St.setv_e]
    rw [he9, if_neg (by omega), he8, if_neg (by omega), he7, if_neg (by omega), he6,
      if_neg (by omega)]
  · simp only [hB5, hB4, hB3, hB2, hB1, St.setv_e]
    rw [he9, if_neg (by omega), he8, if_neg (by omega), he7, if_neg (by omega), he6, if_pos rfl]
  · intro i hi
    simp only [hB5, hB4, hB3, hB2, hB1, St.setv_e]
    rw [he9, if_neg (by omega), he8, if_neg (by omega), he7, if_pos (by omega),
      show P0 + 1 + i - (P0 + 1) = i by omega]
    exact hv6 _ (pcd_getD_ne _ _ hsvT (by decide) i)
      (pcd_getD_ne _ _ (fun h => (pcd_sv_ne _ h).2.2.2 rfl) (by decide) i)
      (pcd_getD_ne _ _ (fun h => (pcd_sv_ne _ h).2.1 rfl) (by decide) i)
  · intro i hi
    simp only [hB5, hB4, hB3, hB2, hB1, St.setv_e]
    rw [he9, if_neg (by omega), he8, if_pos (by omega), ha7,
      show P0 + 51 + i - (P0 + 51) = i by omega]
    rfl
  · intro i hi
    simp only [hB5, hB4, hB3, hB2, hB1, St.setv_e]
    rw [he9, if_pos (by omega), ha8, ha7, show P0 + 51 + nw + i - (P0 + 51 + nw) = i by omega]
    rfl

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def pcdBack : List HS :=
  [seqs pcdMid, seqs (pcdRest pcdSV), pcdRestA 0, pcdRestA 1, seqs pcdPost, pcdNorm]

theorem pcd_back (hW : 2 ≤ W) (B : St W) (ab count n nw : ℕ) (g : Fin NV → BitVec W)
    (hR : B.v pcdR = BitVec.ofNat W (ab + count + n)) (hN : B.v pcdN = BitVec.ofNat W nw)
    (hwin : Win W nw) (hb : ab + count + n + 52 + 2 * nw < 2 ^ (W - 1))
    (hsv : ∀ i < 50, B.e (ab + count + n + 1 + i) = g (pcdSV.getD i 0))
    (hgAB : g vAB = BitVec.ofNat W ab) (hgCN : g vCNT = BitVec.ofNat W count)
    (hgNN : g vNN = BitVec.ofNat W n) (hgONE : g vONE = 1) :
    ∃ t B', HExec O (seqs pcdBack) B t [] B' ∧ t ≤ 80 * nw + 40 * n + 250 ∧
      (∀ y ∈ pcdSV, B'.v y = g y) ∧ B'.v pcdR = B.e (ab + count + n) ∧
      (∀ y : Fin NV, 56 ≤ y.val → y ≠ pcdR → B'.v y = B.v y) ∧
      (∀ i < nw, B'.a 0 i = B.e (ab + count + n + 51 + i)) ∧
      (∀ i < nw, B'.a 1 i = B.e (ab + count + n + 51 + nw + i)) ∧
      (∀ s : Fin NA, 2 ≤ s.val → B'.a s = B.a s) ∧
      ∀ j, B'.e j = if ab + count + n ≤ j ∧ j < ab + count + n + 51 + 2 * nw then 0
        else if ab + count ≤ j ∧ j < ab + count + n then pcdNrm (B.e j) else B.e j := by
  have hW1 : 1 ≤ W := by omega
  set P0 := ab + count + n with hP0
  have hc1 := cC_1
  have hc0 := cC_0

  have E1 := HExec.mov (O := O) vT pcdR B
  set C1 := B.setv vT (B.v pcdR) with hC1
  have E2 := HExec.setc (O := O) vX 1 C1
  set C2 := C1.setv vX (BitVec.ofInt W 1) with hC2
  have E3 := HExec.add (O := O) vT vT vX C2
  set C3 := C2.setv vT (C2.v vT + C2.v vX) with hC3
  have E4 := HExec.setc (O := O) vZ 0 C3
  set C4 := C3.setv vZ (BitVec.ofInt W 0) with hC4
  have Emid : HExec O (seqs pcdMid) B (2 + (cC 1 + (1 + (cC 0 + 0)))) [] C4 :=
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_cons E4
      (HExec.seqs_nil _))))
  have hT4 : C4.v vT = BitVec.ofNat W (P0 + 1) := by
    simp (config := { decide := true }) only [hC4, hC3, hC2, hC1, St.setv_v, ↓reduceIte, hR]
    rw [← wx_ofNat_succ]; simp
  have hX4 : C4.v vX = 1 := by
    simp (config := { decide := true }) only [hC4, hC3, hC2, hC1, St.setv_v, ↓reduceIte]; simp
  have hZ4 : C4.v vZ = 0 := by
    simp (config := { decide := true }) only [hC4, St.setv_v, ↓reduceIte]; simp
  have hv4 : ∀ y, y ≠ vT → y ≠ vX → y ≠ vZ → C4.v y = B.v y := by
    intro y h1 h2 h3; simp [hC4, hC3, hC2, hC1, h1, h2, h3]
  have he4 : C4.e = B.e := rfl
  have ha4 : C4.a = B.a := rfl

  have hsvT : vT ∉ pcdSV := fun h => (pcd_sv_ne _ h).1 rfl
  have hsvX : vX ∉ pcdSV := fun h => (pcd_sv_ne _ h).2.1 rfl
  have hsvZ : vZ ∉ pcdSV := fun h => (pcd_sv_ne _ h).2.2.1 rfl
  obtain ⟨C5, E5, hT5, hsv5, hv5, ha5, he5⟩ := pcd_rest (O := O) hW1 pcdSV C4 (P0 + 1)
    pcd_sv_nodup hsvT hsvX hsvZ hT4 hX4 hZ4 (by rw [pcd_sv_len]; omega)
  rw [pcd_sv_len] at E5 hT5 he5
  have hnSV : ∀ y : Fin NV, 56 ≤ y.val → y ∉ pcdSV := fun y hy h => by
    rw [pcd_sv_mem] at h; omega
  have hR5 : C5.v pcdR = BitVec.ofNat W P0 := by
    rw [hv5 _ (hnSV _ (by decide)) (by decide), hv4 _ (by decide) (by decide) (by decide), hR]
  have hN5 : C5.v pcdN = BitVec.ofNat W nw := by
    rw [hv5 _ (hnSV _ (by decide)) (by decide), hv4 _ (by decide) (by decide) (by decide), hN]
  have hX5 : C5.v vX = 1 := by rw [hv5 _ hsvX (by decide), hX4]
  have hZ5 : C5.v vZ = 0 := by rw [hv5 _ hsvZ (by decide), hZ4]
  have hg5 : ∀ y ∈ pcdSV, C5.v y = g y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [hsv5 i hi, he4, show P0 + 1 + i = ab + count + n + 1 + i by omega,
      hsv i (by rw [pcd_sv_len] at hi; exact hi), List.getD_eq_getElem _ _ hi]

  obtain ⟨t6, C6, E6, ht6, hT6, hv6, ha6, he6⟩ := pcd_restA (O := O) hW1 0 C5 (P0 + 51) nw hT5
    hX5 hZ5 hN5 hwin (by omega)
  obtain ⟨t7, C7, E7, ht7, hT7, hv7, ha7, he7⟩ := pcd_restA (O := O) hW1 1 C6 (P0 + 51 + nw) nw
    hT6 (by rw [hv6 vX (by unfold pcdAV; decide), hX5])
    (by rw [hv6 vZ (by unfold pcdAV; decide), hZ5])
    (by rw [hv6 pcdN (by unfold pcdAV; decide), hN5]) hwin (by omega)
  have hv67 : ∀ y, pcdAV y → C7.v y = C5.v y := fun y hy => by rw [hv7 y hy, hv6 y hy]

  have E8 := HExec.mov (O := O) vT pcdR C7
  set C8 := C7.setv vT (C7.v pcdR) with hC8
  have hT8 : C8.v vT = BitVec.ofNat W P0 := by
    simp only [hC8, St.setv_v, if_true]; rw [hv67 _ (by unfold pcdAV; decide), hR5]
  obtain ⟨h08, hn8⟩ := pcd_nat_ofNat hW1 (p := P0) (by omega) C8 vT hT8
  have E9 := HExec.eget (O := O) pcdR vT C8 h08
  rw [hn8] at E9
  set C9 := C8.setv pcdR (C8.e P0) with hC9
  have hT9 : C9.v vT = BitVec.ofNat W P0 := by
    simp only [hC9, St.setv_v, show vT ≠ pcdR by decide, if_false]; exact hT8
  obtain ⟨h09, hn9⟩ := pcd_nat_ofNat hW1 (p := P0) (by omega) C9 vT hT9
  have E10 := HExec.eset (O := O) vT vZ C9 h09
  rw [hn9] at E10
  set C10 := C9.sete P0 (C9.v vZ) with hC10
  have Epost : HExec O (seqs pcdPost) C7 (2 + (1 + (1 + 0))) [] C10 :=
    HExec.seqs_cons E8 (HExec.seqs_cons E9 (HExec.seqs_cons E10 (HExec.seqs_nil _)))
  have hv10 : ∀ y, pcdAV y → y ≠ pcdR → C10.v y = C5.v y := by
    intro y hy hyR
    simp only [hC10, hC9, hC8, St.sete_v, St.setv_v, if_neg hyR, if_neg hy.1]
    exact hv67 y hy
  have hSV10 : ∀ y ∈ pcdSV, C10.v y = g y := by
    intro y hy
    have hm := (pcd_sv_mem y).mp hy
    have hne := pcd_sv_ne y hy
    rw [hv10 y ⟨hne.1, fun h => hm.2 (by rw [h]; decide), fun h => hm.2 (by rw [h]; decide),
      fun h => hm.2 (by rw [h]; decide)⟩ hne.2.2.2, hg5 y hy]
  have hvAB : vAB ∈ pcdSV := by decide
  have hvCN : vCNT ∈ pcdSV := by decide
  have hvNN : vNN ∈ pcdSV := by decide
  have hvONE : vONE ∈ pcdSV := by decide

  have he10 : ∀ j, C10.e j = if P0 ≤ j ∧ j < P0 + 51 + 2 * nw then 0 else B.e j := by
    intro j
    simp only [hC10, St.sete_e, hC9, hC8, St.setv_e, St.setv_v,
      show vZ ≠ pcdR by decide, show vZ ≠ vT by decide, if_false]
    rw [hv67 vZ (by unfold pcdAV; decide), hZ5]
    by_cases hj : j = P0
    · rw [if_pos hj, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg hj, he7, he6, he5, he4]
      by_cases h1 : P0 ≤ j ∧ j < P0 + 51 + 2 * nw
      · rw [if_pos h1]
        by_cases h2 : P0 + 51 + nw ≤ j ∧ j < P0 + 51 + nw + nw
        · rw [if_pos h2]
        · rw [if_neg h2]
          by_cases h3 : P0 + 51 ≤ j ∧ j < P0 + 51 + nw
          · rw [if_pos h3]
          · rw [if_neg h3, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

  obtain ⟨t11, C11, E11, ht11, hv11, ha11, he11⟩ := pcd_norm (O := O) hW C10 ab count n
    (by rw [hSV10 _ hvAB, hgAB]) (by rw [hSV10 _ hvCN, hgCN]) (by rw [hSV10 _ hvNN, hgNN])
    (by rw [hSV10 _ hvONE, hgONE]) (by omega)
  refine ⟨_, C11, HExec.seqs_cons Emid (HExec.seqs_cons E5 (HExec.seqs_cons E6
    (HExec.seqs_cons E7 (HExec.seqs_cons Epost (HExec.seqs_cons E11 (HExec.seqs_nil _)))))),
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hm := (pcd_sv_mem y).mp hy
    rw [hv11 y ⟨fun h => hm.2 (by rw [h]; decide), fun h => hm.2 (by rw [h]; decide),
      fun h => hm.2 (by rw [h]; decide), fun h => hm.2 (by rw [h]; decide),
      fun h => hm.2 (by rw [h]; decide), fun h => hm.2 (by rw [h]; decide)⟩, hSV10 y hy]
  · rw [hv11 pcdR (by unfold pcdNV; decide)]
    simp only [hC10, St.sete_v, hC9, St.setv_v, if_true, hC8, St.setv_e]
    rw [he7, if_neg (by omega), he6, if_neg (by omega), he5, if_neg (by omega), he4]
  · intro y hy hyR
    have hNV : pcdNV y := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at hy <;> revert hy <;> decide
    rw [hv11 y hNV, hv10 y ⟨hNV.1, hNV.2.2.2.1, hNV.2.1, hNV.2.2.1⟩ hyR,
      hv5 y (hnSV y hy) hNV.1, hv4 y hNV.1 hNV.2.2.2.2.1 hNV.2.2.2.2.2]
  · intro i hi
    rw [ha11]
    simp only [hC10, St.sete_a, hC9, hC8, St.setv_a]
    rw [ha7, if_neg (fun h => absurd h.1 (by decide)), ha6, if_pos ⟨rfl, hi⟩, he5,
      if_neg (by omega), he4]
  · intro i hi
    rw [ha11]
    simp only [hC10, St.sete_a, hC9, hC8, St.setv_a]
    rw [ha7, if_pos ⟨rfl, hi⟩, he6, if_neg (by omega), he5, if_neg (by omega), he4]
  · intro s hs
    funext i
    rw [ha11]
    simp only [hC10, St.sete_a, hC9, hC8, St.setv_a]
    have h1 : s ≠ 1 := fun h => by rw [h] at hs; revert hs; decide
    have h0 : s ≠ 0 := fun h => by rw [h] at hs; revert hs; decide
    rw [ha7, if_neg (fun h => h1 h.1), ha6, if_neg (fun h => h0 h.1), ha5, ha4]
  · intro j
    rw [he11]
    by_cases h1 : ab + count ≤ j ∧ j < ab + count + n
    · rw [if_pos h1, if_neg (by omega), if_pos h1, he10, if_neg (by omega)]
    · rw [if_neg h1, he10, if_neg h1]

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def pcdX (τ count n nw : ℕ) : ℕ := τ + 8 * count + 8 * n + nw + 64

def pcdK (S : List TrulySubcubicAPSP.Instr) : ℕ := 3 * (HV.KP (SP.SPV.spv_prog S) + 100000) + 1000

theorem pcd_seqs_append (l1 l2 : List HS) (A B C : St W) (t1 t2 : ℕ)
    (h1 : HExec O (seqs l1) A t1 [] B) (h2 : HExec O (seqs l2) B t2 [] C) :
    HExec O (seqs (l1 ++ l2)) A (t1 + t2) [] C := by
  obtain ⟨t, A', E, ht, hA⟩ := vfRC.seqs_append (O := O) l1 l2
    (P1 := fun t A' => t = t1 ∧ A' = B) (P := fun t A' => t = t1 + t2 ∧ A' = C)
    ⟨t1, B, h1, rfl, rfl⟩ (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨t2, C, h2, rfl, rfl⟩)
  subst ht hA; simpa using E

theorem pcd_nestS_eq (S : List TrulySubcubicAPSP.Instr) :
    nestS S = seqs (pcdFront ++ ([SP.PCB.bbCallE S] ++ pcdBack)) := rfl

theorem pcd_nest (hW : 2 ≤ W) (S : List TrulySubcubicAPSP.Instr)
    (hPS : PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1))
    (A : St W) (qb count n nw τ ticks : ℕ) (Q : IntegerQuery) (m : ℤ → BitVec W)
    (hQB : A.v vQB = BitVec.ofNat W qb)
    (hAB : A.v vAB = BitVec.ofNat W (qb + (4 + 3 * count)))
    (hCN : A.v vCNT = BitVec.ofNat W count) (hNN : A.v vNN = BitVec.ofNat W n)
    (hONE : A.v vONE = 1) (hN : A.v pcdN = BitVec.ofNat W nw)
    (hcount : Q.graph.arcs.length = count) (hn : Q.graph.n = n)
    (hq : ∀ j < 4 + 3 * count, A.e (qb + j) = BitVec.ofInt W ((queryWords Q).getD j 0))
    (hz : ∀ j, qb + (4 + 3 * count) ≤ j → A.e j = 0)
    (hz2 : ∀ i, A.a 2 i = 0) (hz10 : ∀ i, A.a 10 i = 0)
    (hex : TrulySubcubicAPSP.exec S ticks 0
      (TrulySubcubicAPSP.loadWords W (queryWords Q)) = some (true, m)) (htk : ticks ≤ τ)
    (hBd : VBound W (pcdX τ count n nw) qb) :
    ∃ t A', HExec O (nestS S) A t [] A' ∧
      (∀ y, y ∉ pcdTemps → A'.v y = A.v y) ∧
      (∀ s : Fin NA, 16 ≤ s.val → A'.a s = A.a s) ∧
      (∀ s : Fin NA, s.val < 2 → ∀ i < nw, A'.a s i = A.a s i) ∧
      (∀ i, A'.a 2 i = 0) ∧ (∀ i, A'.a 10 i = 0) ∧
      A'.e = writeE A.e (qb + (4 + 3 * count)) Q (pcdAns Q m) ∧
      t ≤ pcdK S * (τ + 4 * count + 2 * n + nw + 64) * (Nat.size (pcdX τ count n nw) + 2) ^ 2 := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hwin, hsz⟩ := hBd
  unfold pcdX at hwin hsz
  have h31 : 2 ^ (W - 3) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwnw : Win W nw := wx_win_mono (by omega) hwin
  set len := 4 + 3 * count with hlen
  set ab := qb + len with hab
  set P0 := ab + count + n with hP0
  have hL : (queryWords Q).length = len := by rw [pcd_qwords_len, hcount]

  obtain ⟨t1, B5, E1, ht1, b16, b17, b18, b19, b20, bR, bv, ba, be, beR, beS, be0, be1⟩ :=
    pcd_front (O := O) hW A qb len count n nw hQB hAB hCN hNN hN hwnw (by omega)

  obtain ⟨hP, hlenP⟩ := pgood (W := W) (SP.SPV.spv_prog S) hPS
  obtain ⟨t', ht', R⟩ := SP.SPV.spv_wordRun O S ticks 0
    (TrulySubcubicAPSP.loadWords W (queryWords Q)) m hex
  have hTB : HV.VBound W (len + (τ + count + n)) (qb + len + count + n + 52 + 2 * nw + 2) := by
    refine ⟨wx_win_mono (by omega) hwin, by omega⟩
  obtain ⟨t2, B6, E2, ho, hee, hvv, haa, z0, z1, ht2⟩ :=
    SP.PCB.pcd_bv (O := O) hW1 S hP hlenP B5 qb len (count + n)
      (qb + len + count + n + 52 + 2 * nw) ab (τ + count + n) t' (queryWords Q) m
      b16 b17 b18 b19 b20 hL
      (fun j hj => by rw [be _ (Or.inl (by omega))]; exact hq j hj) le_rfl (by omega)
      (by rw [be _ (Or.inr (by omega))]; exact hz _ (by omega))
      (fun j hj => by rw [be _ (Or.inr (by omega))]; exact hz _ (by omega)) (by omega)
      (fun i => by rw [ba]; exact hz2 i) (fun i => by rw [ba]; exact hz10 i) R (by omega) hTB

  have bR6 : B6.v pcdR = BitVec.ofNat W (ab + count + n) := by
    rw [hvv _ (by decide), bR]
  have bN6 : B6.v pcdN = BitVec.ofNat W nw := by
    rw [hvv _ (by decide), bv _ (by decide) (by decide), hN]
  have he6 : ∀ j, (j < ab ∨ ab + (count + n) ≤ j) → B6.e j = B5.e j := hee
  obtain ⟨t3, C, E3, ht3, cSV, cR, cv, ca0, ca1, ca, ce⟩ := pcd_back (O := O) hW B6 ab count n nw
    A.v bR6 bN6 hwnw (by omega)
    (fun i hi => by rw [he6 _ (Or.inr (by omega)), ← beS i hi])
    hAB hCN hNN hONE
  refine ⟨t1 + (t2 + t3), C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pcd_nestS_eq]
    exact pcd_seqs_append _ _ _ _ _ _ _ E1 (HExec.seqs_cons E2 E3)
  · intro y hy
    by_cases hsv : y ∈ pcdSV
    · exact cSV y hsv
    · have h56 : 56 ≤ y.val := by
        by_contra h; exact hsv ((pcd_sv_mem y).mpr ⟨by omega, hy⟩)
      by_cases hyR : y = pcdR
      · subst hyR
        rw [cR, he6 _ (Or.inr (by omega)), beR]
      · rw [cv y h56 hyR, hvv y h56, bv y h56 hyR]
  · intro s hs
    rw [ca s (by omega), haa s hs, ba]
  · intro s hs i hi
    have : s = 0 ∨ s = 1 := by
      rcases (show s.val = 0 ∨ s.val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases this with rfl | rfl
    · rw [ca0 i hi, he6 _ (Or.inr (by omega)), show ab + count + n + 51 + i =
        qb + len + count + n + 51 + i by omega, be0 i hi]
    · rw [ca1 i hi, he6 _ (Or.inr (by omega)), show ab + count + n + 51 + nw + i =
        qb + len + count + n + 51 + nw + i by omega, be1 i hi]
  · intro i; rw [ca 2 (by decide)]; exact z0 i
  · intro i; rw [ca 10 (by decide)]; exact z1 i
  · apply pcd_writeE hW
    intro j
    rw [ce j, hcount, hn, hL]
    by_cases h1 : ab + count + n ≤ j ∧ j < ab + count + n + 51 + 2 * nw
    · rw [if_pos h1, if_neg (by omega), if_neg (by omega), hz j (by omega)]
    · rw [if_neg h1]
      by_cases h2 : ab ≤ j ∧ j < ab + count
      · rw [if_neg (by omega), if_pos h2]
        have := ho (j - ab) (by omega)
        rw [show ab + (j - ab) = j by omega] at this
        exact this
      · rw [if_neg h2]
        by_cases h3 : ab + count ≤ j ∧ j < ab + count + n
        · rw [if_pos h3, if_pos h3]
          have := ho (j - ab) (by omega)
          rw [show ab + (j - ab) = j by omega] at this
          rw [this]
        · rw [if_neg h3, if_neg h3, he6 _ (by omega), be _ (by omega)]
  ·
    set X := τ + 8 * count + 8 * n + nw + 64 with hX
    set Z := τ + 4 * count + 2 * n + nw + 64 with hZ
    set K := HV.KP (SP.SPV.spv_prog S) + 100000 with hK
    set Y := (Nat.size X + 2) ^ 2 with hY
    have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ (by omega)
    have hs : (Nat.size (len + (τ + count + n)) + 2) ^ 2 ≤ Y :=
      Nat.pow_le_pow_left (by
        have := Nat.size_le_size (show len + (τ + count + n) ≤ X by omega); omega) 2
    have hbb : t2 ≤ 3 * Z * (K * Y) :=
      le_trans ht2 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hs))
    have hZY : 1000 * Z ≤ 1000 * Z * Y := Nat.le_mul_of_pos_right _ hY1
    have heq : pcdK S * Z * Y = 3 * Z * (K * Y) + 1000 * Z * Y := by
      unfold pcdK; rw [← hK]; ring
    show t1 + (t2 + t3) ≤ pcdK S * Z * Y
    rw [heq]
    omega

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def pcdDZ (A : St W) : Prop := (∀ i, A.a 2 i = 0) ∧ (∀ i, A.a 10 i = 0)

def pcdSRun (S : List TrulySubcubicAPSP.Instr) (W : ℕ) (O : IntegerQuery → IntegerAnswer)
    (Q : IntegerQuery) (τ : ℕ) : Prop :=
  ∃ (ticks : ℕ) (m : ℤ → BitVec W), TrulySubcubicAPSP.exec S ticks 0
    (TrulySubcubicAPSP.loadWords W (queryWords Q)) = some (true, m) ∧ ticks ≤ τ ∧
    O Q = pcdAns Q m

def pcdCost (S : List TrulySubcubicAPSP.Instr) (τ count n nw : ℕ) : ℕ :=
  pcdK S * (τ + 4 * count + 2 * n + nw + 64) * (Nat.size (pcdX τ count n nw) + 2) ^ 2

theorem pcd_ofNat_of_toInt {x : BitVec W} {k : ℕ} (h : x.toInt = (k : ℤ)) :
    x = BitVec.ofNat W k := by
  rw [← BitVec.ofInt_toInt (x := x), h, BitVec.ofInt_natCast]

theorem pcd_phase3 (hW : 2 ≤ W) (S : List TrulySubcubicAPSP.Instr)
    (hPS : PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1)) {A : St W} {qb count n nw τ : ℕ}
    {Q : IntegerQuery} (hqb : (A.v vQB).toInt = qb)
    (hep : (A.v vEP).toInt = ((qb + (4 + 3 * count) : ℕ) : ℤ)) (hQ : readE A.e qb = Q)
    (hcount : Q.graph.arcs.length = count) (hn : Q.graph.n = n)
    (hz : ∀ j, qb + (4 + 3 * count) ≤ j → A.e j = 0)
    (hCN : (A.v vCNT).toInt = count) (hNN : (A.v vNN).toInt = n) (hONE : A.v vONE = 1)
    (hN : A.v pcdN = BitVec.ofNat W nw) (hDZ : pcdDZ A) (hrun : pcdSRun S W O Q τ)
    (hBd : VBound W (pcdX τ count n nw) qb) :
    vfRC O (seqs [.mov vAB vEP, nestS S]) A [] (fun t A' =>
      (∃ tn, t = 2 + tn ∧ tn ≤ pcdCost S τ count n nw) ∧
      (∀ x, x ≠ vAB → x ∉ pcdTemps → A'.v x = A.v x) ∧ A'.v vAB = A.v vEP ∧
      (∀ s : Fin NA, 16 ≤ s.val → A'.a s = A.a s) ∧
      (∀ s : Fin NA, s.val < 2 → ∀ i < nw, A'.a s i = A.a s i) ∧ pcdDZ A' ∧
      A'.e = writeE A.e (qb + (4 + 3 * count)) Q (O Q)) := by
  obtain ⟨ticks, m, hex, htk, hOQ⟩ := hrun
  set A1 := A.setv vAB (A.v vEP) with hA1
  have hc : (A.e (qb + 1)).toNat = count := by
    rw [← hcount, ← hQ]; simp [readE]
  obtain ⟨tn, A', E, hv, ha16, ha01, hz2, hz10, he, htn⟩ := pcd_nest (O := O) hW S hPS A1 qb
    count n nw τ ticks Q m
    (by simp only [hA1, St.setv_v, show vQB ≠ vAB by decide, if_false]; exact pcd_ofNat_of_toInt hqb)
    (by simp only [hA1, St.setv_v, if_true]; exact pcd_ofNat_of_toInt hep)
    (by simp only [hA1, St.setv_v, show vCNT ≠ vAB by decide, if_false]
        exact pcd_ofNat_of_toInt hCN)
    (by simp only [hA1, St.setv_v, show vNN ≠ vAB by decide, if_false]
        exact pcd_ofNat_of_toInt hNN)
    (by simp only [hA1, St.setv_v, show vONE ≠ vAB by decide, if_false]; exact hONE)
    (by simp only [hA1, St.setv_v, show pcdN ≠ vAB by decide, if_false]; exact hN)
    hcount hn
    (fun j hj => by
      simp only [hA1, St.setv_e]
      rw [← pcd_qwords_e A.e qb j (by rw [hc]; exact hj), hQ])
    (fun j hj => by simp only [hA1, St.setv_e]; exact hz j hj)
    (fun i => by simp only [hA1, St.setv_a]; exact hDZ.1 i)
    (fun i => by simp only [hA1, St.setv_a]; exact hDZ.2 i) hex htk hBd
  refine ⟨2 + tn, A', HExec.seq0 (HExec.mov vAB vEP A) (HExec.seq0 E (HExec.skip _)), ⟨tn, rfl,
    htn⟩, ?_, ?_, ?_, ?_, ⟨hz2, hz10⟩, ?_⟩
  · intro x hx ht
    rw [hv x ht]; simp [hA1, hx]
  · rw [hv vAB (by decide)]; simp [hA1]
  · intro s hs; rw [ha16 s hs]; rfl
  · intro s hs i hi; rw [ha01 s hs i hi]; rfl
  · rw [he, hOQ]; rfl

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def pcdFrame (nw : ℕ) (A A' : St W) : Prop :=
  (∀ x : Fin NV, 56 ≤ x.val → A'.v x = A.v x) ∧
  (∀ t : Fin NA, t.val < 2 → ∀ i < nw, A'.a t i = A.a t i) ∧ A'.e = A.e ∧ A'.v vQB = A.v vQB

theorem pcdFrame.trans {nw : ℕ} {A B C : St W} (h1 : pcdFrame nw A B) (h2 : pcdFrame nw B C) :
    pcdFrame nw A C :=
  ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), fun t ht i hi => (h2.2.1 t ht i hi).trans
    (h1.2.1 t ht i hi), h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem pcdFrame.of_vframe {nw : ℕ} {A B : St W} (h : VFrame A B) : pcdFrame nw A B :=
  ⟨h.1, fun t ht i _ => by rw [h.2.1 t (by omega)], h.2.2.1, h.2.2.2⟩

theorem pcdDZ.of_vframe {A B : St W} (h : VFrame A B) (hz : pcdDZ A) : pcdDZ B :=
  ⟨fun i => by rw [h.2.1 2 (by decide)]; exact hz.1 i,
   fun i => by rw [h.2.1 10 (by decide)]; exact hz.2 i⟩

theorem pcd_flowBlockS (S : List TrulySubcubicAPSP.Instr) (W : ℕ) (O : IntegerQuery → IntegerAnswer)
    (req resp : ℤ) (hq1 : -2 ^ (W - 1) ≤ req) (hq2 : req < 2 ^ (W - 1))
    (hr1 : -2 ^ (W - 1) ≤ resp) (hr2 : resp < 2 ^ (W - 1))
    (A : St W) (mP : ℤ → BitVec W) (pc N0 N1 : ℕ) (hrel : VRel A mP pc N0 N1)
    (hvalid : (readQuery mP req).Valid) (hDZ : pcdDZ A) (nw τ : ℕ)
    (hN : A.v pcdN = BitVec.ofNat W nw) (hrunS : pcdSRun S W O (readQuery mP req) τ)
    (hW2 : 2 ≤ W) (hPS : PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1))
    (hbound : VBound W (N0 + N1 + (4 + 4 * (readQuery mP req).graph.arcs.length +
        2 * (readQuery mP req).graph.n) + pcdX τ (readQuery mP req).graph.arcs.length
        (readQuery mP req).graph.n nw) (A.v vQB).toInt.toNat) :
    ∃ N0' N1' t A', N0 ≤ N0' ∧ N1 ≤ N1' ∧
      N0' + N1' ≤ N0 + N1 + (4 + 4 * (readQuery mP req).graph.arcs.length +
        2 * (readQuery mP req).graph.n) ∧
      HExec O (flowBlockS S req resp) A t [] A' ∧
      VRel A' (writeAnswer mP (mP resp).toInt (readQuery mP req) (O (readQuery mP req)))
        (pc + 1) N0' N1' ∧ pcdFrame nw A A' ∧ pcdDZ A' ∧
      t ≤ cC req + cC resp + cFlow * (4 + 4 * (readQuery mP req).graph.arcs.length +
        2 * (readQuery mP req).graph.n) *
        (Nat.size (N0 + N1 + (4 + 4 * (readQuery mP req).graph.arcs.length +
          2 * (readQuery mP req).graph.n)) + 2) ^ 2 +
        cIns * ((isum N0' - isum N0) + (isum N1' - isum N1)) +
        pcdCost S τ (readQuery mP req).graph.arcs.length (readQuery mP req).graph.n nw := by
  obtain ⟨M0, M1, hd0, hd1, hmP, hpc, hrun, hone, hqb0, hqbe⟩ := hrel
  generalize hQ : readQuery mP req = Q at hvalid hbound hrunS ⊢
  obtain ⟨b, hb⟩ : ∃ b, (mP req).toInt = b := ⟨_, rfl⟩
  obtain ⟨count, hcount⟩ : ∃ c, (mP (b + 1)).toNat = c := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ c, (mP b).toNat = c := ⟨_, rfl⟩
  have hlen : Q.graph.arcs.length = count := by rw [← hQ, ← hcount]; simp [readQuery, hb]
  have hQn : Q.graph.n = n := by rw [← hQ, ← hn]; simp [readQuery, hb]
  obtain ⟨qb, hqbN⟩ : ∃ q, (A.v vQB).toInt.toNat = q := ⟨_, rfl⟩
  have hqb : (A.v vQB).toInt = qb := by omega
  rw [hqbN] at hbound
  rw [hlen, hQn] at hbound ⊢
  have hboundN : VBound W (pcdX τ count n nw) qb :=
    ⟨wx_win_mono (by omega) hbound.1, by have := hbound.2; omega⟩
  obtain ⟨hwin, hsz⟩ : VBound W (N0 + N1 + (4 + 4 * count + 2 * n)) qb :=
    ⟨wx_win_mono (by omega) hbound.1, by have := hbound.2; omega⟩
  have hW : 4 ≤ W := by
    by_contra h
    have h0 : W - 3 = 0 := by omega
    rw [h0] at hsz; simp at hsz
  have hW3 : 3 ≤ W := by omega
  have hszZ : (qb : ℤ) + 8 * ((N0 + N1 + (4 + 4 * count + 2 * n) : ℕ) : ℤ) + 8 < 2 ^ (W - 3) := by
    exact_mod_cast hsz
  have h12 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have h23 : (2 : ℤ) ^ (W - 2) = 2 * 2 ^ (W - 3) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨G, hGdef⟩ : ∃ G, G = cGet * (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 1) ^ 2 :=
    ⟨_, rfl⟩
  have hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G := hGdef ▸ vf_G_mono (by omega)
  have hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G := hGdef ▸ vf_G_mono (by omega)
  have hw0 : Win W (4 * N0 + 4) := vf_win_mono (by omega) hwin
  have hw1 : Win W (4 * N1 + 4) := vf_win_mono (by omega) hwin
  have hds : vfDS A M0 M1 N0 N1 := ⟨hd0, hd1⟩
  have hreqM : M0 (BitVec.ofInt W req) = mP req := by
    rw [hmP, vf_vmem_R0 (by omega) hq1 hq2]
  have hrespM : M0 (BitVec.ofInt W resp) = mP resp := by
    rw [hmP, vf_vmem_R0 (by omega) hr1 hr2]
  have hsubT : ∀ x ∈ pcdTemps, x ∈ [vA, vBASE, vRB, vEP, vOFF, vX, vADR, vF, vT, vCNT, vNN, vC,
      vAB, vZ, vPC] := by decide
  have hS56 : ∀ y ∈ [vA, vBASE, vRB, vEP, vOFF, vX, vADR, vF, vT, vCNT, vNN, vC, vAB, vZ, vPC],
      y.val < 56 := by decide
  have key : vfRC O (flowBlockS S req resp) A [] (fun t A' => ∃ N0' N1', N0 ≤ N0' ∧ N1 ≤ N1' ∧
      N0' + N1' ≤ N0 + N1 + (4 + 4 * count + 2 * n) ∧
      VRel A' (writeAnswer mP (mP resp).toInt Q (O Q)) (pc + 1) N0' N1' ∧ pcdFrame nw A A' ∧
      pcdDZ A' ∧
      t ≤ cC req + cC resp + cFlow * (4 + 4 * count + 2 * n) *
        (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 2) ^ 2 +
        cIns * ((isum N0' - isum N0) + (isum N1' - isum N1)) + pcdCost S τ count n nw) := by
    rw [show flowBlockS S req resp = seqs ([.setc vA req, vget vA vBASE, .setc vA resp,
      vget vA vRB, .mov vEP vQB, .setc vOFF 0] ++ ([qword, qword, qword, qword, .add vT vQB vONE,
      .eget vCNT vT, .eget vNN vQB, .setc vC 0, .sub vC vC vCNT,
      .loop vC (seqs [qword, qword, qword, .add vC vC vONE])] ++ ([.mov vAB vEP, nestS S] ++
      ([.setc vOFF 0, .mov vEP vAB, .setc vC 0, .sub vC vC vCNT, .sub vC vC vNN,
      .loop vC (seqs [.eget vX vEP, vwriteX vRB vOFF vX, .add vEP vEP vONE, .add vOFF vOFF vONE,
        .add vC vC vONE])] ++
      [.setc vZ 0, .mov vT vQB, .sub vC vQB vEP,
      .loop vC (seqs [.eset vT vZ, .add vT vT vONE, .add vC vC vONE]), .add vPC vPC vONE]))))
      from rfl]
    rw [show ([] : List IntegerQuery) = [] ++ ([] ++ ([] ++ ([] ++ []))) from rfl]

    refine vfRC.seqs_append _ _ (vf_phase1 (O := O) req resp hds hw0 hG0) ?_
    rintro t1 A1 ⟨ht1, hds1, hB1, hRB1, hEP1, hOFF1, hk1, he1⟩
    have hqb1 : (A1.v vQB).toInt = qb := by rw [hk1.get vQB (by decide), hqb]

    refine vfRC.seqs_append _ _ (vf_phase2 (O := O) hW3 hds1 hw0 hw1 hG0 hG1 (b := b)
      (qb := qb) (count := count) (n := n) (by rw [hB1, hreqM, hb]) hqb1
      (by rw [hEP1, hk1.get vQB (by decide)]) hOFF1 (by rw [hk1.get vONE (by decide), hone])
      (by rw [← hmP]; exact hcount) (by rw [← hmP]; exact hn) (by push_cast at hszZ; omega)) ?_
    rintro t2 A2 ⟨ht2, ⟨hds2, hEP2, hOFF2, he2, hk2⟩, hCNT2, hNN2⟩
    have hqb2 : (A2.v vQB).toInt = qb := by rw [hk2.get vQB (by decide), hqb1]
    have hQ2 : readE A2.e qb = Q := by
      rw [← hQ]
      refine vf_readE_copy hb (fun j h1 h2 => ?_)
      rw [he2 j, if_pos ⟨h1, by rw [hcount] at h2; exact h2⟩, hmP]
    have hz2 : ∀ j, qb + (4 + 3 * count) ≤ j → A2.e j = 0 := by
      intro j hj
      rw [he2 j, if_neg (by omega), he1]
      exact hqbe j (by rw [hqbN]; omega)
    have hone2 : A2.v vONE = 1 := by
      rw [hk2.get vONE (by decide), hk1.get vONE (by decide), hone]
    have hN2 : A2.v pcdN = BitVec.ofNat W nw := by
      rw [hk2.get pcdN (by decide), hk1.get pcdN (by decide), hN]
    have hDZ2 : pcdDZ A2 :=
      ⟨fun i => by rw [hk2.2 2 (by decide), hk1.2 2 (by decide)]; exact hDZ.1 i,
       fun i => by rw [hk2.2 10 (by decide), hk1.2 10 (by decide)]; exact hDZ.2 i⟩

    refine vfRC.seqs_append _ _ (pcd_phase3 (O := O) hW2 S hPS hqb2
      (by rw [hEP2]; push_cast; ring) hQ2 hlen hQn hz2 hCNT2 hNN2 hone2 hN2 hDZ2
      (by rw [← hQ] at hrunS ⊢; exact hrunS) hboundN) ?_
    rintro t3 A3 ⟨⟨tn, rfl, htn⟩, g3, hab3, ha3hi, ha3lo, hDZ3, he3⟩
    have hds3 : vfDS A3 M0 M1 N0 N1 :=
      hds2.congr (g3 _ (by decide) (by decide)) (g3 _ (by decide) (by decide)) ha3hi
    have hone3 : A3.v vONE = 1 := by rw [g3 vONE (by decide) (by decide), hone2]

    refine vfRC.seqs_append _ _ (vf_phase4 (O := O) hW3 (Nt := N0 + N1 + (4 + 4 * count + 2 * n))
      (G := G) (rb := (mP resp).toInt) (ab := qb + (4 + 3 * count)) (count := count) (n := n)
      hds3 (by rw [hab3, hEP2]; push_cast; ring)
      (by rw [g3 vCNT (by decide) (by decide)]; exact hCNT2)
      (by rw [g3 vNN (by decide) (by decide)]; exact hNN2)
      (by rw [g3 vRB (by decide) (by decide), hk2.get vRB (by decide), hRB1, hrespM]) hone3 he3
      (by omega) hwin (by rw [hGdef]) (by push_cast at hszZ ⊢; omega)
      (by push_cast at hszZ ⊢; omega)) ?_
    rintro t4 A4 ⟨s, ⟨N0', N1', M0', M1', hn0, hn1, hn01, hds4, hmap4, hEP4, hOFF4, hC4, he4,
      hk4, hs⟩, ht4⟩
    have hpc4 : A4.v vPC = BitVec.ofNat W pc := by
      rw [hk4.get vPC (by decide), g3 vPC (by decide) (by decide), hk2.get vPC (by decide),
        hk1.get vPC (by decide), hpc]

    refine (vf_phase5 (O := O) hW3 (qb := qb) (L := 4 + 3 * count + (count + n)) (pc := pc) hds4
      (by rw [hk4.get vQB (by decide), g3 vQB (by decide) (by decide), hqb2])
      (by rw [hEP4]; push_cast; ring) (by rw [hk4.get vONE (by decide), hone3]) hpc4
      (by push_cast at hszZ ⊢; omega)).mono ?_
    rintro t5 A5 ⟨ht5, hds5, he5, hpc5, hk5, ha5⟩
    have k12 : vfKeep A A2 [vA, vBASE, vRB, vEP, vOFF, vX, vADR, vF, vT, vCNT, vNN, vC, vAB, vZ,
        vPC] := (hk1.sub (by decide)).trans (hk2.sub (by decide))
    have k45 : vfKeep A3 A5 [vA, vBASE, vRB, vEP, vOFF, vX, vADR, vF, vT, vCNT, vNN, vC, vAB, vZ,
        vPC] := (hk4.sub (by decide)).trans (hk5.sub (by decide))
    have kAll : ∀ x : Fin NV, 23 ≤ x.val → x.val ≠ 28 → x.val ≠ 29 →
        x ∉ [vA, vBASE, vRB, vEP, vOFF, vX, vADR, vF, vT, vCNT, vNN, vC, vAB, vZ, vPC] →
        A5.v x = A.v x := by
      intro x a b c d
      rw [k45.1 x a b c d, g3 x (fun h => d (by rw [h]; decide)) (fun h => d (hsubT x h)),
        k12.1 x a b c d]
    have heA : A5.e = A.e := by
      funext j
      rw [he5 j]
      split_ifs with h
      · exact (hqbe j (by rw [hqbN]; exact h.1)).symm
      · rw [he4]
        simp only [writeE, hlen, hQn]
        rw [if_neg (by omega), if_neg (by omega), he2 j, if_neg (by omega), he1]
    have hqbA : A5.v vQB = A.v vQB := kAll vQB (by decide) (by decide) (by decide) (by decide)
    refine ⟨N0', N1', hn0, hn1, by omega, ⟨M0', M1', hds5.1, hds5.2, fun a => ?_, hpc5,
      by rw [kAll vRUN (by decide) (by decide) (by decide) (by decide), hrun],
      by rw [kAll vONE (by decide) (by decide) (by decide) (by decide), hone],
      by rw [hqbA]; exact hqb0,
      by rw [hqbA, heA]; exact hqbe⟩,
      ⟨fun x hx => kAll x (by omega) (by omega) (by omega)
        (fun hm => by have := hS56 x hm; omega),
       fun t ht i hi => by rw [k45.2 t (by omega), ha3lo t ht i hi, k12.2 t (by omega)], heA,
       hqbA⟩,
      ⟨fun i => by rw [k45.2 2 (by decide)]; exact hDZ3.1 i,
       fun i => by rw [k45.2 10 (by decide)]; exact hDZ3.2 i⟩, ?_⟩
    · rw [vf_writeAnswer_eq mP A2.e (mP resp).toInt (qb + (4 + 3 * count)), hmap4 a, hlen, hQn,
        ← hmP]
    · have hXY : (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 1) ^ 2 ≤
          (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) _
      have hY : 1 ≤ (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 2) ^ 2 :=
        Nat.one_le_pow _ _ (by omega)
      subst hGdef
      have := vf_time_final (t3 := 2 + (4 + 4 * count + 2 * n)) (hXY := hXY) (hY := hY)
        (ht1 := ht1) (ht2 := ht2) (ht3 := rfl) (ht4 := ht4) (hs := hs) (ht5 := ht5)
      omega
  obtain ⟨t, A', E, N0', N1', h1, h2, h3, h4, h5, h6, h7⟩ := key
  exact ⟨N0', N1', t, A', h1, h2, h3, E, h4, h5, h6, h7⟩

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem pcd_chain_disp (hW : 1 ≤ W) (S : List TrulySubcubicAPSP.Instr) :
    ∀ (L : List WordInstruction) (k : ℕ) (ins : WordInstruction),
    L[k]? = some ins → k < 2 ^ (W - 1) → ∀ A : St W, A.v vDIS = BitVec.ofNat W k → A.v vONE = 1 →
    ∃ B, Same A B ∧ ∀ t tr B', HExec O (blockS S ins) B t tr B' →
      HExec O (chainS S L) A (t + 8 * k + 2) tr B'
  | [], k, ins, h, _, _, _, _ => by simp at h
  | i :: rest, 0, ins, h, _, A, hd, ho => by
    simp at h; subst h
    refine ⟨A.setv vE (A.v vDIS - A.v vONE), ⟨rfl, rfl, fun x hx _ => by simp [hx]⟩,
      fun t tr B' hB => ?_⟩
    have hneg : ((A.setv vE (A.v vDIS - A.v vONE)).v vE).toInt < 0 := by
      simp only [St.setv_v, if_true, hd, ho, toInt_m1 hW]; omega
    exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.sub _ _ _ _)
      (HExec.iteT _ _ _ _ _ _ _ hneg hB)).pcaCast (by omega) (by simp)
  | i :: rest, k + 1, ins, h, hk, A, hd, ho => by
    simp only [List.getElem?_cons_succ] at h
    have hE : A.v vDIS - A.v vONE = BitVec.ofNat W k := by
      rw [hd, ho, ← pc_succ, add_sub_cancel_right]
    set A1 := A.setv vE (A.v vDIS - A.v vONE) with hA1
    set A2 := A1.setv vDIS (A1.v vE) with hA2
    obtain ⟨B, hs, hB⟩ := pcd_chain_disp hW S rest k ins h (by omega) A2
      (by simp [hA2, hA1, hE]) (by simp [hA2, hA1, ho, show vONE ≠ vDIS by decide,
        show vONE ≠ vE by decide])
    refine ⟨B, Same.trans (B := A2) ⟨rfl, rfl, fun x a b => by simp [hA2, hA1, a, b]⟩ hs,
      fun t tr B' hb => ?_⟩
    have hnn : ¬ (A1.v vE).toInt < 0 := by
      simp only [hA1, St.setv_v, if_true, hE, toInt_ofNat_small hW (show k < 2 ^ (W - 1) by omega)]
      omega
    exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.sub _ _ _ _) (HExec.iteF _ _ _ _ _ _ _ hnn
      (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.mov _ _ _) (hB t tr B' hb)))).pcaCast
      (by ring) (by simp)

theorem pcd_vm_disp (hW : 1 ≤ W) (S : List TrulySubcubicAPSP.Instr) (P : WordProgram)
    (hlen : P.length < 2 ^ (W - 1)) {A : St W}
    {m : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A m pc N0 N1) {ins : WordInstruction}
    (hi : P[pc]? = some ins) :
    ∃ B, VRel B m pc N0 N1 ∧ VFrame A B ∧ pc < P.length ∧ ins ∈ P ∧
      ∀ t tr B', HExec O (blockS S ins) B t tr B' →
        HExec O (.seq (.mov vDIS vPC) (chainS S P)) A (2 + (t + 8 * pc + 2)) tr B' := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hi
  have hmem : ins ∈ P := List.mem_iff_getElem?.mpr ⟨pc, hi⟩
  obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := id h
  set A1 := A.setv vDIS (A.v vPC) with hA1
  have s1 : Same A A1 := ⟨rfl, rfl, fun x _ hx => by simp [hA1, hx]⟩
  obtain ⟨B, hs, hB⟩ := pcd_chain_disp (O := O) hW S P pc ins hi (by omega) A1
    (by simp [hA1, hp]) (by simp [hA1, ho, show vONE ≠ vDIS by decide])
  refine ⟨B, h.same (s1.trans hs), VFrame.same (s1.trans hs), hlt, hmem, fun t tr B' hb => ?_⟩
  exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.mov _ _ _) (hB t tr B' hb)).pcaCast rfl (by simp)

def pcdTraceCost (S : List TrulySubcubicAPSP.Instr) (τ : IntegerQuery → ℕ) (nw : ℕ)
    (tr : List IntegerQuery) : ℕ :=
  (tr.map fun Q => pcdCost S (τ Q) Q.graph.arcs.length Q.graph.n nw).sum

theorem pcd_vm_runS (hW2 : 2 ≤ W) (S : List TrulySubcubicAPSP.Instr)
    (hPS : PMag (SP.SPV.spv_prog S) < 2 ^ (W - 1)) (P : WordProgram)
    (hP : ∀ ins ∈ P, InsGood W ins) (hlen : P.length < 2 ^ (W - 1))
    (Nmax QB nw τmax : ℕ) (τ : IntegerQuery → ℕ)
    (hB : VBound W (5 * Nmax + τmax + nw + 64) QB) :
    ∀ pc m time trace out, WordRun P O pc m time trace out →
    (∀ Q ∈ trace, pcdSRun S W O Q (τ Q) ∧ τ Q ≤ τmax) →
    ∀ (A : St W) (N0 N1 : ℕ), VRel A m pc N0 N1 → (A.v vQB).toInt.toNat = QB →
      N0 + N1 + time ≤ Nmax → A.v pcdN = BitVec.ofNat W nw → pcdDZ A →
      ∃ t A' N0' N1', HExec O (vmLoopS S P) A t [] A' ∧ VOut A' out N0' N1' ∧
        pcdFrame nw A A' ∧ pcdDZ A' ∧
        N0 ≤ N0' ∧ N1 ≤ N1' ∧ N0' + N1' ≤ Nmax ∧
        t + cIns * (isum N0 + isum N1) ≤
          time * (KP P + cFlow * (Nat.size Nmax + 2) ^ 2) + cIns * (isum N0' + isum N1') +
          pcdTraceCost S τ nw trace := by
  have hW : 1 ≤ W := by omega
  have hrun : ∀ (A : St W) (m : ℤ → BitVec W) (pc N0 N1 : ℕ), VRel A m pc N0 N1 →
      (A.v vRUN).toInt < 0 := by
    intro A m pc N0 N1 h
    obtain ⟨-, -, -, -, -, -, hr, -⟩ := h
    rw [hr, toInt_ofInt_inR hW ⟨by
      have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
      omega, by have : (0 : ℤ) < 2 ^ (W - 1) := by positivity
                omega⟩]; omega
  have hKP : ∀ ins ∈ P, 8 * P.length + 200 + insC ins ≤ KP P := by
    intro ins hi; have := insC_le hi; unfold KP; omega
  intro pc m time trace out hr
  induction hr with
  | halt pc m h =>
    intro _ A N0 N1 hv hq hN hNw hDZ
    obtain ⟨B, hvB, hfB, hlt, hmem, hE⟩ := pcd_vm_disp (O := O) hW S P hlen hv h
    set B' := B.setv vRUN (BitVec.ofInt W 0) with hB'
    have E1 := hE _ _ _ (HExec.setc vRUN 0 B)
    have hstop : ¬ (B'.v vRUN).toInt < 0 := by simp [hB']
    have hfB' : VFrame A B' := by
      refine hfB.trans ⟨fun x hx => ?_, fun _ _ => rfl, rfl,
        by simp [hB', show vQB ≠ vRUN by decide]⟩
      have : x ≠ vRUN := fun e => by rw [e] at hx; revert hx; decide
      simp [hB', this]
    refine ⟨_, B', N0, N1, HExec.loopT _ _ _ _ _ _ _ _ _ (hrun A m pc N0 N1 hv) E1
        (HExec.loopF _ _ _ hstop), ?_, pcdFrame.of_vframe hfB', pcdDZ.of_vframe hfB' hDZ,
        le_rfl, le_rfl, by omega, ?_⟩
    · obtain ⟨M0, M1, h0, h1, hm, -, -, ho, hq0, hz⟩ := hvB
      exact ⟨M0, M1, vm_dinv_setv h0 _ (by decide) _, vm_dinv_setv h1 _ (by decide) _, hm,
        by simp [hB', ho, show vONE ≠ vRUN by decide],
        by simp [hB', show vQB ≠ vRUN by decide, hq0],
        by simpa [hB', show vQB ≠ vRUN by decide] using hz⟩
    · have := hKP _ hmem
      rw [cC_0]; unfold pcdTraceCost; simp only [List.map_nil, List.sum_nil]; omega
  | scalar pc pc' m m' out time trace i h step rest ih =>
    intro htr A N0 N1 hv hq hN hNw hDZ
    obtain ⟨B, hvB, hfB, hlt, hmem, hE⟩ := pcd_vm_disp (O := O) hW S P hlen hv h
    have hw : Win W (4 * N0 + 8) := win_mono (by omega) hB.1
    obtain ⟨N0'', t1, A2, hN1, hN2, E1, hv2, hf2, ht1⟩ :=
      vm_scalar (O := O) hW i (hP _ hmem) step hvB hw
    have hq2 : (A2.v vQB).toInt.toNat = QB := by rw [hf2.2.2.2, hfB.2.2.2, hq]
    have hf12 := hfB.trans hf2
    obtain ⟨t2, A3, N0', N1', E2, ho, hf3, hz3, h1, h2, h3, ht2⟩ :=
      ih htr A2 N0'' N1 hv2 hq2 (by omega) (by rw [hf12.1 pcdN (by decide), hNw])
        (pcdDZ.of_vframe hf12 hDZ)
    refine ⟨_, A3, N0', N1', (HExec.loopT _ _ _ _ _ _ _ _ _ (hrun A m pc N0 N1 hv) (hE _ _ _ E1)
        E2).pcaCast rfl (by simp), ho, (pcdFrame.of_vframe hf12).trans hf3, hz3, by omega, h2,
        h3, ?_⟩
    have hk := hKP _ hmem
    have hs : (Nat.size N0 + 1) ^ 2 ≤ (Nat.size Nmax + 2) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.size_le_size (show N0 ≤ Nmax by omega); omega) 2
    have hs2 : cGet * (Nat.size N0 + 1) ^ 2 ≤ cGet * (Nat.size Nmax + 2) ^ 2 :=
      Nat.mul_le_mul_left _ hs
    rw [add_mul, one_mul]
    generalize pcdTraceCost S τ nw trace = TC at *
    generalize time * (KP P + cFlow * (Nat.size Nmax + 2) ^ 2) = TK at *
    generalize cGet * (Nat.size N0 + 1) ^ 2 = g at *
    unfold cFlow
    generalize (Nat.size Nmax + 2) ^ 2 = S at *
    simp only [cGet, cIns] at *
    omega
  | flow pc m out time trace req resp h valid rest ih =>
    intro htr A N0 N1 hv hq hN hNw hDZ
    obtain ⟨B, hvB, hfB, hlt, hmem, hE⟩ := pcd_vm_disp (O := O) hW S P hlen hv h
    have hg : InR W req ∧ InR W resp := hP _ hmem
    set Q := readQuery m req with hQdef
    set c := 4 + 4 * Q.graph.arcs.length + 2 * Q.graph.n with hc
    obtain ⟨hSQ, hτQ⟩ := htr Q (List.mem_cons_self ..)
    have hqB : (B.v vQB).toInt.toNat = QB := by rw [hfB.2.2.2, hq]
    have hbd : VBound W (N0 + N1 + c + pcdX (τ Q) Q.graph.arcs.length Q.graph.n nw)
        (B.v vQB).toInt.toNat := by
      rw [hqB]; obtain ⟨b1, b2⟩ := hB
      have hle : N0 + N1 + c + pcdX (τ Q) Q.graph.arcs.length Q.graph.n nw ≤
          5 * Nmax + τmax + nw + 64 := by
        unfold pcdX; clear_value c Q; omega
      exact ⟨win_mono (by omega) b1, by omega⟩
    obtain ⟨N0'', N1'', t1, A2, hN1, hN2, hN3, E1, hv2, hf2, hz2, ht1⟩ :=
      pcd_flowBlockS S W O req resp hg.1.1 hg.1.2 hg.2.1 hg.2.2 B m pc N0 N1 hvB valid
        (pcdDZ.of_vframe hfB hDZ) nw (τ Q) (by rw [hfB.1 pcdN (by decide), hNw]) hSQ hW2 hPS hbd
    rw [← hQdef] at hN3 ht1 hv2
    have hq2 : (A2.v vQB).toInt.toNat = QB := by rw [hf2.2.2.2, hqB]
    have hf12 := (pcdFrame.of_vframe (nw := nw) hfB).trans hf2
    obtain ⟨t2, A3, N0', N1', E2, ho, hf3, hz3, h1, h2, h3, ht2⟩ :=
      ih (fun Q' hQ' => htr Q' (List.mem_cons_of_mem _ hQ')) A2 N0'' N1'' hv2 hq2
        (by clear_value c Q; omega) (by rw [hf12.1 pcdN (by decide), hNw]) hz2
    have E := (HExec.loopT _ _ _ _ _ _ _ _ _ (hrun A m pc N0 N1 hv) (hE _ _ _ E1) E2).pcaCast
      (O := O) rfl (show ([] : List IntegerQuery) ++ [] = [] by simp)
    refine ⟨_, A3, N0', N1', E, ho, hf12.trans hf3, hz3, by omega, by omega, h3, ?_⟩
    have hk := hKP _ hmem
    simp only [insC] at hk
    have hc4 : 4 ≤ c := by omega
    have hs : (Nat.size (N0 + N1 + c) + 2) ^ 2 ≤ (Nat.size Nmax + 2) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.size_le_size (show N0 + N1 + c ≤ Nmax by omega); omega) 2
    have e1 : cFlow * c * (Nat.size (N0 + N1 + c) + 2) ^ 2 ≤ c * (cFlow * (Nat.size Nmax + 2) ^ 2) := by
      rw [mul_comm cFlow c, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    have e2 : KP P ≤ c * KP P := Nat.le_mul_of_pos_left _ (by omega)
    have i1 := isum_mono hN1
    have i2 := isum_mono hN2
    have e3 : time + 4 + 4 * Q.graph.arcs.length + 2 * Q.graph.n = time + c := by omega
    have e4 : pcdTraceCost S τ nw (Q :: trace) =
        pcdCost S (τ Q) Q.graph.arcs.length Q.graph.n nw + pcdTraceCost S τ nw trace := by
      unfold pcdTraceCost; simp
    rw [e3, add_mul, mul_add c, e4]
    rw [← hc] at ht1
    generalize pcdTraceCost S τ nw trace = TC at *
    generalize pcdCost S (τ Q) Q.graph.arcs.length Q.graph.n nw = NC at *
    generalize time * (KP P + cFlow * (Nat.size Nmax + 2) ^ 2) = TK at *
    generalize c * KP P = cK at *
    generalize c * (cFlow * (Nat.size Nmax + 2) ^ 2) = cF at *
    generalize cFlow * c * (Nat.size (N0 + N1 + c) + 2) ^ 2 = F at *
    simp only [cIns] at *
    omega

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ}

def aX : Fin NA := 0
def aY : Fin NA := 1

theorem pcdw_J0_lt : ∀ t ∈ J0.arrs, 16 ≤ t.val ∧ t.val < 24 := by decide
theorem pcdw_J1_ge : ∀ t ∈ J1.arrs, 24 ≤ t.val := by decide

def triFwd : List HS :=
  [ .eget dIN lI, .mov dKEY lI, dset J0, .add lI lI lONE,
    .eget dIN lI, .mov dKEY lI, dset J0, .add lI lI lONE,
    .eget dIN lI, .mov dKEY lI, dset J0, .add lI lI lONE ]

def triRev : List HS :=
  [ .add lT lI lONE, .eget dIN lT, .mov dKEY lI, dset J0,
    .eget dIN lI, .mov dKEY lT, dset J0,
    .add lT lT lONE, .eget dIN lT, .mov dKEY lT, dset J0, .add lI lT lONE ]

def loadIn (rev : Bool) : HS :=
  seqs [ .setc lONE 1, .setc lI 0,
    .eget dIN lI, .mov dKEY lI, dset J0, .add lI lI lONE,
    .eget dIN lI, .mov dKEY lI, dset J0, .add lI lI lONE,
    .mov dIN wMODE, .mov dKEY lI, dset J0, .add lI lI lONE,
    .setc lC 0, .sub lC lC wM,
    .loop lC (seqs ((if rev then triRev else triFwd) ++ [.add lC lC lONE])) ]

def extract (arr : Fin NA) : HS :=
  seqs [ .setc lONE 1, .setc lC 0, .sub lC lC wN, .mov lI wL, .setc lU 0,
    .loop lC (seqs [ .mov dKEY lI, dget J0, .aset arr lU dVAL, .add lI lI lONE,
      .add lU lU lONE, .add lC lC lONE ]) ]

def finishG : HS :=
  seqs [ .setc fONE 1, .setc fSX 0, .setc fSY 0, .setc fP 3, .setc fK 0, .sub fK fK wM,
    .loop fK (seqs [ .eget fT fP, .add fP fP fONE, .eget fH fP, .add fP fP fONE,
      .eget fC fP, .add fP fP fONE,
      .aget fXT aX fT, .aget fXH aX fH, .sub fD fXT fXH, .ite fD (.add fSX fSX fC) .skip,
      .aget fXT aY fT, .aget fXH aY fH, .sub fD fXH fXT, .ite fD (.add fSY fSY fC) .skip,
      .add fK fK fONE ]),
    .sub fD fSY fSX,
    .mov fP wL, .setc fV 0, .setc fK 0, .sub fK fK wN,
    .ite fD
      (.loop fK (seqs [ .aget fXT aY fV, .sub fB fONE fXT, .eset fP fB, .add fP fP fONE,
        .add fV fV fONE, .add fK fK fONE ]))
      (.loop fK (seqs [ .aget fXT aX fV, .eset fP fXT, .add fP fP fONE,
        .add fV fV fONE, .add fK fK fONE ])) ]

def finishR : HS :=
  seqs [ .setc fONE 1, .mov fP wL, .setc fV 0, .setc fK 0, .sub fK fK wN,
    .loop fK (seqs [ .aget fXT aX fV, .eset fP fXT, .add fP fP fONE, .add fV fV fONE,
      .add fK fK fONE ]) ]

def WFrame (A A' : St W) : Prop :=
  (∀ x : Fin NV, 32 ≤ x.val → A'.v x = A.v x) ∧ A'.v J1.kv = A.v J1.kv ∧
  (∀ t : Fin NA, (t.val < 16 ∨ 24 ≤ t.val) → A'.a t = A.a t) ∧ A'.e = A.e

def XFrame (arr : Fin NA) (A A' : St W) : Prop :=
  (∀ x : Fin NV, 32 ≤ x.val → A'.v x = A.v x) ∧ A'.v J1.kv = A.v J1.kv ∧
  (∀ t : Fin NA, (t.val < 16 ∨ 24 ≤ t.val) → t ≠ arr → A'.a t = A.a t) ∧ A'.e = A.e

def LoadSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (rev : Bool) (A : St W) (m : ℕ),
    DInv J0 A (fun _ => 0) 0 → A.v wM = BitVec.ofNat W m → Win W (8 * (3 + 3 * m) + 8) →
    ∃ N, N ≤ 3 + 3 * m ∧
      Runs O (loadIn rev) A
        ((3 + 3 * m) * (cGet * (Nat.size (3 + 3 * m) + 1) ^ 2 + 100) + cIns * isum N + 100)
        (fun A' => DInv J0 A' (LoadMap rev A (3 + 3 * m)) N ∧ WFrame A A')

def ExtractSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (arr : Fin NA), arr.val < 2 →
    ∀ (A : St W) (M : BitVec W → BitVec W) (N n L : ℕ), DInv J0 A M N →
      A.v wN = BitVec.ofNat W n → A.v wL = BitVec.ofNat W L →
      Win W (4 * N + 4) → Win W n → L + n + 1 < 2 ^ (W - 1) →
      Runs O (extract arr) A (n * (cGet * (Nat.size N + 1) ^ 2 + 100) + 20)
        (fun A' => DInv J0 A' M N ∧ (∀ v < n, A'.a arr v = M (BitVec.ofNat W (L + v))) ∧
          XFrame arr A A')

def FinishGSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (A : St W) (n L : ℕ) (as : List IntegerArc)
    (X Y : Finset ℕ),
    A.v wN = BitVec.ofNat W n → A.v wL = BitVec.ofNat W L → A.v wM = BitVec.ofNat W as.length →
    L = 3 + 3 * as.length →
    (∀ j (h : j < as.length), A.e (3 + 3 * j) = BitVec.ofNat W as[j].tail ∧
      A.e (4 + 3 * j) = BitVec.ofNat W as[j].head ∧ A.e (5 + 3 * j) = BitVec.ofNat W as[j].capacity) →
    (∀ e ∈ as, e.tail < n ∧ e.head < n) →
    (∀ v < n, A.a aX v = BitVec.ofNat W (if v ∈ X then 1 else 0)) →
    (∀ v < n, A.a aY v = BitVec.ofNat W (if v ∈ Y then 1 else 0)) →
    Win W n → (as.map IntegerArc.capacity).sum < 2 ^ (W - 2) → L + n + 1 < 2 ^ (W - 1) →
    Runs O finishG A (300 * (as.length + n) + 300)
      (fun A' => ∀ j : ℕ, A'.e j =
        if L ≤ j ∧ j < L + n then
          BitVec.ofNat W (if j - L ∈ (if sumIn as X ≤ sumOut as Y then X else Finset.range n \ Y)
            then 1 else 0)
        else A.e j)

def FinishRSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (A : St W) (n L : ℕ),
    A.v wN = BitVec.ofNat W n → A.v wL = BitVec.ofNat W L → Win W n → L + n + 1 < 2 ^ (W - 1) →
    Runs O finishR A (100 * n + 100)
      (fun A' => ∀ j : ℕ, A'.e j = if L ≤ j ∧ j < L + n then A.a aX (j - L) else A.e j)

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV.PCA.PCDW

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def wl_RP (O : IntegerQuery → IntegerAnswer) (s : HS) (A : St W) (N0 c : ℕ)
    (Post : St W → ℕ → Prop) : Prop :=
  ∃ t A' N', HExec O s A t [] A' ∧ Post A' N' ∧ t + cIns * isum N0 ≤ c + cIns * isum N'

theorem wl_RP.cons {s : HS} {r : List HS} {A : St W} {N0 c1 c2 : ℕ}
    {P1 P2 : St W → ℕ → Prop} (h1 : wl_RP O s A N0 c1 P1)
    (h2 : ∀ A1 N1, P1 A1 N1 → wl_RP O (seqs r) A1 N1 c2 P2) :
    wl_RP O (seqs (s :: r)) A N0 (c1 + c2) P2 := by
  obtain ⟨t1, A1, N1, E1, p1, h1⟩ := h1
  obtain ⟨t2, A2, N2, E2, p2, h2⟩ := h2 A1 N1 p1
  exact ⟨t1 + t2, A2, N2, HExec.seqs_cons E1 E2, p2, by omega⟩

theorem wl_RP.nil {A : St W} {N0 : ℕ} {P : St W → ℕ → Prop} (h : P A N0) :
    wl_RP O (seqs []) A N0 0 P :=
  ⟨0, A, N0, HExec.seqs_nil A, h, by omega⟩

theorem wl_RP.step {s : HS} {r : List HS} {A A1 : St W} {t N0 c2 : ℕ}
    {P2 : St W → ℕ → Prop} (h : HExec O s A t [] A1) (h2 : wl_RP O (seqs r) A1 N0 c2 P2) :
    wl_RP O (seqs (s :: r)) A N0 (t + c2) P2 := by
  obtain ⟨t2, A2, N2, E2, p2, h2⟩ := h2
  exact ⟨t + t2, A2, N2, HExec.seqs_cons h E2, p2, by omega⟩

theorem wl_RP.le {s : HS} {A : St W} {N0 c c' : ℕ} {P : St W → ℕ → Prop}
    (h : wl_RP O s A N0 c P) (hc : c ≤ c') : wl_RP O s A N0 c' P := by
  obtain ⟨t, A', N', E, p, h⟩ := h
  exact ⟨t, A', N', E, p, by omega⟩

theorem wl_isum_mono {a b : ℕ} (h : a ≤ b) : isum a ≤ isum b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem wl_loop (c : Fin NV) (body : HS) (M cost : ℕ) (Inv : ℕ → St W → ℕ → Prop)
    (hc : ∀ k A N, k ≤ M → Inv k A N → (A.v c).toInt = (k : ℤ) - M)
    (hstep : ∀ k, k < M → ∀ A N, Inv k A N → wl_RP O body A N cost (Inv (k + 1))) :
    ∀ A N, Inv 0 A N → wl_RP O (.loop c body) A N (M * (cost + 5) + 5) (Inv M) := by
  suffices H : ∀ j k A N, k + j = M → Inv k A N →
      wl_RP O (.loop c body) A N (j * (cost + 5) + 5) (Inv M) by
    intro A N h; exact H M 0 A N (by omega) h
  intro j
  induction j with
  | zero =>
    intro k A N hk h
    have e := hc k A N (by omega) h
    have hk' : k = M := by omega
    subst hk'
    exact ⟨5, A, N, HExec.loopF _ _ _ (by omega), h, by omega⟩
  | succ j ih =>
    intro k A N hk h
    have e := hc k A N (by omega) h
    obtain ⟨t1, A1, N1, E1, p1, h1⟩ := hstep k (by omega) A N h
    obtain ⟨t2, A2, N2, E2, p2, h2⟩ := ih (k + 1) A1 N1 (by omega) p1
    have E := HExec.loopT c body A A1 A2 t1 t2 [] [] (by omega) E1 E2
    rw [List.nil_append] at E
    refine ⟨t1 + 5 + t2, A2, N2, E, p2, ?_⟩
    rw [Nat.succ_mul]; omega

theorem wl_W1 {k : ℕ} (h : Win W k) : 1 ≤ W := by
  rcases Nat.eq_zero_or_pos W with e | e
  · subst e; unfold Win at h; norm_num at h; omega
  · exact e

theorem wl_toInt_ofNat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := by
  rw [show BitVec.ofNat W k = BitVec.ofInt W (k : ℤ) by simp]
  exact toInt_ofInt_inR hW ⟨by have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
                               omega, by exact_mod_cast hk⟩

theorem wl_ofNat_succ (k : ℕ) : BitVec.ofNat W k + 1 = BitVec.ofNat W (k + 1) := by
  rw [show (1 : BitVec W) = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_add]

theorem wl_neg_toInt (hW : 1 ≤ W) {m : ℕ} (hm : m < 2 ^ (W - 1)) :
    (BitVec.ofInt W 0 - BitVec.ofNat W m).toInt = -(m : ℤ) := by
  rw [show BitVec.ofInt W 0 - BitVec.ofNat W m = BitVec.ofInt W (-(m : ℤ)) by
    rw [show BitVec.ofNat W m = BitVec.ofInt W (m : ℤ) by simp, sub_eq_add_neg,
      ← BitVec.ofInt_neg, ← BitVec.ofInt_add]; simp]
  have hm' : (m : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hm
  have h0 : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  exact toInt_ofInt_inR hW ⟨by omega, by omega⟩

theorem wl_toInt_succ (hW : 1 ≤ W) {x : BitVec W} {z : ℤ} (hx : x.toInt = z) (hz : z < 0) :
    (x + 1).toInt = z + 1 := by
  have lo := BitVec.le_toInt x
  have e : x = BitVec.ofInt W z := by rw [← hx]; simp
  rw [e, show (1 : BitVec W) = BitVec.ofInt W 1 by simp, ← BitVec.ofInt_add]
  have h0 : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  exact toInt_ofInt_inR hW ⟨by omega, by omega⟩

theorem wl_loadmap_succ (hW : 1 ≤ W) (rev : Bool) (A : St W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    Function.update (LoadMap rev A k) (BitVec.ofNat W k) (loadWord rev A k) =
      LoadMap rev A (k + 1) := by
  funext key
  by_cases h : key = BitVec.ofNat W k
  · subst h; simp [LoadMap, wl_toInt_ofNat hW hk]
  · rw [Function.update_of_ne h]
    have hne : key.toInt ≠ k := fun e => h (by
      have h' : BitVec.ofInt W key.toInt = key := BitVec.ofInt_toInt
      rw [← h', e]; simp)
    unfold LoadMap
    by_cases c1 : 0 ≤ key.toInt ∧ key.toInt < (k : ℤ)
    · rw [if_pos c1, if_pos (by push_cast; omega)]
    · rw [if_neg c1, if_neg (by push_cast; omega)]

theorem wl_loadmap_zero (rev : Bool) (A : St W) : LoadMap rev A 0 = fun _ => 0 := by
  funext key; unfold LoadMap; rw [if_neg (by push_cast; omega)]

def wl_LS (rev : Bool) (A0 A : St W) (k N : ℕ) : Prop :=
  DInv J0 A (LoadMap rev A0 k) N ∧ N ≤ k ∧ A.v lONE = 1 ∧ WFrame A0 A

theorem wl_WF_of {A0 A A' : St W} (h : WFrame A0 A)
    (hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ J0.kv → A'.v x = A.v x)
    (ha : ∀ t : Fin NA, t ∉ J0.arrs → A'.a t = A.a t) (he : A'.e = A.e) : WFrame A0 A' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx => by
      rw [hv x (by omega) (fun e => by rw [e] at hx; revert hx; decide)]; exact h1 x hx,
    by rw [hv _ (by decide) (by decide)]; exact h2,
    fun t ht => by rw [ha t (fun hm => by have := pcdw_J0_lt t hm; omega)]; exact h3 t ht,
    by rw [he]; exact h4⟩

theorem wl_LS_setv {rev : Bool} {A0 A : St W} {k N : ℕ} (h : wl_LS rev A0 A k N) (x : Fin NV)
    (hx : x.val < 32) (h29 : x ≠ J1.kv) (h28 : x ≠ J0.kv) (h1 : x ≠ lONE) (w : BitVec W) :
    wl_LS rev A0 (A.setv x w) k N := by
  obtain ⟨hD, hN, hone, hF⟩ := h
  refine ⟨vm_dinv_setv hD x h28 w, hN, by simp [Ne.symm h1, hone], ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := hF
  refine ⟨fun y hy => ?_, by simp [Ne.symm h29, f2], fun t ht => f3 t ht, f4⟩
  have : y ≠ x := fun e => by rw [e] at hy; omega
  simp [this, f1 y hy]

theorem wl_small_ne (x : Fin NV) (hx : 23 ≤ x.val) : x ≠ dKEY ∧ x ≠ dIN := by
  constructor <;> (intro e; rw [e] at hx; revert hx; decide)

abbrev wl_G (L : ℕ) : ℕ := cGet * (Nat.size L + 1) ^ 2

theorem wl_dset {rev : Bool} {A0 A : St W} {k N L c2 : ℕ} {r : List HS}
    {P2 : St W → ℕ → Prop} (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hk : k < L)
    (hD : DInv J0 A (LoadMap rev A0 k) N) (hN : N ≤ k)
    (hkey : A.v dKEY = BitVec.ofNat W k) (hval : A.v dIN = loadWord rev A0 k)
    (hc : ∀ A' N', DInv J0 A' (LoadMap rev A0 (k + 1)) N' → N' ≤ k + 1 → DFrame J0 A A' →
      wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (dset J0 :: r)) A N (wl_G L + 50 + c2) P2 := by
  have hw : Win W (4 * N + 8) := by unfold Win at hwin ⊢; omega
  have HH := dset_spec_stub W O J0 J0_good A (LoadMap rev A0 k) N hD hw
  obtain ⟨N', h1, h2, HR⟩ := HH
  obtain ⟨t, A', E, ⟨hD', hF⟩, ht⟩ := HR
  rw [hkey, hval, wl_loadmap_succ hW1 rev A0 (by unfold Win at hwin; omega)] at hD'
  obtain ⟨t2, A2, N2, E2, p2, h2'⟩ := hc A' N' hD' (by omega) hF
  refine ⟨t + t2, A2, N2, HExec.seqs_cons E E2, p2, ?_⟩
  have i1 := wl_isum_mono h1
  have s1 : cGet * (Nat.size N + 1) ^ 2 ≤ wl_G L :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by have := Nat.size_le_size (show N ≤ L by omega); omega) 2)
  have j1 : cIns * (isum N' - isum N) = cIns * isum N' - cIns * isum N := Nat.mul_sub _ _ _
  have j2 := Nat.mul_le_mul_left cIns i1
  generalize cGet * (Nat.size N + 1) ^ 2 = g at *
  generalize wl_G L = G at *
  generalize cIns * (isum N' - isum N) = d at *
  generalize cIns * isum N' = a at *
  generalize cIns * isum N = b at *
  omega

theorem wl_store_e {rev : Bool} {A0 A : St W} {k src N L c2 : ℕ} {r : List HS}
    {P2 : St W → ℕ → Prop} (p q : Fin NV) (_hp : 23 ≤ p.val) (hq : 23 ≤ q.val)
    (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hk : k < L) (hs : src < L)
    (hLS : wl_LS rev A0 A k N) (hpv : A.v p = BitVec.ofNat W src)
    (hqv : A.v q = BitVec.ofNat W k) (hsrc : A0.e src = loadWord rev A0 k)
    (hc : ∀ A' N', wl_LS rev A0 A' (k + 1) N' →
      (∀ x : Fin NV, 23 ≤ x.val → x ≠ J0.kv → A'.v x = A.v x) → wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (.eget dIN p :: .mov dKEY q :: dset J0 :: r)) A N
      (1 + (2 + (wl_G L + 50 + c2))) P2 := by
  obtain ⟨hD, hN, h1, hF⟩ := hLS
  have hlt : src < 2 ^ (W - 1) := by unfold Win at hwin; omega
  have hpi : (A.v p).toInt = src := by rw [hpv, wl_toInt_ofNat hW1 hlt]
  have hnat : A.nat p = src := by simp [St.nat, hpi]
  have hqd := wl_small_ne q hq
  refine wl_RP.step (HExec.eget dIN p A (by omega)) (wl_RP.step (HExec.mov dKEY q _) ?_)
  refine wl_dset hW1 hwin hk (vm_dinv_setv (vm_dinv_setv hD _ (by decide) _) _ (by decide) _) hN
    ?_ ?_ ?_
  · simp [hqd.2, hqv]
  · simp [show dIN ≠ dKEY by decide, hnat, ← hsrc, hF.2.2.2]
  · intro A' N' hD' hN' hDF
    have hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ J0.kv → A'.v x = A.v x := by
      intro x hx hx0
      rw [hDF.1 x hx hx0]
      simp [(wl_small_ne x hx).1, (wl_small_ne x hx).2]
    refine hc A' N' ⟨hD', hN', by rw [hv lONE (by decide) (by decide)]; exact h1, ?_⟩ hv
    exact wl_WF_of hF hv (fun t ht => by rw [hDF.2.1 t ht]; rfl) (by rw [hDF.2.2.1]; rfl)

end ChenCapacityTerminals.Exact.HV.PCA.PCDW


end


