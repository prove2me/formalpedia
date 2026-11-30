-- Prove2me | Definitions.hex_81.hex_ea.Def_CCT_SP_U1
-- name    : CCT_SP_U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:09:20.371021+00:00
-- url     : https://prove2.me/theorems/81eaebe5-f905-4177-9327-f89511880918
-- title:
--   Schedule-and-packing word program, support unit 1
-- statement:
--   Support unit 1 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `VMFlow`, `VM1`, `VM2`, `VM3`, `VM4`, `VMStub` and others: abstract schedule definitions, interface propositions, the integer-view Hoare logic, phase programs (preprocessing, black-box terminal call, probes, conditioning test, batch levels, joint-query blocks, final output) and their correctness, resource and word-size proofs.
--
--   **Formalization Note** Each module is wrapped in its own `section`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_86.hex_45.Def_CCT_SP_U0

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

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

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vm_dinvL_congr {I : DI} {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ}
    {L : ℕ → List (BitVec W × BitVec W)} (h : DInvL I A M N L)
    (hk : A'.v I.kv = A.v I.kv) (ha : ∀ t ∈ I.arrs, A'.a t = A.a t) : DInvL I A' M N L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have eoc := ha I.oc (by simp [DI.arrs])
  have epw := ha I.pw (by simp [DI.arrs])
  have elk := ha I.lk (by simp [DI.arrs])
  have elv := ha I.lv (by simp [DI.arrs])
  refine ⟨by rw [hk]; exact h1, fun i => by rw [eoc]; exact h2 i, fun i hi => by rw [epw]; exact h3 i hi,
    h4, h5, fun i j hj => by rw [elk, elv]; exact h6 i j hj, h7, h8, h9⟩

theorem vm_dinv_congr {I : DI} {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ}
    (h : DInv I A M N) (hk : A'.v I.kv = A.v I.kv) (ha : ∀ t ∈ I.arrs, A'.a t = A.a t) :
    DInv I A' M N := by
  obtain ⟨L, hL⟩ := h; exact ⟨L, vm_dinvL_congr hL hk ha⟩

theorem vm_dinv_setv {I : DI} {A : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv I A M N)
    (x : Fin NV) (hx : x ≠ I.kv) (w : BitVec W) : DInv I (A.setv x w) M N :=
  vm_dinv_congr h (by simp [hx.symm]) (fun _ _ => rfl)

theorem I1_arrs_disj : ∀ t ∈ I1.arrs, t ∉ I0.arrs := by decide
theorem I0_arrs_disj : ∀ t ∈ I0.arrs, t ∉ I1.arrs := by decide
theorem I0_arrs_lt : ∀ t ∈ I0.arrs, t.val < 8 := by decide
theorem I1_arrs_lt : ∀ t ∈ I1.arrs, t.val < 16 := by decide

theorem vm_dinv_other01 {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv I1 A M N)
    (hf : DFrame I0 A A') : DInv I1 A' M N :=
  vm_dinv_congr h (hf.1 _ (by decide) (by decide)) (fun t ht => hf.2.1 t (I1_arrs_disj t ht))

theorem vm_dinv_other10 {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv I0 A M N)
    (hf : DFrame I1 A A') : DInv I0 A' M N :=
  vm_dinv_congr h (hf.1 _ (by decide) (by decide)) (fun t ht => hf.2.1 t (I0_arrs_disj t ht))

theorem dinv_kv {I : DI} {A : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv I A M N) :
    A.v I.kv = BitVec.ofNat W (Nat.size N) := by
  obtain ⟨L, hL⟩ := h; exact hL.1

def InR (W : ℕ) (a : ℤ) : Prop := -2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1)

theorem toInt_ofInt_inR {a : ℤ} (hW : 1 ≤ W) (h : InR W a) : (BitVec.ofInt W a).toInt = a := by
  rw [BitVec.toInt_ofInt]
  obtain ⟨h1, h2⟩ := h
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem ofInt_inj_inR {a b : ℤ} (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b)
    (h : BitVec.ofInt W a = BitVec.ofInt W b) : a = b := by
  rw [← toInt_ofInt_inR hW ha, ← toInt_ofInt_inR hW hb, h]

theorem inR_toInt (x : BitVec W) : InR W x.toInt := ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

theorem vmem_upd0 (hW : 1 ≤ W) (M0 M1 : BitVec W → BitVec W) (a : ℤ) (ha : InR W a)
    (v : BitVec W) :
    VMem W (Function.update M0 (BitVec.ofInt W a) v) M1 =
      fun x => if x = a then v else VMem W M0 M1 x := by
  funext x
  unfold VMem
  by_cases hx : -2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1)
  · rw [if_pos hx, if_pos hx, Function.update_apply]
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [if_neg (fun e => hxa (ofInt_inj_inR hW hx ha e)), if_neg hxa]
  · rw [if_neg hx, if_neg hx]
    have : x ≠ a := fun e => hx (e ▸ ha)
    rw [if_neg this]

theorem vmem_inR (M0 M1 : BitVec W → BitVec W) (a : ℤ) (ha : InR W a) :
    VMem W M0 M1 a = M0 (BitVec.ofInt W a) := by
  unfold VMem; obtain ⟨h1, h2⟩ := ha; rw [if_pos ⟨h1, h2⟩]

theorem vmem_word (M0 M1 : BitVec W → BitVec W) (x : BitVec W) :
    VMem W M0 M1 x.toInt = M0 x := by
  rw [vmem_inR _ _ _ (inR_toInt x), BitVec.ofInt_toInt]

def Keep (A A' : St W) (S : List (Fin NV)) : Prop :=
  (∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → x ∉ S → A'.v x = A.v x) ∧
  (∀ t : Fin NA, 8 ≤ t.val → A'.a t = A.a t) ∧ A'.e = A.e

theorem vm_vget (key dst : Fin NV) (hkey : 23 ≤ key.val) (hdst : 30 ≤ dst.val)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h0 : DInv I0 A M0 N0) (h1 : DInv I1 A M1 N1) (hw : Win W (4 * N0 + 4)) :
    Runs O (vget key dst) A (cGet * (Nat.size N0 + 1) ^ 2 + 4) (fun A' =>
      DInv I0 A' M0 N0 ∧ DInv I1 A' M1 N1 ∧ A'.v dst = M0 (A.v key) ∧ Keep A A' [dst]) := by
  have hk0 : dKEY ≠ I0.kv := by decide
  have hk1 : dKEY ≠ I1.kv := by decide
  set A1 := A.setv dKEY (A.v key)
  have a0 : DInv I0 A1 M0 N0 := vm_dinv_setv h0 _ hk0 _
  have a1 : DInv I1 A1 M1 N1 := vm_dinv_setv h1 _ hk1 _
  obtain ⟨t2, A2, E2, ⟨b0, bv, bf, -, -⟩, ht2⟩ :=
    dget_specX_stub W O I0 I0_good A1 M0 N0 a0 hw
  have b1 : DInv I1 A2 M1 N1 := vm_dinv_other01 a1 bf
  have hdk0 : dst ≠ I0.kv := by intro e; rw [e] at hdst; revert hdst; decide
  have hdk1 : dst ≠ I1.kv := by intro e; rw [e] at hdst; revert hdst; decide
  refine ⟨2 + (t2 + (2 + 0)), A2.setv dst (A2.v dVAL),
    HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons E2 (HExec.seqs_cons (HExec.mov _ _ _)
      (HExec.seqs_nil _))),
    ⟨vm_dinv_setv b0 _ hdk0 _, vm_dinv_setv b1 _ hdk1 _, ?_, ?_, ?_, ?_⟩, by omega⟩
  · simp only [St.setv_v, if_pos rfl, bv, A1, dKEY]; simp
  · intro x hx hx0 hxs
    simp only [List.mem_singleton] at hxs
    simp only [St.setv_v, if_neg hxs]
    rw [bf.1 x hx hx0]
    simp only [A1, St.setv_v]
    rw [if_neg (by intro e; rw [e] at hx; revert hx; decide)]
  · intro t ht
    simp only [St.setv_a]
    rw [bf.2.1 t (fun hm => by have := I0_arrs_lt t hm; omega)]
    rfl
  · simp only [St.setv_e]; rw [bf.2.2.1]; rfl

theorem vm_vset (key val : Fin NV) (hkey : 23 ≤ key.val) (hval : 23 ≤ val.val)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h0 : DInv I0 A M0 N0) (h1 : DInv I1 A M1 N1) (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
    Runs O (vset key val) A (cGet * (Nat.size N0 + 1) ^ 2 + cIns * (isum N0' - isum N0) + 54)
      (fun A' => DInv I0 A' (Function.update M0 (A.v key) (A.v val)) N0' ∧ DInv I1 A' M1 N1 ∧
        Keep A A' []) := by
  have hk0 : dKEY ≠ I0.kv := by decide
  have hk1 : dKEY ≠ I1.kv := by decide
  have hi0 : dIN ≠ I0.kv := by decide
  have hi1 : dIN ≠ I1.kv := by decide
  set A1 := A.setv dKEY (A.v key)
  set A2 := A1.setv dIN (A1.v val)
  have a0 : DInv I0 A2 M0 N0 := vm_dinv_setv (vm_dinv_setv h0 _ hk0 _) _ hi0 _
  have a1 : DInv I1 A2 M1 N1 := vm_dinv_setv (vm_dinv_setv h1 _ hk1 _) _ hi1 _
  obtain ⟨N0', hN1, hN2, t3, A3, E3, ⟨b0, bf⟩, ht3⟩ :=
    dset_spec_stub W O I0 I0_good A2 M0 N0 a0 hw
  have hkv : A2.v dKEY = A.v key := by simp [A2, A1, dKEY, dIN]
  have hvk : val ≠ dKEY := by intro e; rw [e] at hval; revert hval; decide
  have hvv : A2.v dIN = A.v val := by simp [A2, A1, hvk]
  refine ⟨N0', hN1, hN2, 2 + (2 + (t3 + 0)), A3,
    HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons E3
      (HExec.seqs_nil _))),
    ⟨by rw [hkv, hvv] at b0; exact b0, vm_dinv_other01 a1 bf, ?_, ?_, ?_⟩, by omega⟩
  · intro x hx hx0 _
    rw [bf.1 x hx hx0]
    simp only [A2, A1, St.setv_v]
    rw [if_neg (by intro e; rw [e] at hx; revert hx; decide), if_neg (by intro e; rw [e] at hx; revert hx; decide)]
  · intro t ht
    rw [bf.2.1 t (fun hm => by have := I0_arrs_lt t hm; omega)]; rfl
  · rw [bf.2.2.1]; rfl

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem Keep.trans {A B C : St W} {S T : List (Fin NV)} (h1 : Keep A B S) (h2 : Keep B C T) :
    Keep A C (S ++ T) := by
  refine ⟨fun x hx hx0 hxs => ?_, fun t ht => by rw [h2.2.1 t ht, h1.2.1 t ht],
    by rw [h2.2.2, h1.2.2]⟩
  simp only [List.mem_append, not_or] at hxs
  rw [h2.1 x hx hx0 hxs.2, h1.1 x hx hx0 hxs.1]

theorem Keep.setv (A : St W) (x : Fin NV) (w : BitVec W) : Keep A (A.setv x w) [x] := by
  refine ⟨fun y _ _ hy => ?_, fun _ _ => rfl, rfl⟩
  simp only [List.mem_singleton] at hy; simp [hy]

theorem Keep.refl (A : St W) : Keep A A [] := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem vk_ne (x : Fin NV) (hx : 30 ≤ x.val) : x ≠ I0.kv ∧ x ≠ I1.kv := by
  constructor <;> (intro e; rw [e] at hx; revert hx; decide)

theorem VRel.dest {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1) :
    ∃ M0 M1 : BitVec W → BitVec W,
      DInv I0 A M0 N0 ∧ DInv I1 A M1 N1 ∧ (∀ a, mP a = VMem W M0 M1 a) := by
  obtain ⟨M0, M1, h0, h1, hm, -⟩ := h; exact ⟨M0, M1, h0, h1, hm⟩

theorem VRel.of_keep {A A' : St W} {mP mP' : ℤ → BitVec W} {pc pc' N0 N1 N0' N1' : ℕ}
    {L : List (Fin NV)} (h : VRel A mP pc N0 N1) (M0 M1 : BitVec W → BitVec W)
    (h0 : DInv I0 A' M0 N0') (h1 : DInv I1 A' M1 N1') (hm : ∀ a, mP' a = VMem W M0 M1 a)
    (hpc : A'.v vPC = BitVec.ofNat W pc') (hk : Keep A A' L)
    (hL : vRUN ∉ L ∧ vONE ∉ L ∧ vQB ∉ L) : VRel A' mP' pc' N0' N1' := by
  obtain ⟨-, -, -, -, -, -, hrun, hone, hqb, hz⟩ := h
  refine ⟨M0, M1, h0, h1, hm, hpc, ?_, ?_, ?_, ?_⟩
  · rw [hk.1 vRUN (by decide) (by decide) hL.1]; exact hrun
  · rw [hk.1 vONE (by decide) (by decide) hL.2.1]; exact hone
  · rw [hk.1 vQB (by decide) (by decide) hL.2.2]; exact hqb
  · intro j hj; rw [hk.1 vQB (by decide) (by decide) hL.2.2] at hj; rw [hk.2.2]; exact hz j hj

theorem VFrame.of_keep {A A' : St W} {L : List (Fin NV)} (hk : Keep A A' L)
    (hL : ∀ x ∈ L, x.val < 56) (hq : vQB ∉ L) : VFrame A A' := by
  refine ⟨fun x hx => hk.1 x (by omega) (vk_ne x (by omega)).1 (fun hm => by have := hL x hm; omega),
    fun t ht => hk.2.1 t (by omega), hk.2.2, hk.1 vQB (by decide) (by decide) hq⟩

theorem setc_keep (x : Fin NV) (hx : 30 ≤ x.val) (c : ℤ) {A : St W} {M0 M1 : BitVec W → BitVec W}
    {N0 N1 : ℕ} (h0 : DInv I0 A M0 N0) (h1 : DInv I1 A M1 N1) :
    Runs O (.setc x c) A (cC c) (fun A' => A' = A.setv x (BitVec.ofInt W c) ∧
      DInv I0 A' M0 N0 ∧ DInv I1 A' M1 N1 ∧ Keep A A' [x]) :=
  ⟨_, _, HExec.setc x c A, ⟨rfl, vm_dinv_setv h0 _ (vk_ne x hx).1 _,
    vm_dinv_setv h1 _ (vk_ne x hx).2 _, Keep.setv _ _ _⟩, le_rfl⟩

theorem pc_succ (pc : ℕ) : BitVec.ofNat W pc + 1 = BitVec.ofNat W (pc + 1) := by
  rw [show (1 : BitVec W) = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_add]

theorem vm_binop (a b c : ℤ) (op : HS) (f : BitVec W → BitVec W → BitVec W)
    (hop : ∀ A : St W, HExec O op A 1 [] (A.setv vX (f (A.v vX) (A.v vB))))
    (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b) (hc : InR W c)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA b, vget vA vX, .setc vA c, vget vA vB, op, .setc vA a, vset vA vX,
          .add vPC vPC vONE]) A
        (cC a + cC b + cC c + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = a then f (mP b) (mP c) else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) b h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vX (by decide) (by decide) a0 a1 hw4
  obtain ⟨t3, A3, E3, ⟨e3, c0, c1, k3⟩, ht3⟩ := setc_keep (O := O) vA (by decide) c b0 b1
  obtain ⟨t4, A4, E4, ⟨d0, d1, dx, k4⟩, ht4⟩ := vm_vget (O := O) vA vB (by decide) (by decide) c0 c1 hw4
  set A5 := A4.setv vX (f (A4.v vX) (A4.v vB)) with hA5
  have e0 : DInv I0 A5 M0 N0 := vm_dinv_setv d0 _ (by decide) _
  have f1' : DInv I1 A5 M1 N1 := vm_dinv_setv d1 _ (by decide) _
  obtain ⟨t6, A6, E6, ⟨e6, f0, f1, k6⟩, ht6⟩ := setc_keep (O := O) vA (by decide) a e0 f1'
  obtain ⟨N0', hN1, hN2, t7, A7, E7, ⟨g0, g1, k7⟩, ht7⟩ :=
    vm_vset (O := O) vA vX (by decide) (by decide) f0 f1 hw
  set A8 := A7.setv vPC (A7.v vPC + A7.v vONE) with hA8
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (t4 + (1 + (t6 + (t7 + (1 + 0))))))), A8,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_cons E4
      (HExec.seqs_cons (hop A4) (HExec.seqs_cons E6 (HExec.seqs_cons E7
        (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))))), ?_, ?_⟩
  · have k5 : Keep A4 A5 [vX] := Keep.setv _ _ _
    have k7a := ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7)
    have kall := k7a.trans (Keep.setv A7 vPC (A7.v vPC + A7.v vONE))
    have vX2 : A2.v vX = mP b := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ hb]
    have vX4 : A4.v vX = mP b := by
      rw [k4.1 vX (by decide) (by decide) (by decide), k3.1 vX (by decide) (by decide) (by decide), vX2]
    have vB4 : A4.v vB = mP c := by rw [dx, e3]; simp [hm, vmem_inR _ _ _ hc]
    have hpc : A8.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A7.v vPC = A.v vPC := k7a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A7.v vONE = A.v vONE := k7a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA8, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hA6 : A6.v vA = BitVec.ofInt W a := by rw [e6]; simp
    have hA6x : A6.v vX = f (mP b) (mP c) := by
      rw [e6]; simp [hA5, vX4, vB4, show vX ≠ vA by decide]
    rw [hA6, hA6x, vmem_upd0 hW _ _ _ ha]
    by_cases hx : x = a <;> simp [hx, hm]
  · omega

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vm_one (a : ℤ) (hW : 1 ≤ W) (ha : InR W a)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA a, .setc vX 1, vset vA vX, .add vPC vPC vONE]) A
        (cC a + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = a then 1 else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) a h0 h1
  obtain ⟨t2, A2, E2, ⟨e2, b0, b1, k2⟩, ht2⟩ := setc_keep (O := O) vX (by decide) 1 a0 a1
  obtain ⟨N0', hN1, hN2, t3, A3, E3, ⟨g0, g1, k3⟩, ht3⟩ :=
    vm_vset (O := O) vA vX (by decide) (by decide) b0 b1 hw
  set A4 := A3.setv vPC (A3.v vPC + A3.v vONE) with hA4
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (1 + 0))), A4,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3
      (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))), ?_, ?_⟩
  · have k3a := (k1.trans k2).trans k3
    have kall := k3a.trans (Keep.setv A3 vPC (A3.v vPC + A3.v vONE))
    have hpc : A4.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A3.v vPC = A.v vPC := k3a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A3.v vONE = A.v vONE := k3a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA4, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hA2 : A2.v vA = BitVec.ofInt W a := by
      rw [e2, e1]; simp [show vA ≠ vX by decide]
    have hA2x : A2.v vX = 1 := by rw [e2]; simp
    rw [hA2, hA2x, vmem_upd0 hW _ _ _ ha]
    by_cases hx : x = a <;> simp [hx, hm]
  · simp only [cC_1] at *; omega

theorem vm_load (a b : ℤ) (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA b, vget vA vB, vget vB vX, .setc vA a, vset vA vX,
          .add vPC vPC vONE]) A
        (cC a + cC b + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = a then mP (mP b).toInt else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) b h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vB (by decide) (by decide) a0 a1 hw4
  obtain ⟨t3, A3, E3, ⟨c0, c1, cx, k3⟩, ht3⟩ := vm_vget (O := O) vB vX (by decide) (by decide) b0 b1 hw4
  obtain ⟨t4, A4, E4, ⟨e4, d0, d1, k4⟩, ht4⟩ := setc_keep (O := O) vA (by decide) a c0 c1
  obtain ⟨N0', hN1, hN2, t5, A5, E5, ⟨g0, g1, k5⟩, ht5⟩ :=
    vm_vset (O := O) vA vX (by decide) (by decide) d0 d1 hw
  set A6 := A5.setv vPC (A5.v vPC + A5.v vONE) with hA6
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (t4 + (t5 + (1 + 0))))), A6,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_cons E4
      (HExec.seqs_cons E5 (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))), ?_, ?_⟩
  · have k5a := (((k1.trans k2).trans k3).trans k4).trans k5
    have kall := k5a.trans (Keep.setv A5 vPC (A5.v vPC + A5.v vONE))
    have hpc : A6.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A5.v vPC = A.v vPC := k5a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A5.v vONE = A.v vONE := k5a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA6, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hB2 : A2.v vB = mP b := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ hb]
    have hX3 : A3.v vX = mP (mP b).toInt := by rw [cx, hB2, hm ((mP b).toInt), vmem_word]
    have hA4 : A4.v vA = BitVec.ofInt W a := by rw [e4]; simp
    have hA4x : A4.v vX = mP (mP b).toInt := by rw [e4]; simp [hX3, show vX ≠ vA by decide]
    rw [hA4, hA4x, vmem_upd0 hW _ _ _ ha]
    by_cases hx : x = a <;> simp [hx, hm]
  · omega

theorem vm_store (a b : ℤ) (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA a, vget vA vB, .setc vA b, vget vA vX, vset vB vX,
          .add vPC vPC vONE]) A
        (cC a + cC b + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = (mP a).toInt then mP b else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) a h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vB (by decide) (by decide) a0 a1 hw4
  obtain ⟨t3, A3, E3, ⟨e3, c0, c1, k3⟩, ht3⟩ := setc_keep (O := O) vA (by decide) b b0 b1
  obtain ⟨t4, A4, E4, ⟨d0, d1, dx, k4⟩, ht4⟩ := vm_vget (O := O) vA vX (by decide) (by decide) c0 c1 hw4
  obtain ⟨N0', hN1, hN2, t5, A5, E5, ⟨g0, g1, k5⟩, ht5⟩ :=
    vm_vset (O := O) vB vX (by decide) (by decide) d0 d1 hw
  set A6 := A5.setv vPC (A5.v vPC + A5.v vONE) with hA6
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (t4 + (t5 + (1 + 0))))), A6,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_cons E4
      (HExec.seqs_cons E5 (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))), ?_, ?_⟩
  · have k5a := (((k1.trans k2).trans k3).trans k4).trans k5
    have kall := k5a.trans (Keep.setv A5 vPC (A5.v vPC + A5.v vONE))
    have hpc : A6.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A5.v vPC = A.v vPC := k5a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A5.v vONE = A.v vONE := k5a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA6, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hB2 : A2.v vB = mP a := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ ha]
    have hB4 : A4.v vB = mP a := by
      rw [k4.1 vB (by decide) (by decide) (by decide), k3.1 vB (by decide) (by decide) (by decide), hB2]
    have hX4 : A4.v vX = mP b := by rw [dx, e3]; simp [hm, vmem_inR _ _ _ hb]
    rw [hB4, hX4, show Function.update M0 (mP a) (mP b) =
      Function.update M0 (BitVec.ofInt W (mP a).toInt) (mP b) by simp, vmem_upd0 hW _ _ _ (inR_toInt _)]
    by_cases hx : x = (mP a).toInt <;> simp [hx, hm]
  · omega

theorem vm_bltz (a : ℤ) (target : ℕ) (hW : 1 ≤ W) (ha : InR W a)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    Runs O (seqs [.setc vA a, vget vA vX,
          .ite vX (.setc vPC (target : ℤ)) (.add vPC vPC vONE)]) A
        (cC a + cC (target : ℤ) + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + 100)
        (fun A' => VRel A' mP (if (mP a).toInt < 0 then target else pc + 1) N0 N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) a h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vX (by decide) (by decide) a0 a1 hw4
  have hX2 : A2.v vX = mP a := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ ha]
  have k2a := k1.trans k2
  have p2 : A2.v vPC = A.v vPC := k2a.1 vPC (by decide) (by decide) (by decide)
  have o2 : A2.v vONE = A.v vONE := k2a.1 vONE (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := id h
  by_cases hneg : (mP a).toInt < 0
  · set A3 := A2.setv vPC (BitVec.ofInt W (target : ℤ)) with hA3
    have kall := k2a.trans (Keep.setv A2 vPC (BitVec.ofInt W (target : ℤ)))
    refine ⟨t1 + (t2 + ((cC (target : ℤ) + 1) + 0)), A3,
      HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons
        (HExec.iteT _ _ _ _ _ _ _ (by rw [hX2]; exact hneg) (HExec.setc _ _ _))
        (HExec.seqs_nil _))), ⟨?_, VFrame.of_keep kall (by decide) (by decide)⟩, by omega⟩
    rw [if_pos hneg]
    refine VRel.of_keep h _ _ (vm_dinv_setv b0 _ (by decide) _) (vm_dinv_setv b1 _ (by decide) _)
      hm ?_ kall (by decide)
    simp [hA3]
  · set A3 := A2.setv vPC (A2.v vPC + A2.v vONE) with hA3
    have kall := k2a.trans (Keep.setv A2 vPC (A2.v vPC + A2.v vONE))
    refine ⟨t1 + (t2 + ((1 + 5) + 0)), A3,
      HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons
        (HExec.iteF _ _ _ _ _ _ _ (by rw [hX2]; exact hneg) (HExec.add _ _ _ _))
        (HExec.seqs_nil _))), ⟨?_, VFrame.of_keep kall (by decide) (by decide)⟩, by omega⟩
    rw [if_neg hneg]
    refine VRel.of_keep h _ _ (vm_dinv_setv b0 _ (by decide) _) (vm_dinv_setv b1 _ (by decide) _)
      hm ?_ kall (by decide)
    simp only [hA3, St.setv_v, if_pos rfl, p2, o2, hp, ho, pc_succ, if_true]

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem HExec.cast {s : HS} {A A' : St W} {t t' : ℕ} {tr tr' : List IntegerQuery}
    (h : HExec O s A t tr A') (ht : t = t') (htr : tr = tr') : HExec O s A t' tr' A' := by
  subst ht htr; exact h

def Same (A B : St W) : Prop := B.a = A.a ∧ B.e = A.e ∧ ∀ x, x ≠ vE → x ≠ vDIS → B.v x = A.v x

theorem Same.trans {A B C : St W} (h1 : Same A B) (h2 : Same B C) : Same A C :=
  ⟨by rw [h2.1, h1.1], by rw [h2.2.1, h1.2.1], fun x a b => by rw [h2.2.2 x a b, h1.2.2 x a b]⟩

theorem VRel.same {A B : St W} {m : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A m pc N0 N1)
    (hs : Same A B) : VRel B m pc N0 N1 := by
  obtain ⟨M0, M1, h0, h1, hm, hp, hr, ho, hq, hz⟩ := h
  have hv := hs.2.2
  refine ⟨M0, M1, vm_dinv_congr h0 (hv _ (by decide) (by decide)) (fun t _ => by rw [hs.1]),
    vm_dinv_congr h1 (hv _ (by decide) (by decide)) (fun t _ => by rw [hs.1]), hm,
    by rw [hv _ (by decide) (by decide)]; exact hp, by rw [hv _ (by decide) (by decide)]; exact hr,
    by rw [hv _ (by decide) (by decide)]; exact ho, by rw [hv _ (by decide) (by decide)]; exact hq, ?_⟩
  intro j hj; rw [hv vQB (by decide) (by decide)] at hj; rw [hs.2.1]; exact hz j hj

theorem VFrame.same {A B : St W} (hs : Same A B) : VFrame A B :=
  ⟨fun x hx => hs.2.2 x (fun e => by rw [e] at hx; revert hx; decide)
      (fun e => by rw [e] at hx; revert hx; decide),
    fun t _ => by rw [hs.1], hs.2.1, hs.2.2 _ (by decide) (by decide)⟩

theorem VFrame.trans {A B C : St W} (h1 : VFrame A B) (h2 : VFrame B C) : VFrame A C :=
  ⟨fun x hx => by rw [h2.1 x hx, h1.1 x hx], fun t ht => by rw [h2.2.1 t ht, h1.2.1 t ht],
    by rw [h2.2.2.1, h1.2.2.1], by rw [h2.2.2.2, h1.2.2.2]⟩

theorem toInt_ofNat_small (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := by
  rw [show BitVec.ofNat W k = BitVec.ofInt W (k : ℤ) by simp]
  exact toInt_ofInt_inR hW ⟨by have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
                               omega, by exact_mod_cast hk⟩

theorem toInt_m1 (hW : 1 ≤ W) : (BitVec.ofNat W 0 - 1 : BitVec W).toInt = -1 := by
  rw [show (BitVec.ofNat W 0 - 1 : BitVec W) = BitVec.ofInt W (-1) by
    rw [show (1 : BitVec W) = BitVec.ofInt W 1 by simp, show BitVec.ofNat W 0 = BitVec.ofInt W 0 by simp,
      sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]; rfl]
  exact toInt_ofInt_inR hW ⟨by
    have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
    omega, by have : (0 : ℤ) < 2 ^ (W - 1) := by positivity
              omega⟩

theorem chain_disp (hW : 1 ≤ W) : ∀ (L : List WordInstruction) (k : ℕ) (ins : WordInstruction),
    L[k]? = some ins → k < 2 ^ (W - 1) → ∀ A : St W, A.v vDIS = BitVec.ofNat W k → A.v vONE = 1 →
    ∃ B, Same A B ∧ ∀ t tr B', HExec O (block ins) B t tr B' →
      HExec O (chain L) A (t + 8 * k + 2) tr B'
  | [], k, ins, h, _, _, _, _ => by simp at h
  | i :: rest, 0, ins, h, _, A, hd, ho => by
    simp at h; subst h
    refine ⟨A.setv vE (A.v vDIS - A.v vONE), ⟨rfl, rfl, fun x hx _ => by simp [hx]⟩,
      fun t tr B' hB => ?_⟩
    have hneg : ((A.setv vE (A.v vDIS - A.v vONE)).v vE).toInt < 0 := by
      simp only [St.setv_v, if_true, hd, ho, toInt_m1 hW]; omega
    exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.sub _ _ _ _)
      (HExec.iteT _ _ _ _ _ _ _ hneg hB)).cast (by omega) (by simp)
  | i :: rest, k + 1, ins, h, hk, A, hd, ho => by
    simp only [List.getElem?_cons_succ] at h
    have hE : A.v vDIS - A.v vONE = BitVec.ofNat W k := by
      rw [hd, ho, ← pc_succ, add_sub_cancel_right]
    set A1 := A.setv vE (A.v vDIS - A.v vONE) with hA1
    set A2 := A1.setv vDIS (A1.v vE) with hA2
    obtain ⟨B, hs, hB⟩ := chain_disp hW rest k ins h (by omega) A2
      (by simp [hA2, hA1, hE]) (by simp [hA2, hA1, ho, show vONE ≠ vDIS by decide,
        show vONE ≠ vE by decide])
    refine ⟨B, Same.trans (B := A2) ⟨rfl, rfl, fun x a b => by simp [hA2, hA1, a, b]⟩ hs,
      fun t tr B' hb => ?_⟩
    have hnn : ¬ (A1.v vE).toInt < 0 := by
      simp only [hA1, St.setv_v, if_true, hE, toInt_ofNat_small hW (show k < 2 ^ (W - 1) by omega)]
      omega
    exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.sub _ _ _ _) (HExec.iteF _ _ _ _ _ _ _ hnn
      (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.mov _ _ _) (hB t tr B' hb)))).cast
      (by ring) (by simp)

def insC : WordInstruction → ℕ
  | .scalar (.one a) => cC a
  | .scalar (.add a b c) => cC a + cC b + cC c
  | .scalar (.sub a b c) => cC a + cC b + cC c
  | .scalar (.mul a b c) => cC a + cC b + cC c
  | .scalar (.load a b) => cC a + cC b
  | .scalar (.store a b) => cC a + cC b
  | .scalar (.bltz a t) => cC a + cC (t : ℤ)
  | .scalar .accept => cC 0
  | .scalar .reject => 0
  | .flow r s => cC r + cC s

def InsGood (W : ℕ) : WordInstruction → Prop
  | .scalar (.one a) => InR W a
  | .scalar (.add a b c) => InR W a ∧ InR W b ∧ InR W c
  | .scalar (.sub a b c) => InR W a ∧ InR W b ∧ InR W c
  | .scalar (.mul a b c) => InR W a ∧ InR W b ∧ InR W c
  | .scalar (.load a b) => InR W a ∧ InR W b
  | .scalar (.store a b) => InR W a ∧ InR W b
  | .scalar (.bltz a _) => InR W a
  | .scalar .accept => True
  | .scalar .reject => True
  | .flow r s => InR W r ∧ InR W s

theorem isum_mono {a b : ℕ} (h : a ≤ b) : isum a ≤ isum b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem vm_scalar (hW : 1 ≤ W) (i : Instr) (hg : InsGood W (.scalar i)) {pc pc' : ℕ}
    {m m' : ℤ → BitVec W} (hs : scalarNext i pc m = some (pc', m')) {A : St W} {N0 N1 : ℕ}
    (h : VRel A m pc N0 N1) (hw : Win W (4 * N0 + 8)) :
    ∃ N0' t A', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧ HExec O (block (.scalar i)) A t [] A' ∧
      VRel A' m' pc' N0' N1 ∧ VFrame A A' ∧
      t + cIns * isum N0 ≤ insC (.scalar i) + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + 100 +
        cIns * isum N0' := by
  cases i with
  | one a =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ := vm_one (O := O) a hW hg h hw
    have := isum_mono h1
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | add a b c =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ :=
      vm_binop (O := O) a b c (.add vX vX vB) (· + ·) (fun A => HExec.add _ _ _ A) hW hg.1 hg.2.1
        hg.2.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | sub a b c =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ :=
      vm_binop (O := O) a b c (.sub vX vX vB) (· - ·) (fun A => HExec.sub _ _ _ A) hW hg.1 hg.2.1
        hg.2.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | mul a b c =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ :=
      vm_binop (O := O) a b c (.mul vX vX vB) (· * ·) (fun A => HExec.mul _ _ _ A) hW hg.1 hg.2.1
        hg.2.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | load a b =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ := vm_load (O := O) a b hW hg.1 hg.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | store a b =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ := vm_store (O := O) a b hW hg.1 hg.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | bltz a target =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨t, A', E, ⟨hr, hf⟩, ht⟩ := vm_bltz (O := O) a target hW hg h hw
    refine ⟨N0, t, A', le_rfl, by omega, E, hr, hf, ?_⟩
    simp only [insC]; omega
  | accept => simp [scalarNext] at hs
  | reject => simp [scalarNext] at hs

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false
namespace ChenCapacityTerminals.Exact.HV
theorem flowBlock_spec_stub : FlowBlockSpec := flowBlock_spec
end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def KP (P : WordProgram) : ℕ := 8 * P.length + 200 + (P.map insC).sum

def VOut (A : St W) (m : ℤ → BitVec W) (N0 N1 : ℕ) : Prop :=
  ∃ M0 M1 : BitVec W → BitVec W,
    DInv I0 A M0 N0 ∧ DInv I1 A M1 N1 ∧ (∀ a, m a = VMem W M0 M1 a) ∧ A.v vONE = 1 ∧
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
  exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.mov _ _ _) (hB t tr B' hb)).cast rfl (by simp)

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
        E2).cast rfl (by simp), ho, (hfB.trans hf2).trans hf3, by omega, h2, h3, ?_⟩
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
        E2).cast rfl (by simp), ho, (hfB.trans hf2).trans hf3, by omega, by omega, h3, ?_⟩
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

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def wN    : Fin NV := 56
def wM    : Fin NV := 57
def wL    : Fin NV := 58
def wMODE : Fin NV := 59

def lI   : Fin NV := 23
def lS   : Fin NV := 24
def lC   : Fin NV := 25
def lONE : Fin NV := 26
def lT   : Fin NV := 27
def lU   : Fin NV := 30
def lV   : Fin NV := 31

def fP   : Fin NV := 32
def fT   : Fin NV := 33
def fH   : Fin NV := 34
def fC   : Fin NV := 35
def fXT  : Fin NV := 36
def fXH  : Fin NV := 37
def fSX  : Fin NV := 38
def fSY  : Fin NV := 39
def fK   : Fin NV := 40
def fONE : Fin NV := 41
def fD   : Fin NV := 42
def fV   : Fin NV := 43
def fB   : Fin NV := 44

def aX : Fin NA := 16
def aY : Fin NA := 17

def triFwd : List HS :=
  [ .eget dIN lI, .mov dKEY lI, dset I0, .add lI lI lONE,
    .eget dIN lI, .mov dKEY lI, dset I0, .add lI lI lONE,
    .eget dIN lI, .mov dKEY lI, dset I0, .add lI lI lONE ]

def triRev : List HS :=
  [ .add lT lI lONE, .eget dIN lT, .mov dKEY lI, dset I0,
    .eget dIN lI, .mov dKEY lT, dset I0,
    .add lT lT lONE, .eget dIN lT, .mov dKEY lT, dset I0, .add lI lT lONE ]

def loadIn (rev : Bool) : HS :=
  seqs [ .setc lONE 1, .setc lI 0,
    .eget dIN lI, .mov dKEY lI, dset I0, .add lI lI lONE,
    .eget dIN lI, .mov dKEY lI, dset I0, .add lI lI lONE,
    .mov dIN wMODE, .mov dKEY lI, dset I0, .add lI lI lONE,
    .setc lC 0, .sub lC lC wM,
    .loop lC (seqs ((if rev then triRev else triFwd) ++ [.add lC lC lONE])) ]

def extract (arr : Fin NA) : HS :=
  seqs [ .setc lONE 1, .setc lC 0, .sub lC lC wN, .mov lI wL, .setc lU 0,
    .loop lC (seqs [ .mov dKEY lI, dget I0, .aset arr lU dVAL, .add lI lI lONE,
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

variable {W : ℕ}

def srcIdx (rev : Bool) (i : ℕ) : ℕ :=
  if rev = true ∧ 3 ≤ i ∧ (i - 3) % 3 = 0 then i + 1
  else if rev = true ∧ 3 ≤ i ∧ (i - 3) % 3 = 1 then i - 1 else i

def loadWord (rev : Bool) (A : St W) (i : ℕ) : BitVec W :=
  if i = 2 then A.v wMODE else A.e (srcIdx rev i)

def LoadMap (rev : Bool) (A : St W) (L : ℕ) : BitVec W → BitVec W :=
  fun k => if 0 ≤ k.toInt ∧ k.toInt < L then loadWord rev A k.toInt.toNat else 0

def WFrame (A A' : St W) : Prop :=
  (∀ x : Fin NV, 32 ≤ x.val → A'.v x = A.v x) ∧ A'.v I1.kv = A.v I1.kv ∧
  (∀ t : Fin NA, 8 ≤ t.val → A'.a t = A.a t) ∧ A'.e = A.e

def XFrame (arr : Fin NA) (A A' : St W) : Prop :=
  (∀ x : Fin NV, 32 ≤ x.val → A'.v x = A.v x) ∧ A'.v I1.kv = A.v I1.kv ∧
  (∀ t : Fin NA, 8 ≤ t.val → t ≠ arr → A'.a t = A.a t) ∧ A'.e = A.e

def LoadSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (rev : Bool) (A : St W) (m : ℕ),
    DInv I0 A (fun _ => 0) 0 → A.v wM = BitVec.ofNat W m → Win W (8 * (3 + 3 * m) + 8) →
    ∃ N, N ≤ 3 + 3 * m ∧
      Runs O (loadIn rev) A
        ((3 + 3 * m) * (cGet * (Nat.size (3 + 3 * m) + 1) ^ 2 + 100) + cIns * isum N + 100)
        (fun A' => DInv I0 A' (LoadMap rev A (3 + 3 * m)) N ∧ WFrame A A')

def ExtractSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (arr : Fin NA), 16 ≤ arr.val →
    ∀ (A : St W) (M : BitVec W → BitVec W) (N n L : ℕ), DInv I0 A M N →
      A.v wN = BitVec.ofNat W n → A.v wL = BitVec.ofNat W L →
      Win W (4 * N + 4) → Win W n → L + n + 1 < 2 ^ (W - 1) →
      Runs O (extract arr) A (n * (cGet * (Nat.size N + 1) ^ 2 + 100) + 20)
        (fun A' => DInv I0 A' M N ∧ (∀ v < n, A'.a arr v = M (BitVec.ofNat W (L + v))) ∧
          XFrame arr A A')

def sumIn (as : List IntegerArc) (X : Finset ℕ) : ℕ :=
  (as.map fun e => if e.tail ∉ X ∧ e.head ∈ X then e.capacity else 0).sum

def sumOut (as : List IntegerArc) (Y : Finset ℕ) : ℕ :=
  (as.map fun e => if e.tail ∈ Y ∧ e.head ∉ Y then e.capacity else 0).sum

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

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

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
  DInv I0 A (LoadMap rev A0 k) N ∧ N ≤ k ∧ A.v lONE = 1 ∧ WFrame A0 A

theorem wl_WF_of {A0 A A' : St W} (h : WFrame A0 A)
    (hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → A'.v x = A.v x)
    (ha : ∀ t : Fin NA, t ∉ I0.arrs → A'.a t = A.a t) (he : A'.e = A.e) : WFrame A0 A' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx => by
      rw [hv x (by omega) (fun e => by rw [e] at hx; revert hx; decide)]; exact h1 x hx,
    by rw [hv _ (by decide) (by decide)]; exact h2,
    fun t ht => by rw [ha t (fun hm => by have := I0_arrs_lt t hm; omega)]; exact h3 t ht,
    by rw [he]; exact h4⟩

theorem wl_LS_setv {rev : Bool} {A0 A : St W} {k N : ℕ} (h : wl_LS rev A0 A k N) (x : Fin NV)
    (hx : x.val < 32) (h29 : x ≠ I1.kv) (h28 : x ≠ I0.kv) (h1 : x ≠ lONE) (w : BitVec W) :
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
    (hD : DInv I0 A (LoadMap rev A0 k) N) (hN : N ≤ k)
    (hkey : A.v dKEY = BitVec.ofNat W k) (hval : A.v dIN = loadWord rev A0 k)
    (hc : ∀ A' N', DInv I0 A' (LoadMap rev A0 (k + 1)) N' → N' ≤ k + 1 → DFrame I0 A A' →
      wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (dset I0 :: r)) A N (wl_G L + 50 + c2) P2 := by
  have hw : Win W (4 * N + 8) := by unfold Win at hwin ⊢; omega
  have HH := dset_spec_stub W O I0 I0_good A (LoadMap rev A0 k) N hD hw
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
      (∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → A'.v x = A.v x) → wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (.eget dIN p :: .mov dKEY q :: dset I0 :: r)) A N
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
    have hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → A'.v x = A.v x := by
      intro x hx hx0
      rw [hDF.1 x hx hx0]
      simp [(wl_small_ne x hx).1, (wl_small_ne x hx).2]
    refine hc A' N' ⟨hD', hN', by rw [hv lONE (by decide) (by decide)]; exact h1, ?_⟩ hv
    exact wl_WF_of hF hv (fun t ht => by rw [hDF.2.1 t ht]; rfl) (by rw [hDF.2.2.1]; rfl)

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wl_srcRev (i : ℕ) (hi : 3 ≤ i) (h : (i - 3) % 3 = 0) :
    srcIdx true i = i + 1 ∧ srcIdx true (i + 1) = i ∧ srcIdx true (i + 1 + 1) = i + 1 + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [srcIdx, true_and] <;> split_ifs <;> omega

theorem wl_loadWord_ne {rev : Bool} {A0 : St W} {k : ℕ} (hk : k ≠ 2) :
    loadWord rev A0 k = A0.e (srcIdx rev k) := by simp [loadWord, hk]

theorem wl_fwd1 {rev : Bool} {A0 A : St W} {k N L c2 : ℕ} {r : List HS}
    {P2 : St W → ℕ → Prop} (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hk : k < L)
    (hk2 : k ≠ 2) (hsi : srcIdx rev k = k)
    (hLS : wl_LS rev A0 A k N) (hI : A.v lI = BitVec.ofNat W k)
    (hc : ∀ A' N', wl_LS rev A0 A' (k + 1) N' → A'.v lI = BitVec.ofNat W (k + 1) →
      A'.v lC = A.v lC → wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (.eget dIN lI :: .mov dKEY lI :: dset I0 :: .add lI lI lONE :: r)) A N
      (1 + (2 + (wl_G L + 50 + (1 + c2)))) P2 := by
  refine wl_store_e lI lI (by decide) (by decide) hW1 hwin hk hk hLS hI hI ?_ ?_
  · rw [wl_loadWord_ne hk2, hsi]
  · intro A1 N1 hLS1 hv
    refine wl_RP.step (HExec.add _ _ _ _)
      (hc _ _ (wl_LS_setv hLS1 lI (by decide) (by decide) (by decide) (by decide) _) ?_ ?_)
    · rw [St.setv_v, if_pos rfl, hv lI (by decide) (by decide), hI, hLS1.2.2.1, wl_ofNat_succ]
    · simp [show lC ≠ lI by decide, hv lC (by decide) (by decide)]

theorem wl_fwdV {rev : Bool} {A0 A : St W} {N L c2 : ℕ} {r : List HS}
    {P2 : St W → ℕ → Prop} (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hL : 3 ≤ L)
    (hLS : wl_LS rev A0 A 2 N) (hI : A.v lI = BitVec.ofNat W 2)
    (hc : ∀ A' N', wl_LS rev A0 A' 3 N' → A'.v lI = BitVec.ofNat W 3 →
      wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (.mov dIN wMODE :: .mov dKEY lI :: dset I0 :: .add lI lI lONE :: r)) A N
      (2 + (2 + (wl_G L + 50 + (1 + c2)))) P2 := by
  obtain ⟨hD, hN, h1, hF⟩ := hLS
  refine wl_RP.step (HExec.mov dIN wMODE A) (wl_RP.step (HExec.mov dKEY lI _) ?_)
  refine wl_dset (k := 2) hW1 hwin (by omega)
    (vm_dinv_setv (vm_dinv_setv hD _ (by decide) _) _ (by decide) _) hN ?_ ?_ ?_
  · simp [show lI ≠ dIN by decide, hI]
  · simp [show dIN ≠ dKEY by decide, loadWord, hF.1 wMODE (by decide)]
  · intro A' N' hD' hN' hDF
    have hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → A'.v x = A.v x := by
      intro x hx hx0; rw [hDF.1 x hx hx0]
      simp [(wl_small_ne x hx).1, (wl_small_ne x hx).2]
    have hLS' : wl_LS rev A0 A' 3 N' :=
      ⟨hD', hN', by rw [hv lONE (by decide) (by decide)]; exact h1,
        wl_WF_of hF hv (fun t ht => by rw [hDF.2.1 t ht]; rfl) (by rw [hDF.2.2.1]; rfl)⟩
    refine wl_RP.step (HExec.add _ _ _ _)
      (hc _ _ (wl_LS_setv hLS' lI (by decide) (by decide) (by decide) (by decide) _) ?_)
    rw [St.setv_v, if_pos rfl, hv lI (by decide) (by decide), hI, hLS'.2.2.1, wl_ofNat_succ]

theorem wl_rev3 {A0 A : St W} {i N L c2 : ℕ} {r : List HS} {P2 : St W → ℕ → Prop}
    (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hi3 : 3 ≤ i) (him : (i - 3) % 3 = 0)
    (hiL : i + 3 ≤ L) (hLS : wl_LS true A0 A i N) (hI : A.v lI = BitVec.ofNat W i)
    (hc : ∀ A' N', wl_LS true A0 A' (i + 3) N' → A'.v lI = BitVec.ofNat W (i + 3) →
      A'.v lC = A.v lC → wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (triRev ++ r)) A N
      (1 + (1 + (2 + (wl_G L + 50 + (1 + (2 + (wl_G L + 50 + (1 + (1 + (2 + (wl_G L + 50 + (1 + c2)))))))))))) P2 := by
  simp only [triRev, List.cons_append, List.nil_append]
  obtain ⟨s1, s2, s3⟩ := wl_srcRev i hi3 him
  have one := hLS.2.2.1
  refine wl_RP.step (HExec.add lT lI lONE A) ?_
  have hLS1 := wl_LS_setv hLS lT (by decide) (by decide) (by decide) (by decide) (A.v lI + A.v lONE)
  have hT1 : (A.setv lT (A.v lI + A.v lONE)).v lT = BitVec.ofNat W (i + 1) := by
    rw [St.setv_v, if_pos rfl, hI, one, wl_ofNat_succ]
  have hI1 : (A.setv lT (A.v lI + A.v lONE)).v lI = BitVec.ofNat W i := by
    simp [show lI ≠ lT by decide, hI]
  have hC1 : (A.setv lT (A.v lI + A.v lONE)).v lC = A.v lC := by simp [show lC ≠ lT by decide]
  refine wl_store_e lT lI (by decide) (by decide) hW1 hwin (by omega) (by omega) hLS1 hT1 hI1
    (by rw [wl_loadWord_ne (by omega), s1]) ?_
  intro A2 N2 hLS2 hv2
  refine wl_store_e (src := i) lI lT (by decide) (by decide) hW1 hwin (by omega) (by omega) hLS2
    (by rw [hv2 lI (by decide) (by decide), hI1]) (by rw [hv2 lT (by decide) (by decide), hT1])
    (by rw [wl_loadWord_ne (by omega), s2]) ?_
  intro A3 N3 hLS3 hv3
  refine wl_RP.step (HExec.add lT lT lONE A3) ?_
  have hLS4 := wl_LS_setv hLS3 lT (by decide) (by decide) (by decide) (by decide)
    (A3.v lT + A3.v lONE)
  have hT4 : (A3.setv lT (A3.v lT + A3.v lONE)).v lT = BitVec.ofNat W (i + 1 + 1) := by
    rw [St.setv_v, if_pos rfl, hv3 lT (by decide) (by decide), hv2 lT (by decide) (by decide), hT1,
      hLS3.2.2.1, wl_ofNat_succ]
  refine wl_store_e (src := i + 1 + 1) lT lT (by decide) (by decide) hW1 hwin (by omega)
    (by omega) hLS4 hT4 hT4 (by rw [wl_loadWord_ne (by omega), s3]) ?_
  intro A5 N5 hLS5 hv5
  refine wl_RP.step (HExec.add lI lT lONE A5)
    (hc _ _ (wl_LS_setv hLS5 lI (by decide) (by decide) (by decide) (by decide) _) ?_ ?_)
  · rw [St.setv_v, if_pos rfl, hv5 lT (by decide) (by decide), hT4, hLS5.2.2.1, wl_ofNat_succ]
  · simp [show lC ≠ lI by decide, hv5 lC (by decide) (by decide), show lC ≠ lT by decide,
      hv3 lC (by decide) (by decide), hv2 lC (by decide) (by decide), hC1]

def wl_Inv (rev : Bool) (A0 : St W) (m : ℕ) (j : ℕ) (A : St W) (N : ℕ) : Prop :=
  wl_LS rev A0 A (3 + 3 * j) N ∧ A.v lI = BitVec.ofNat W (3 + 3 * j) ∧
    (A.v lC).toInt = (j : ℤ) - m

theorem wl_Inv_next {rev : Bool} {A0 A : St W} {m j N : ℕ} (hW1 : 1 ≤ W) (hj : j < m)
    (hLS : wl_LS rev A0 A (3 + 3 * j + 1 + 1 + 1) N)
    (hI : A.v lI = BitVec.ofNat W (3 + 3 * j + 1 + 1 + 1)) (hC : (A.v lC).toInt = (j : ℤ) - m) :
    wl_Inv rev A0 m (j + 1) (A.setv lC (A.v lC + A.v lONE)) N := by
  have e : 3 + 3 * (j + 1) = 3 + 3 * j + 1 + 1 + 1 := by ring
  unfold wl_Inv; rw [e]
  refine ⟨wl_LS_setv hLS lC (by decide) (by decide) (by decide) (by decide) _,
    by simp [show lI ≠ lC by decide, hI], ?_⟩
  rw [St.setv_v, if_pos rfl, hLS.2.2.1, wl_toInt_succ hW1 hC (by omega)]; push_cast; ring

theorem wl_body (rev : Bool) (A0 : St W) (m L : ℕ) (hL : L = 3 + 3 * m) (hW1 : 1 ≤ W)
    (hwin : Win W (8 * L + 8)) (j : ℕ) (hj : j < m) (A : St W) (N : ℕ)
    (h : wl_Inv rev A0 m j A N) :
    wl_RP O (seqs ((if rev then triRev else triFwd) ++ [.add lC lC lONE])) A N
      (3 * wl_G L + 200) (wl_Inv rev A0 m (j + 1)) := by
  obtain ⟨hLS, hI, hC⟩ := h
  cases rev
  · rw [if_neg (by decide)]
    simp only [triFwd, List.cons_append, List.nil_append]
    refine wl_RP.le (c := 1 + (2 + (wl_G L + 50 + (1 + (1 + (2 + (wl_G L + 50 + (1 + (1 + (2 +
      (wl_G L + 50 + (1 + (1 + 0))))))))))))) ?_ (by omega)
    have hs : ∀ k, srcIdx false k = k := fun k => by simp [srcIdx]
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (hs _) hLS hI (fun A1 N1 h1 hI1 hC1 => ?_)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (hs _) h1 hI1 (fun A2 N2 h2 hI2 hC2 => ?_)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (hs _) h2 hI2 (fun A3 N3 h3 hI3 hC3 => ?_)
    exact wl_RP.step (HExec.add _ _ _ _) (wl_RP.nil (wl_Inv_next hW1 hj h3 hI3
      (by rw [hC3, hC2, hC1, hC])))
  · rw [if_pos rfl]
    refine wl_RP.le (wl_rev3 (r := [.add lC lC lONE]) (c2 := 1 + 0) hW1 hwin (by omega)
      (by omega) (by omega) hLS hI (fun A3 N3 h3 hI3 hC3 => ?_)) (by omega)
    exact wl_RP.step (HExec.add _ _ _ _) (wl_RP.nil (wl_Inv_next hW1 hj h3 hI3
      (by rw [hC3, hC])))

theorem loadIn_spec : LoadSpec := by
  intro W O rev A m hD hM hwin
  have hW1 := wl_W1 hwin
  set L := 3 + 3 * m with hL
  have hmW : m < 2 ^ (W - 1) := by unfold Win at hwin; omega
  suffices H : ∃ c, c ≤ L * (cGet * (Nat.size L + 1) ^ 2 + 100) + 100 ∧
      wl_RP O (loadIn rev) A 0 c (fun A' N' => wl_LS rev A A' L N') by
    obtain ⟨c, hc, t, A', N', E, hLS, ht⟩ := H
    refine ⟨N', hLS.2.1, t, A', E, ⟨hLS.1, hLS.2.2.2⟩, ?_⟩
    have : isum 0 = 0 := by simp [isum]
    rw [this] at ht; omega
  refine ⟨cC 1 + (cC 0 + (1 + (2 + (wl_G L + 50 + (1 + (1 + (2 + (wl_G L + 50 + (1 + (2 + (2 + (wl_G L + 50 + (1 + (cC 0 + (1 + ((m * (3 * wl_G L + 200 + 5) + 5) + 0)))))))))))))))), ?le, ?main⟩
  case main =>
    unfold loadIn
    refine wl_RP.step (HExec.setc lONE 1 A) ?_
    have LS0 : wl_LS rev A (A.setv lONE (BitVec.ofInt W 1)) 0 0 := by
      refine ⟨?_, le_rfl, by simp, ?_⟩
      · rw [wl_loadmap_zero]; exact vm_dinv_setv hD _ (by decide) _
      · exact ⟨fun x hx => by
          simp [show x ≠ lONE from fun e => by rw [e] at hx; revert hx; decide],
          by simp [show I1.kv ≠ lONE by decide], fun _ _ => rfl, rfl⟩
    refine wl_RP.step (HExec.setc lI 0 _) ?_
    have LS0' := wl_LS_setv LS0 lI (by decide) (by decide) (by decide) (by decide)
      (BitVec.ofInt W 0)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (by simp [srcIdx]) LS0' (by simp)
      (fun A3 N3 h3 hI3 _ => ?_)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (by simp [srcIdx]) h3 hI3
      (fun A4 N4 h4 hI4 _ => ?_)
    refine wl_fwdV hW1 hwin (by omega) h4 hI4 (fun A5 N5 h5 hI5 => ?_)
    refine wl_RP.step (HExec.setc lC 0 A5) ?_
    refine wl_RP.step (HExec.sub lC lC wM _) ?_
    have hInv0 : wl_Inv rev A m 0 (((A5.setv lC (BitVec.ofInt W 0))).setv lC
        ((A5.setv lC (BitVec.ofInt W 0)).v lC - (A5.setv lC (BitVec.ofInt W 0)).v wM)) N5 := by
      unfold wl_Inv; simp only [Nat.mul_zero, Nat.add_zero]
      have hS := wl_LS_setv h5 lC (by decide) (by decide) (by decide) (by decide)
        (BitVec.ofInt W 0)
      refine ⟨wl_LS_setv hS lC (by decide) (by decide) (by decide) (by decide) _,
        by simp [show lI ≠ lC by decide, hI5], ?_⟩
      have hw : A5.v wM = BitVec.ofNat W m := by rw [h5.2.2.2.1 wM (by decide), hM]
      simp only [St.setv_v, if_true, show wM ≠ lC by decide, if_false, hw]
      rw [wl_neg_toInt hW1 hmW]; push_cast; ring
    refine wl_RP.cons (wl_loop (O := O) lC _ m (3 * wl_G L + 200) (wl_Inv rev A m)
      (fun k A N _ h => h.2.2) (fun k hk B N h => wl_body rev A m L hL hW1 hwin k hk B N h)
      _ N5 hInv0) (fun A8 N8 h8 => wl_RP.nil h8.1)
  case le =>
    simp only [cC_0, cC_1, wl_G]
    have e1 : L * (cGet * (Nat.size L + 1) ^ 2 + 100) =
        3 * (cGet * (Nat.size L + 1) ^ 2) + 300 + 3 * (m * (cGet * (Nat.size L + 1) ^ 2)) +
          300 * m := by rw [hL]; ring
    have e2 : m * (3 * (cGet * (Nat.size L + 1) ^ 2) + 200 + 5) =
        3 * (m * (cGet * (Nat.size L + 1) ^ 2)) + 205 * m := by ring
    rw [e1, e2]
    generalize m * (cGet * (Nat.size L + 1) ^ 2) = X
    generalize cGet * (Nat.size L + 1) ^ 2 = G
    omega

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wx_dinv_congr {I : DI} {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ}
    (h : DInv I A M N) (hk : A'.v I.kv = A.v I.kv) (ha : ∀ t ∈ I.arrs, A'.a t = A.a t) :
    DInv I A' M N := by
  obtain ⟨L, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have eoc := ha I.oc (by simp [DI.arrs])
  have epw := ha I.pw (by simp [DI.arrs])
  have elk := ha I.lk (by simp [DI.arrs])
  have elv := ha I.lv (by simp [DI.arrs])
  exact ⟨L, by rw [hk]; exact h1, fun i => by rw [eoc]; exact h2 i,
    fun i hi => by rw [epw]; exact h3 i hi, h4, h5,
    fun i j hj => by rw [elk, elv]; exact h6 i j hj, h7, h8, h9⟩

theorem wx_I0_lt : ∀ t ∈ I0.arrs, t.val < 8 := by decide

theorem wx_W {n : ℕ} (hw : Win W n) : 1 ≤ W := by
  rcases Nat.eq_zero_or_pos W with h | h
  · exfalso; unfold Win at hw
    have : 2 ^ (W - 1) = 1 := by subst h; rfl
    omega
  · exact h

theorem wx_win_lt {n : ℕ} (hw : Win W n) : n < 2 ^ (W - 1) := by unfold Win at hw; omega

theorem wx_win_mono {a b : ℕ} (h : a ≤ b) (hw : Win W b) : Win W a := by unfold Win at *; omega

theorem wx_toInt_ofInt (hW : 1 ≤ W) {a : ℤ} (h1 : -2 ^ (W - 1) ≤ a) (h2 : a < 2 ^ (W - 1)) :
    (BitVec.ofInt W a).toInt = a := by
  rw [BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem wx_toInt_ofNat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := by
  rw [← BitVec.ofInt_natCast]
  have h1 : (k : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hk
  have h2 : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
  exact wx_toInt_ofInt hW (by omega) h1

theorem wx_nat_ofNat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt.toNat = k := by
  rw [wx_toInt_ofNat hW hk]; simp

theorem wx_ofInt_succ (z : ℤ) : BitVec.ofInt W z + 1 = BitVec.ofInt W (z + 1) := by
  rw [show (1 : BitVec W) = BitVec.ofInt W 1 by simp, ← BitVec.ofInt_add]

theorem wx_ofNat_succ (k : ℕ) : BitVec.ofNat W k + 1 = BitVec.ofNat W (k + 1) := by
  rw [show (1 : BitVec W) = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_add]

theorem wx_cnt0 (n : ℕ) :
    BitVec.ofInt W 0 - BitVec.ofNat W n = BitVec.ofInt W (((0 : ℕ) : ℤ) - n) := by
  rw [← BitVec.ofInt_natCast, sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  congr 1 <;> push_cast <;> ring

theorem wx_cnt_step (k n : ℕ) :
    BitVec.ofInt W ((k : ℤ) - n) + 1 = BitVec.ofInt W (((k + 1 : ℕ) : ℤ) - n) := by
  rw [wx_ofInt_succ]; congr 1 <;> push_cast <;> ring

theorem wx_cnt_toInt (hW : 1 ≤ W) {k n : ℕ} (hk : k ≤ n) (hn : n < 2 ^ (W - 1)) :
    (BitVec.ofInt W ((k : ℤ) - n)).toInt = (k : ℤ) - n := by
  have : (n : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hn
  have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
  exact wx_toInt_ofInt hW (by omega) (by omega)

def wx_RInv (A : St W) (n L : ℕ) (k : ℕ) (B : St W) : Prop :=
  B.v fK = BitVec.ofInt W ((k : ℤ) - n) ∧ B.v fP = BitVec.ofNat W (L + k) ∧
  B.v fV = BitVec.ofNat W k ∧ B.v fONE = 1 ∧ B.a = A.a ∧
  ∀ j : ℕ, B.e j = if L ≤ j ∧ j < L + k then A.a aX (j - L) else A.e j

theorem finishR_spec : FinishRSpec := by
  intro W O A n L hn hL hwn hLn
  have hW := wx_W hwn
  have hnlt := wx_win_lt hwn
  set A5 := ((((A.setv fONE (BitVec.ofInt W 1)).setv fP
    ((A.setv fONE (BitVec.ofInt W 1)).v wL)).setv fV (BitVec.ofInt W 0)).setv fK
    (BitVec.ofInt W 0)) with hA5
  set A6 := A5.setv fK (A5.v fK - A5.v wN) with hA6
  have h0 : wx_RInv A n L 0 A6 := by
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]
      rw [hn, wx_cnt0]
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]
      exact hL
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]; simp
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]; simp
    · intro j; simp [hA6, hA5] <;> omega
  obtain ⟨tl, A', El, hI, htl⟩ := hloop_count' (O := O) fK
    (seqs [ .aget fXT aX fV, .eset fP fXT, .add fP fP fONE, .add fV fV fONE, .add fK fK fONE ])
    n (cA aX + 4) (wx_RInv A n L)
    (fun k B hk hB => by rw [hB.1]; exact wx_cnt_toInt hW hk hnlt)
    (fun k hk B hB => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
      have hv0 : 0 ≤ (B.v fV).toInt := by rw [b3, wx_toInt_ofNat hW (by omega)]; omega
      have hvw : Win W (B.nat fV) := by
        unfold St.nat; rw [b3, wx_nat_ofNat hW (by omega)]; exact wx_win_mono hk.le hwn
      set B1 := B.setv fXT (B.a aX (B.nat fV)) with hB1
      have hp0 : 0 ≤ (B1.v fP).toInt := by
        simp only [hB1, St.setv_v, show fP ≠ fXT by decide, if_false]
        rw [b2, wx_toInt_ofNat hW (by omega)]; omega
      set B2 := B1.sete (B1.nat fP) (B1.v fXT) with hB2
      refine ⟨_, _, HExec.seqs_cons (HExec.aget _ _ _ B hv0 hvw) (HExec.seqs_cons
        (HExec.eset _ _ B1 hp0) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_cons
          (HExec.add _ _ _ _) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _))))), ?_,
        by omega⟩
      have nP : B1.nat fP = L + k := by
        unfold St.nat; simp only [hB1, St.setv_v, show fP ≠ fXT by decide, if_false]
        rw [b2, wx_nat_ofNat hW (by omega)]
      have nV : B.nat fV = k := by unfold St.nat; rw [b3, wx_nat_ofNat hW (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        rw [b1, b4, wx_cnt_step]
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        rw [b2, b4, wx_ofNat_succ]; rfl
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        rw [b3, b4, wx_ofNat_succ]
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        exact b4
      · simp [hB2, hB1, b5]
      · intro j
        have hx : B1.v fXT = A.a aX k := by simp [hB1, nV, b5]
        simp only [St.setv_e, St.sete_e]
        rw [nP, hx, show B1.e j = B.e j from rfl, b6]
        by_cases hj : j = L + k
        · subst hj; simp
        · rw [if_neg hj]
          by_cases h1 : L ≤ j ∧ j < L + k
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)])
    A6 h0
  refine ⟨_, A', HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.mov _ _ _)
    (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.setc _ _ _)
      (HExec.seqs_cons (HExec.sub _ _ _ _) (HExec.seqs_cons El (HExec.seqs_nil _)))))), ?_, ?_⟩
  · intro j; rw [hI.2.2.2.2.2 j]
  · have := cA_le aX
    rw [cC_1, cC_0]
    have h2 := Nat.mul_le_mul_left n (show cA aX + 4 + 5 ≤ 100 by omega)
    omega

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wx_xf_refl (arr : Fin NA) (A : St W) : XFrame arr A A :=
  ⟨fun _ _ => rfl, rfl, fun _ _ _ => rfl, rfl⟩

theorem wx_xf_trans {arr : Fin NA} {A B C : St W} (h1 : XFrame arr A B) (h2 : XFrame arr B C) :
    XFrame arr A C :=
  ⟨fun x hx => by rw [h2.1 x hx, h1.1 x hx], by rw [h2.2.1, h1.2.1],
    fun t ht hta => by rw [h2.2.2.1 t ht hta, h1.2.2.1 t ht hta], by rw [h2.2.2.2, h1.2.2.2]⟩

theorem wx_xf_setv (arr : Fin NA) (A : St W) (y : Fin NV) (w : BitVec W) (hy : y.val < 32)
    (hk : y ≠ I1.kv) : XFrame arr A (A.setv y w) := by
  refine ⟨fun x hx => ?_, ?_, fun _ _ _ => rfl, rfl⟩
  · have : x ≠ y := fun e => by subst e; omega
    simp [this]
  · simp [Ne.symm hk]

theorem wx_xf_seta (arr : Fin NA) (A : St W) (k : ℕ) (w : BitVec W) :
    XFrame arr A (A.seta arr k w) := by
  refine ⟨fun _ _ => rfl, rfl, fun t _ hta => ?_, rfl⟩
  funext l; simp [hta]

theorem wx_xf_dframe (arr : Fin NA) {A B : St W} (h : DFrame I0 A B) : XFrame arr A B := by
  refine ⟨fun x hx => h.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide),
    h.1 _ (by decide) (by decide), fun t ht _ => h.2.1 t (fun hm => ?_), h.2.2.1⟩
  have := wx_I0_lt t hm; omega

def wx_XInv (arr : Fin NA) (A : St W) (M : BitVec W → BitVec W) (N n L : ℕ) (k : ℕ)
    (B : St W) : Prop :=
  DInv I0 B M N ∧ B.v lC = BitVec.ofInt W ((k : ℤ) - n) ∧ B.v lI = BitVec.ofNat W (L + k) ∧
  B.v lU = BitVec.ofNat W k ∧ B.v lONE = 1 ∧
  (∀ v < k, B.a arr v = M (BitVec.ofNat W (L + v))) ∧ XFrame arr A B

theorem extract_spec : ExtractSpec := by
  intro W O arr harr A M N n L hD hn hL hw4 hwn hLn
  have hW := wx_W hwn
  have hnlt := wx_win_lt hwn
  have harr0 : arr ∉ I0.arrs := fun hm => by have := wx_I0_lt arr hm; omega
  set A2 := (A.setv lONE (BitVec.ofInt W 1)).setv lC (BitVec.ofInt W 0) with hA2
  set A3 := A2.setv lC (A2.v lC - A2.v wN) with hA3
  set A4 := A3.setv lI (A3.v wL) with hA4
  set A5 := A4.setv lU (BitVec.ofInt W 0) with hA5
  have h0 : wx_XInv arr A M N n L 0 A5 := by
    refine ⟨wx_dinv_congr hD ?_ (fun _ _ => rfl), ?_, ?_, ?_, ?_, fun v hv => absurd hv (by omega), ?_⟩
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      rw [hn, wx_cnt0]
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      rw [hL]; rfl
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      simp
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      simp
    · exact wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans
        (wx_xf_setv arr _ lONE _ (by decide) (by decide)) (wx_xf_setv arr _ lC _ (by decide) (by decide)))
        (wx_xf_setv arr _ lC _ (by decide) (by decide))) (wx_xf_setv arr _ lI _ (by decide) (by decide)))
        (wx_xf_setv arr _ lU _ (by decide) (by decide))
  obtain ⟨tl, A', El, hI, htl⟩ := hloop_count' (O := O) lC
    (seqs [ .mov dKEY lI, dget I0, .aset arr lU dVAL, .add lI lI lONE,
      .add lU lU lONE, .add lC lC lONE ])
    n (cGet * (Nat.size N + 1) ^ 2 + 35) (wx_XInv arr A M N n L)
    (fun k B hk hB => by rw [hB.2.1]; exact wx_cnt_toInt hW hk hnlt)
    (fun k hk B hB => by
      obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := hB
      set B1 := B.setv dKEY (B.v lI) with hB1
      have d1 : DInv I0 B1 M N := wx_dinv_congr b0 (by simp (config := { decide := true }) [hB1])
        (fun _ _ => rfl)
      obtain ⟨t2, B2, E2, ⟨d2, hval, hfr⟩, ht2⟩ := dget_spec W O I0 I0_good B1 M N d1 hw4
      have kp : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → x ≠ dKEY → B2.v x = B.v x := by
        intro x hx hx0 hxk; rw [hfr.1 x hx hx0]; simp [hB1, hxk]
      have u2 : B2.v lU = BitVec.ofNat W k := by rw [kp lU (by decide) (by decide) (by decide), b3]
      have hu0 : 0 ≤ (B2.v lU).toInt := by rw [u2, wx_toInt_ofNat hW (by omega)]; omega
      have nU : B2.nat lU = k := by unfold St.nat; rw [u2, wx_nat_ofNat hW (by omega)]
      have huw : Win W (B2.nat lU) := by rw [nU]; exact wx_win_mono hk.le hwn
      set B3 := B2.seta arr (B2.nat lU) (B2.v dVAL) with hB3
      refine ⟨_, _, HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons E2 (HExec.seqs_cons
        (HExec.aset _ _ _ B2 hu0 huw) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_cons
          (HExec.add _ _ _ _) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))), ?_,
        by have := cA_le arr; omega⟩
      have i2 : B2.v lI = BitVec.ofNat W (L + k) := by rw [kp lI (by decide) (by decide) (by decide), b2]
      have o2 : B2.v lONE = 1 := by rw [kp lONE (by decide) (by decide) (by decide), b4]
      have c2 : B2.v lC = BitVec.ofInt W ((k : ℤ) - n) := by
        rw [kp lC (by decide) (by decide) (by decide), b1]
      have v2 : B2.v dVAL = M (BitVec.ofNat W (L + k)) := by rw [hval]; simp [hB1, b2]
      have a2 : ∀ v, B2.a arr v = B.a arr v := fun v => by rw [hfr.2.1 arr harr0]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine wx_dinv_congr d2 ?_ ?_
        · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        · intro t ht
          have : t ≠ arr := fun e => harr0 (e ▸ ht)
          funext l; simp [this]
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        rw [c2, o2, wx_cnt_step]
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        rw [i2, o2, wx_ofNat_succ]; rfl
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        rw [u2, o2, wx_ofNat_succ]
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        exact o2
      · intro v hv
        simp only [St.setv_a, hB3, St.seta_a, nU, true_and]
        by_cases hvk : v = k
        · subst hvk; rw [if_pos rfl, v2]
        · rw [if_neg hvk, a2, b5 v (by omega)]
      · exact wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans b6
          (wx_xf_setv arr _ dKEY _ (by decide) (by decide))) (wx_xf_dframe arr hfr))
          (wx_xf_seta arr _ _ _)) (wx_xf_setv arr _ lI _ (by decide) (by decide)))
          (wx_xf_setv arr _ lU _ (by decide) (by decide)))
          (wx_xf_setv arr _ lC _ (by decide) (by decide)))
    A5 h0
  refine ⟨_, A', HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.setc _ _ _)
    (HExec.seqs_cons (HExec.sub _ _ _ _) (HExec.seqs_cons (HExec.mov _ _ _)
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons El (HExec.seqs_nil _)))))),
    ⟨hI.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2⟩, ?_⟩
  rw [cC_1, cC_0]
  have h2 := Nat.mul_le_mul_left n
    (show cGet * (Nat.size N + 1) ^ 2 + 35 + 5 ≤ cGet * (Nat.size N + 1) ^ 2 + 100 by omega)
  omega

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wf_toInt_ofNat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := by
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  have hk' : (k : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hk
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem wf_nat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt.toNat = k := by
  rw [wf_toInt_ofNat hW hk]; simp

theorem wf_sub (hW : 1 ≤ W) {a b : ℕ} (ha : a < 2 ^ (W - 1)) (hb : b < 2 ^ (W - 1)) :
    (BitVec.ofNat W a - BitVec.ofNat W b).toInt = (a : ℤ) - b := by
  rw [toInt_sub_same_sign, wf_toInt_ofNat hW ha, wf_toInt_ofNat hW hb]
  rw [wf_toInt_ofNat hW ha, wf_toInt_ofNat hW hb]; omega

theorem wf_succ (k : ℕ) : BitVec.ofNat W k + BitVec.ofNat W 1 = BitVec.ofNat W (k + 1) :=
  (BitVec.ofNat_add k 1).symm

theorem wf_ofInt_nat (k : ℕ) : BitVec.ofInt W (k : ℤ) = BitVec.ofNat W k := BitVec.ofInt_natCast W k

theorem wf_cons {s : HS} {r : List HS} {A A1 : St W} {t1 c2 : ℕ} {P : St W → Prop}
    (h1 : HExec O s A t1 [] A1) (h2 : Runs O (seqs r) A1 c2 P) :
    Runs O (seqs (s :: r)) A (t1 + c2) P := by
  obtain ⟨t2, A2, E2, p, ht⟩ := h2
  exact ⟨t1 + t2, A2, HExec.seqs_cons h1 E2, p, by omega⟩

theorem wf_consR {s : HS} {r : List HS} {A : St W} {c1 c2 : ℕ} {P1 P : St W → Prop}
    (h1 : Runs O s A c1 P1) (h2 : ∀ A1, P1 A1 → Runs O (seqs r) A1 c2 P) :
    Runs O (seqs (s :: r)) A (c1 + c2) P := Runs.seq h1 h2

theorem wf_nil {A : St W} {P : St W → Prop} (h : P A) : Runs O (seqs []) A 0 P :=
  ⟨0, A, HExec.seqs_nil A, h, le_rfl⟩

theorem wf_setv_same (A : St W) (x : Fin NV) : A.setv x (A.v x) = A := by
  cases A; simp [St.setv]

theorem wf_ite_add (x y d : Fin NV) (A : St W) :
    Runs O (.ite d (.add x x y) .skip) A 5
      (· = A.setv x (if (A.v d).toInt < 0 then A.v x + A.v y else A.v x)) := by
  by_cases h : (A.v d).toInt < 0
  · exact (Runs.iteT' h (Runs.prim (HExec.add x x y A))).mono (by norm_num)
      (fun B hB => by rw [hB, if_pos h])
  · exact (Runs.iteF' h (Runs.skip A)).mono le_rfl (fun B hB => by rw [hB, if_neg h, wf_setv_same])

theorem wf_cons_ite (x y d : Fin NV) {r : List HS} {A : St W} {c2 : ℕ} {P : St W → Prop}
    (h2 : Runs O (seqs r) (A.setv x (if (A.v d).toInt < 0 then A.v x + A.v y else A.v x)) c2 P) :
    Runs O (seqs (.ite d (.add x x y) .skip :: r)) A (5 + c2) P :=
  Runs.seq (wf_ite_add x y d A) (fun A1 h => by subst h; exact h2)

theorem wf_sumIn_succ (as : List IntegerArc) (X : Finset ℕ) (k : ℕ) (hk : k < as.length) :
    sumIn (as.take (k + 1)) X = sumIn (as.take k) X +
      (if as[k].tail ∉ X ∧ as[k].head ∈ X then as[k].capacity else 0) := by
  unfold sumIn
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem wf_sumOut_succ (as : List IntegerArc) (Y : Finset ℕ) (k : ℕ) (hk : k < as.length) :
    sumOut (as.take (k + 1)) Y = sumOut (as.take k) Y +
      (if as[k].tail ∈ Y ∧ as[k].head ∉ Y then as[k].capacity else 0) := by
  unfold sumOut
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem wf_sumIn_le (as : List IntegerArc) (X : Finset ℕ) :
    sumIn as X ≤ (as.map IntegerArc.capacity).sum := by
  unfold sumIn
  induction as with
  | nil => simp
  | cons e r ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega

theorem wf_sumOut_le (as : List IntegerArc) (Y : Finset ℕ) :
    sumOut as Y ≤ (as.map IntegerArc.capacity).sum := by
  unfold sumOut
  induction as with
  | nil => simp
  | cons e r ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega

theorem wf_cap_take (as : List IntegerArc) (k : ℕ) :
    ((as.take k).map IntegerArc.capacity).sum ≤ (as.map IntegerArc.capacity).sum := by
  have := congrArg (fun l => (l.map IntegerArc.capacity).sum) (List.take_append_drop k as)
  simp only [List.map_append, List.sum_append] at this; omega

def wf_body1 : HS :=
  seqs [ .eget fT fP, .add fP fP fONE, .eget fH fP, .add fP fP fONE,
      .eget fC fP, .add fP fP fONE,
      .aget fXT aX fT, .aget fXH aX fH, .sub fD fXT fXH, .ite fD (.add fSX fSX fC) .skip,
      .aget fXT aY fT, .aget fXH aY fH, .sub fD fXH fXT, .ite fD (.add fSY fSY fC) .skip,
      .add fK fK fONE ]

def wf_Inv1 (A : St W) (as : List IntegerArc) (X Y : Finset ℕ) (k : ℕ) (S : St W) : Prop :=
  S.a = A.a ∧ S.e = A.e ∧ S.v wN = A.v wN ∧ S.v wL = A.v wL ∧ S.v wM = A.v wM ∧
  S.v fONE = BitVec.ofNat W 1 ∧ S.v fP = BitVec.ofNat W (3 + 3 * k) ∧
  S.v fK = BitVec.ofNat W k - BitVec.ofNat W as.length ∧
  S.v fSX = BitVec.ofNat W (sumIn (as.take k) X) ∧ S.v fSY = BitVec.ofNat W (sumOut (as.take k) Y)

theorem wf_bit_cond (hW : 1 ≤ W) (h2 : 2 ≤ 2 ^ (W - 1)) (P Q : Prop) [Decidable P] [Decidable Q] :
    (BitVec.ofNat W (if P then 1 else 0) - BitVec.ofNat W (if Q then 1 else 0)).toInt < 0 ↔
      ¬ P ∧ Q := by
  rw [wf_sub hW (by split_ifs <;> omega) (by split_ifs <;> omega)]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem wf_step1 (hW : 1 ≤ W) (A : St W) (n : ℕ) (as : List IntegerArc) (X Y : Finset ℕ)
    (he : ∀ j (h : j < as.length), A.e (3 + 3 * j) = BitVec.ofNat W as[j].tail ∧
      A.e (4 + 3 * j) = BitVec.ofNat W as[j].head ∧ A.e (5 + 3 * j) = BitVec.ofNat W as[j].capacity)
    (hlt : ∀ e ∈ as, e.tail < n ∧ e.head < n)
    (hX : ∀ v < n, A.a aX v = BitVec.ofNat W (if v ∈ X then 1 else 0))
    (hY : ∀ v < n, A.a aY v = BitVec.ofNat W (if v ∈ Y then 1 else 0))
    (hn : Win W n) (hcap : (as.map IntegerArc.capacity).sum < 2 ^ (W - 2))
    (hL : 3 + 3 * as.length + n + 1 < 2 ^ (W - 1))
    (k : ℕ) (hk : k < as.length) (S : St W) (hS : wf_Inv1 A as X Y k S) :
    Runs O wf_body1 S 139 (wf_Inv1 A as X Y (k + 1)) := by
  obtain ⟨ha, hee, hN, hLv, hM, h1, hp, hK, hsx, hsy⟩ := hS
  obtain ⟨et, eh, ec⟩ := he k hk
  obtain ⟨ltt, lth⟩ := hlt as[k] (List.getElem_mem hk)
  have hW2 : 2 ^ (W - 2) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwin : ∀ i, i ≤ n → Win W i := fun i hi => by unfold Win at hn ⊢; omega
  have sx_le : sumIn (as.take k) X < 2 ^ (W - 2) :=
    lt_of_le_of_lt ((wf_sumIn_le _ X).trans (wf_cap_take as k)) hcap
  have sy_le : sumOut (as.take k) Y < 2 ^ (W - 2) :=
    lt_of_le_of_lt ((wf_sumOut_le _ Y).trans (wf_cap_take as k)) hcap
  have sx1 := wf_sumIn_le (as.take (k + 1)) X
  have sy1 := wf_sumOut_le (as.take (k + 1)) Y
  have ct1 := wf_cap_take as (k + 1)
  have hcapk : as[k].capacity ≤ (as.map IntegerArc.capacity).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hk))
  have h2 : 2 ≤ 2 ^ (W - 1) := by omega
  have hA := cA_le aX
  have hB := cA_le aY
  have q0 : (3 + 3 * k) < 2 ^ (W - 1) := by omega
  have q1 : (3 + 3 * k + 1) < 2 ^ (W - 1) := by omega
  have q2 : (3 + 3 * k + 1 + 1) < 2 ^ (W - 1) := by omega
  have r0 := wf_toInt_ofNat hW q0
  have r1 := wf_toInt_ofNat hW q1
  have r2 := wf_toInt_ofNat hW q2
  have n0 := wf_nat hW q0
  have n1 := wf_nat hW q1
  have n2 := wf_nat hW q2
  simp only [fP, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM] at hp h1 hK hsx hsy hN hLv hM
  have eh' : A.e (3 + 3 * k + 1) = BitVec.ofNat W as[k].head := by
    rw [show 3 + 3 * k + 1 = 4 + 3 * k by ring]; exact eh
  have ec' : A.e (3 + 3 * k + 1 + 1) = BitVec.ofNat W as[k].capacity := by
    rw [show 3 + 3 * k + 1 + 1 = 5 + 3 * k by ring]; exact ec
  have rt := wf_toInt_ofNat hW (show as[k].tail < 2 ^ (W - 1) by omega)
  have rh := wf_toInt_ofNat hW (show as[k].head < 2 ^ (W - 1) by omega)
  have xt := hX _ ltt
  have xh := hX _ lth
  have yt := hY _ ltt
  have yh := hY _ lth
  simp only [aX, aY] at xt xh yt yh
  have wt := hwin _ ltt.le
  have wh := hwin _ lth.le
  refine Runs.mono (P := wf_Inv1 A as X Y (k + 1))
    (wf_cons (HExec.eget _ _ _ ?g1) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.eget _ _ _ ?g2) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.eget _ _ _ ?g3) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.aget _ _ _ _ ?g4 ?g5) <| wf_cons (HExec.aget _ _ _ _ ?g6 ?g7) <|
      wf_cons (HExec.sub _ _ _ _) <| wf_cons_ite _ _ _ <|
      wf_cons (HExec.aget _ _ _ _ ?g8 ?g9) <| wf_cons (HExec.aget _ _ _ _ ?g10 ?g11) <|
      wf_cons (HExec.sub _ _ _ _) <| wf_cons_ite _ _ _ <|
      wf_cons (HExec.add _ _ _ _) <| wf_nil ?post)
    ?cost (fun _ h => h)
  case g1 => simp [fP, hp, r0]; omega
  case g2 => simp [fP, fT, fONE, hp, h1, wf_succ, r1]; omega
  case g3 => simp [fP, fT, fH, fONE, hp, h1, wf_succ, r2]; omega
  case g4 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g5 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wt
  case g6 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g7 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wh
  case g8 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g9 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wt
  case g10 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g11 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wh
  case post =>
    unfold wf_Inv1
    refine ⟨by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hN], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hLv],
      by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hM], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh], ?_, ?_, ?_, ?_⟩
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
      congr 1
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hK]
      rw [← wf_succ k]; abel
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hsx, -BitVec.toInt_sub]
      simp only [wf_bit_cond hW h2, wf_sumIn_succ _ _ _ hk]
      split_ifs <;> simp [BitVec.ofNat_add]
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hsy, -BitVec.toInt_sub]
      simp only [wf_bit_cond hW h2, wf_sumOut_succ _ _ _ hk]
      split_ifs <;> simp_all [BitVec.ofNat_add]
  case cost =>
    generalize cA aX = ca at *
    generalize cA aY = cb at *
    omega

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def wf_bodyY : HS :=
  seqs [ .aget fXT aY fV, .sub fB fONE fXT, .eset fP fB, .add fP fP fONE,
    .add fV fV fONE, .add fK fK fONE ]

def wf_bodyX : HS :=
  seqs [ .aget fXT aX fV, .eset fP fXT, .add fP fP fONE,
    .add fV fV fONE, .add fK fK fONE ]

def wf_Inv2 (a0 : Fin NA → ℕ → BitVec W) (e0 : ℕ → BitVec W) (bit : ℕ → BitVec W)
    (n L k : ℕ) (S : St W) : Prop :=
  S.a = a0 ∧ S.v fONE = BitVec.ofNat W 1 ∧ S.v fP = BitVec.ofNat W (L + k) ∧
  S.v fV = BitVec.ofNat W k ∧ S.v fK = BitVec.ofNat W k - BitVec.ofNat W n ∧
  ∀ j, S.e j = if L ≤ j ∧ j < L + k then bit (j - L) else e0 j

theorem wf_e_step (e0 e1 : ℕ → BitVec W) (bit : ℕ → BitVec W) (L k : ℕ)
    (h : ∀ j, e1 j = if L ≤ j ∧ j < L + k then bit (j - L) else e0 j) (j : ℕ) :
    (if j = L + k then bit k else e1 j) =
      if L ≤ j ∧ j < L + (k + 1) then bit (j - L) else e0 j := by
  rw [h j]
  by_cases hj : j = L + k
  · subst hj; simp
  · rw [if_neg hj]
    by_cases h1 : L ≤ j ∧ j < L + k
    · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]
    · rw [if_neg h1, if_neg (by omega)]

theorem wf_stepY (hW : 1 ≤ W) (a0 : Fin NA → ℕ → BitVec W) (e0 : ℕ → BitVec W) (n L : ℕ)
    (Y : Finset ℕ) (hY : ∀ v < n, a0 aY v = BitVec.ofNat W (if v ∈ Y then 1 else 0))
    (hn : Win W n) (hL : L + n + 1 < 2 ^ (W - 1)) (k : ℕ) (hk : k < n) (S : St W)
    (hS : wf_Inv2 a0 e0 (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0))
      n L k S) :
    Runs O wf_bodyY S 40 (wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) n L (k + 1)) := by
  obtain ⟨ha, h1, hp, hv, hK, hE⟩ := hS
  have hwk : Win W k := by unfold Win at hn ⊢; omega
  have tk := wf_toInt_ofNat hW (show k < 2 ^ (W - 1) by omega)
  have nk := wf_nat hW (show k < 2 ^ (W - 1) by omega)
  have tp := wf_toInt_ofNat hW (show L + k < 2 ^ (W - 1) by omega)
  have np := wf_nat hW (show L + k < 2 ^ (W - 1) by omega)
  have yk := hY k hk
  have hB := cA_le aY
  simp only [fP, fXT, fK, fONE, fD, fV, fB, aY] at hp h1 hK hv yk
  refine Runs.mono (P := wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) n L (k + 1))
    (wf_cons (HExec.aget _ _ _ _ ?g1 ?g2) <| wf_cons (HExec.sub _ _ _ _) <|
      wf_cons (HExec.eset _ _ _ ?g3) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.add _ _ _ _) <| wf_cons (HExec.add _ _ _ _) <| wf_nil ?post) ?cost (fun _ h => h)
  case g1 => simp [fV, hv, tk]
  case g2 => simpa [fV, St.nat, hv, nk] using hwk
  case g3 => (simp [fP, fV, fXT, fB, hp, tp]) <;> omega
  case cost => generalize cA aY = cb at *; omega
  case post =>
    refine ⟨by simp [ha], by simp [fONE, fXT, fB, fP, fV, fK, h1], ?_, ?_, ?_, ?_⟩
    · (simp [fONE, fXT, fB, fP, fV, fK, h1, hp, wf_succ]) <;> congr 1
    · simp [fONE, fXT, fB, fP, fV, fK, h1, hv, wf_succ]
    · simp [fONE, fXT, fB, fP, fV, fK, h1, hK]; rw [← wf_succ k]; abel
    · intro j
      have := wf_e_step e0 S.e
        (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) L k hE j
      simp only [St.sete_e, St.setv_e] at this ⊢
      rw [← this]
      simp only [St.nat, St.setv_v, fP, fB, fXT, fV, fONE]
      simp [hp, np, h1, hv, nk, ha, yk, hk, aY]
      by_cases hy : k ∈ Y <;> simp [hy]

theorem wf_stepX (hW : 1 ≤ W) (a0 : Fin NA → ℕ → BitVec W) (e0 : ℕ → BitVec W) (n L : ℕ)
    (X : Finset ℕ) (hX : ∀ v < n, a0 aX v = BitVec.ofNat W (if v ∈ X then 1 else 0))
    (hn : Win W n) (hL : L + n + 1 < 2 ^ (W - 1)) (k : ℕ) (hk : k < n) (S : St W)
    (hS : wf_Inv2 a0 e0 (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L k S) :
    Runs O wf_bodyX S 40 (wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L (k + 1)) := by
  obtain ⟨ha, h1, hp, hv, hK, hE⟩ := hS
  have hwk : Win W k := by unfold Win at hn ⊢; omega
  have tk := wf_toInt_ofNat hW (show k < 2 ^ (W - 1) by omega)
  have nk := wf_nat hW (show k < 2 ^ (W - 1) by omega)
  have tp := wf_toInt_ofNat hW (show L + k < 2 ^ (W - 1) by omega)
  have np := wf_nat hW (show L + k < 2 ^ (W - 1) by omega)
  have xk := hX k hk
  have hB := cA_le aX
  simp only [fP, fXT, fK, fONE, fD, fV, fB, aX] at hp h1 hK hv xk
  refine Runs.mono (P := wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L (k + 1))
    (wf_cons (HExec.aget _ _ _ _ ?g1 ?g2) <|
      wf_cons (HExec.eset _ _ _ ?g3) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.add _ _ _ _) <| wf_cons (HExec.add _ _ _ _) <| wf_nil ?post) ?cost (fun _ h => h)
  case g1 => simp [fV, hv, tk]
  case g2 => simpa [fV, St.nat, hv, nk] using hwk
  case g3 => (simp [fP, fV, fXT, hp, tp]) <;> omega
  case cost => generalize cA aX = cb at *; omega
  case post =>
    refine ⟨by simp [ha], by simp [fONE, fXT, fP, fV, fK, h1], ?_, ?_, ?_, ?_⟩
    · (simp [fONE, fXT, fP, fV, fK, h1, hp, wf_succ]) <;> congr 1
    · simp [fONE, fXT, fP, fV, fK, h1, hv, wf_succ]
    · simp [fONE, fXT, fP, fV, fK, h1, hK]; rw [← wf_succ k]; abel
    · intro j
      have := wf_e_step e0 S.e (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) L k hE j
      simp only [St.sete_e, St.setv_e] at this ⊢
      rw [← this]
      simp only [St.nat, St.setv_v, fP, fXT, fV, fONE]
      simp [hp, np, h1, hv, nk, ha, xk, aX]

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wf_one_le (n : ℕ) (hn : Win W n) : 1 ≤ W := by
  by_contra h
  have : W = 0 := by omega
  subst this; unfold Win at hn; simp at hn

def wf_target (A : St W) (n L : ℕ) (as : List IntegerArc) (X Y : Finset ℕ) (A' : St W) : Prop :=
  ∀ j : ℕ, A'.e j =
    if L ≤ j ∧ j < L + n then
      BitVec.ofNat W (if j - L ∈ (if sumIn as X ≤ sumOut as Y then X else Finset.range n \ Y)
        then 1 else 0)
    else A.e j

theorem wf_tail (A : St W) (n L : ℕ) (as : List IntegerArc) (X Y : Finset ℕ)
    (hN : A.v wN = BitVec.ofNat W n) (hLv : A.v wL = BitVec.ofNat W L)
    (hX : ∀ v < n, A.a aX v = BitVec.ofNat W (if v ∈ X then 1 else 0))
    (hY : ∀ v < n, A.a aY v = BitVec.ofNat W (if v ∈ Y then 1 else 0))
    (hn : Win W n) (hcap : (as.map IntegerArc.capacity).sum < 2 ^ (W - 2))
    (hL : L + n + 1 < 2 ^ (W - 1))
    (S1 : St W) (hS : wf_Inv1 A as X Y as.length S1) :
    Runs O (seqs [ .sub fD fSY fSX, .mov fP wL, .setc fV 0, .setc fK 0, .sub fK fK wN,
      .ite fD (.loop fK wf_bodyY) (.loop fK wf_bodyX) ]) S1 (n * 45 + 30)
      (wf_target A n L as X Y) := by
  have hW := wf_one_le n hn
  obtain ⟨ha, hee, hN1, hLv1, -, h1, -, -, hsx, hsy⟩ := hS
  rw [List.take_length] at hsx hsy
  simp only [fONE, wL, wN, fSX, fSY] at h1 hLv1 hN1 hsx hsy hN hLv
  have hW2 : 2 ^ (W - 2) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have sxl := wf_sumIn_le as X
  have syl := wf_sumOut_le as Y
  have hc0 : cC 0 = 2 := cC_0
  set sx := sumIn as X
  set sy := sumOut as Y
  have hcmp := wf_sub hW (show sy < 2 ^ (W - 1) by omega) (show sx < 2 ^ (W - 1) by omega)
  have i0 : BitVec.ofInt W 0 = BitVec.ofNat W 0 := wf_ofInt_nat 0
  have tn := wf_toInt_ofNat hW (show n < 2 ^ (W - 1) by omega)

  set S2 := ((((S1.setv fD (S1.v fSY - S1.v fSX)).setv fP ((S1.setv fD (S1.v fSY - S1.v fSX)).v wL)).setv
    fV (BitVec.ofInt W 0)).setv fK (BitVec.ofInt W 0)) with hS2
  set S3 := S2.setv fK (S2.v fK - S2.v wN) with hS3
  have hc : ∀ k (S : St W) (bit : ℕ → BitVec W), k ≤ n → wf_Inv2 S3.a S3.e bit n L k S →
      (S.v fK).toInt = (k : ℤ) - n := by
    intro k S bit hk h
    rw [h.2.2.2.2.1, wf_sub hW (by omega) (by omega)]
  have base : ∀ bit : ℕ → BitVec W, wf_Inv2 S3.a S3.e bit n L 0 S3 := by
    intro bit
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, h1]
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, wL, hLv1, hLv]
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, i0]
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, wN, i0, hN1, hN]
    · intro j; simp
  have hdS3 : S3.v fD = BitVec.ofNat W sy - BitVec.ofNat W sx := by
    simp [hS3, hS2, fK, fV, fP, fD, fSX, fSY, hsx, hsy]
  have haS3 : S3.a = A.a := by simp [hS3, hS2, ha]
  have heS3 : S3.e = A.e := by simp [hS3, hS2, hee]
  refine Runs.mono (P := wf_target A n L as X Y)
    (wf_cons (HExec.sub _ _ _ _) <| wf_cons (HExec.mov _ _ _) <| wf_cons (HExec.setc _ _ _) <|
      wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.sub _ _ _ _) <|
      wf_consR (c2 := 0) (Runs.ite (ca := n * (40 + 5) + 5) (cb := n * (40 + 5) + 5) ?bT ?bF)
        (fun _ h => wf_nil h)) ?cost (fun _ h => h)
  case cost => rw [hc0]; simp only [max_self]; omega
  case bT =>
    intro hlt
    have hlt' : (S3.v fD).toInt < 0 := hlt
    rw [hdS3, hcmp] at hlt'
    refine (hloop_count' (O := O) fK wf_bodyY n 40 (wf_Inv2 S3.a S3.e
      (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) n L)
      (fun k S hk h => hc k S _ hk h)
      (fun k hk S h => wf_stepY hW S3.a S3.e n L Y (by rw [haS3]; exact hY) hn hL k hk S h)
      S3 (base _)).mono le_rfl ?_
    intro A' h j
    rw [h.2.2.2.2.2 j, heS3, if_neg (show ¬ sx ≤ sy by omega)]
  case bF =>
    intro hlt
    have hlt' : ¬ (S3.v fD).toInt < 0 := hlt
    rw [hdS3, hcmp] at hlt'
    refine (hloop_count' (O := O) fK wf_bodyX n 40 (wf_Inv2 S3.a S3.e
      (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L)
      (fun k S hk h => hc k S _ hk h)
      (fun k hk S h => wf_stepX hW S3.a S3.e n L X (by rw [haS3]; exact hX) hn hL k hk S h)
      S3 (base _)).mono le_rfl ?_
    intro A' h j
    rw [h.2.2.2.2.2 j, heS3, if_pos (show sx ≤ sy by omega)]

theorem finishG_spec : FinishGSpec := by
  intro W O A n L as X Y hN hLv hM hLdef he hlt hX hY hn hcap hL
  have hW := wf_one_le n hn
  have hc0 : cC 0 = 2 := cC_0
  have hc1 : cC 1 = 4 := cC_1
  have hc3 : cC 3 ≤ 20 := by decide
  have i0 : BitVec.ofInt W 0 = BitVec.ofNat W 0 := wf_ofInt_nat 0
  have i1 : BitVec.ofInt W 1 = BitVec.ofNat W 1 := wf_ofInt_nat 1
  have i3 : BitVec.ofInt W 3 = BitVec.ofNat W 3 := wf_ofInt_nat 3
  have hm : as.length < 2 ^ (W - 1) := by omega
  set S0 := ((((A.setv fONE (BitVec.ofInt W 1)).setv fSX (BitVec.ofInt W 0)).setv fSY
    (BitVec.ofInt W 0)).setv fP (BitVec.ofInt W 3)).setv fK (BitVec.ofInt W 0) with hS0
  set S1 := S0.setv fK (S0.v fK - S0.v wM) with hS1
  have init : wf_Inv1 A as X Y 0 S1 := by
    refine ⟨by simp [hS1, hS0], by simp [hS1, hS0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wN]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wL]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wM]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i1]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i3]
    · have hM' : A.v 57 = BitVec.ofNat W as.length := hM
      simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wM, i0, hM']
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i0, sumIn]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i0, sumOut]
  have hc : ∀ k (S : St W), k ≤ as.length → wf_Inv1 A as X Y k S →
      (S.v fK).toInt = (k : ℤ) - as.length := by
    intro k S hk h
    rw [h.2.2.2.2.2.2.2.1, wf_sub hW (by omega) hm]
  have hL' : 3 + 3 * as.length + n + 1 < 2 ^ (W - 1) := by omega
  show Runs O (seqs [ .setc fONE 1, .setc fSX 0, .setc fSY 0, .setc fP 3, .setc fK 0, .sub fK fK wM,
    .loop fK wf_body1, .sub fD fSY fSX, .mov fP wL, .setc fV 0, .setc fK 0, .sub fK fK wN,
    .ite fD (.loop fK wf_bodyY) (.loop fK wf_bodyX) ]) A _ _
  refine Runs.mono
    (wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.setc _ _ _) <|
      wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.sub _ _ _ _) <|
      wf_consR (c2 := n * 45 + 30)
        (hloop_count' (O := O) fK wf_body1 as.length 139 (wf_Inv1 A as X Y) hc
          (fun k hk S h => wf_step1 hW A n as X Y he hlt hX hY hn hcap hL' k hk S h) S1 init)
        (fun S h => wf_tail A n L as X Y hN hLv hX hY hn hcap hL S h)) ?cost (fun _ h => h)
  rw [hc0, hc1]; omega

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false
namespace ChenCapacityTerminals.Exact.HV
theorem loadIn_spec_stub : LoadSpec := loadIn_spec
theorem extract_spec_stub : ExtractSpec := extract_spec
theorem finishR_spec_stub : FinishRSpec := finishR_spec
theorem finishG_spec_stub : FinishGSpec := finishG_spec
end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def runVM (P : WordProgram) : HS :=
  seqs [.setc vPC 0, .setc vRUN (-1), .setc vONE 1, .mov vQB wL, vmLoop P]

theorem HExec.seqs_cons' {s : HS} {r : List HS} {A A1 A2 : St W} {t1 t2 : ℕ}
    {tr1 tr2 : List IntegerQuery}
    (h1 : HExec O s A t1 tr1 A1) (h2 : HExec O (seqs r) A1 t2 tr2 A2) :
    HExec O (seqs (s :: r)) A (t1 + t2) (tr1 ++ tr2) A2 := HExec.seq _ _ _ _ _ _ _ _ _ h1 h2

theorem I1_arrs_ge : ∀ t ∈ I1.arrs, 8 ≤ t.val := by decide

theorem isum_le_mul (N : ℕ) : isum N ≤ N * (Nat.size N + 1) := isum_le_stub N

theorem cIns_isum_le (N : ℕ) : cIns * isum N ≤ N * (4000 * (Nat.size N + 1)) := by
  have := Nat.mul_le_mul_left cIns (isum_le_mul N)
  simp only [cIns] at *; nlinarith

theorem wpass (hW : 1 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (rev : Bool) (arr : Fin NA) (harr : 16 ≤ arr.val)
    (A : St W) (m n : ℕ) (ws' : List ℤ) (time : ℕ) (trace : List IntegerQuery)
    (out : ℤ → BitVec W)
    (h0 : DInv I0 A (fun _ => 0) 0) (h1 : DInv I1 A (fun _ => 0) 0)
    (hM : A.v wM = BitVec.ofNat W m) (hN : A.v wN = BitVec.ofNat W n)
    (hL : A.v wL = BitVec.ofNat W (3 + 3 * m))
    (hz : ∀ j, 3 + 3 * m ≤ j → A.e j = 0)
    (hmap : ∀ a, loadWords W ws' a = VMem W (LoadMap rev A (3 + 3 * m)) (fun _ => 0) a)
    (hrun : WordRun P O 0 (loadWords W ws') time trace out)
    (hB : VBound W (3 + 3 * m + n + time) (3 + 3 * m)) :
    ∃ t A', HExec O (seqs [loadIn rev, runVM P, extract arr]) A t trace A' ∧
      (∀ v < n, A'.a arr v = out ((3 + 3 * m + v : ℕ) : ℤ)) ∧ A'.e = A.e ∧
      (∀ x : Fin NV, 56 ≤ x.val → A'.v x = A.v x) ∧
      (∀ t : Fin NA, 16 ≤ t.val → t ≠ arr → A'.a t = A.a t) ∧
      (∃ M0 M1 N0 N1, N0 + N1 ≤ 3 + 3 * m + n + time ∧ DInv I0 A' M0 N0 ∧ DInv I1 A' M1 N1) ∧
      t ≤ (2 * (3 + 3 * m + n + time) + 2) *
        ((KP P + 100000) * (Nat.size (3 + 3 * m + n + time) + 2) ^ 2) := by
  set L := 3 + 3 * m with hLdef
  set Nmax := L + n + time with hNmax
  have hwin : Win W (8 * Nmax + 8) := hB.1
  have hbig : 32 * (8 * Nmax + 8) + 132 ≤ 2 ^ (W - 1) := by
    have h : 100 + 32 * (8 * Nmax + 8) + 32 ≤ 2 ^ (W - 1) := hwin
    linarith
  obtain ⟨N, hNL, t1, A1, E1, ⟨d0, wf⟩, ht1⟩ :=
    loadIn_spec_stub W O rev A m h0 hM (win_mono (by omega) hwin)
  have d1 : DInv I1 A1 (fun _ => 0) 0 :=
    vm_dinv_congr h1 wf.2.1 (fun t ht => wf.2.2.1 t (I1_arrs_ge t ht))
  have hL1 : A1.v wL = BitVec.ofNat W L := by rw [wf.1 wL (by decide), hL]
  have hN1 : A1.v wN = BitVec.ofNat W n := by rw [wf.1 wN (by decide), hN]
  set B3 := ((A1.setv vPC (BitVec.ofInt W 0)).setv vRUN (BitVec.ofInt W (-1))).setv vONE
    (BitVec.ofInt W 1) with hB3
  set A2 := B3.setv vQB (B3.v wL) with hA2
  have hq2 : A2.v vQB = BitVec.ofNat W L := by simp [hA2, hB3, hL1, show wL ≠ vONE by decide, show wL ≠ vRUN by decide,
    show wL ≠ vPC by decide]
  have hLt : L < 2 ^ (W - 1) := by omega
  have hv2 : VRel A2 (loadWords W ws') 0 N 0 := by
    refine ⟨LoadMap rev A L, fun _ => 0,
      vm_dinv_setv (vm_dinv_setv (vm_dinv_setv (vm_dinv_setv d0 _ (by decide) _) _ (by decide) _)
        _ (by decide) _) _ (by decide) _,
      vm_dinv_setv (vm_dinv_setv (vm_dinv_setv (vm_dinv_setv d1 _ (by decide) _) _ (by decide) _)
        _ (by decide) _) _ (by decide) _, hmap, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hA2, hB3, show vPC ≠ vQB by decide, show vPC ≠ vONE by decide, show vPC ≠ vRUN by decide]
    · simp [hA2, hB3, show vRUN ≠ vQB by decide, show vRUN ≠ vONE by decide]
    · simp [hA2, hB3, show vONE ≠ vQB by decide]
    · rw [hq2, toInt_ofNat_small hW hLt]; omega
    · intro j hj
      rw [hq2, toInt_ofNat_small hW hLt] at hj
      simp only [hA2, hB3, St.setv_e]; rw [wf.2.2.2]; exact hz j (by omega)
  obtain ⟨t3, A3, N0', N1', E3, hout, hf3, hN0, hN1', hNs, ht3⟩ :=
    vm_run (O := O) hW P hP hlen Nmax L hB 0 _ time trace out hrun A2 N 0 hv2
      (by rw [hq2, toInt_ofNat_small hW hLt]; simp) (by omega)
  obtain ⟨M0', M1', g0, g1, gm, -, -, -⟩ := hout
  have hN3 : A3.v wN = BitVec.ofNat W n := by
    rw [hf3.1 wN (by decide)]; simp [hA2, hB3, hN1, show wN ≠ vQB by decide, show wN ≠ vONE by decide,
      show wN ≠ vRUN by decide, show wN ≠ vPC by decide]
  have hL3 : A3.v wL = BitVec.ofNat W L := by
    rw [hf3.1 wL (by decide)]; simp [hA2, hB3, hL1, show wL ≠ vQB by decide, show wL ≠ vONE by decide,
      show wL ≠ vRUN by decide, show wL ≠ vPC by decide]
  obtain ⟨t4, A4, E4, ⟨k0, ka, xf⟩, ht4⟩ :=
    extract_spec_stub W O arr harr A3 M0' N0' n L g0 hN3 hL3 (win_mono (by omega) hwin)
      (win_mono (by omega) hwin) (by omega)
  have ER : HExec O (runVM P) A1 (cC 0 + (cC (-1) + (cC 1 + (2 + (t3 + 0))))) trace A3 :=
    (HExec.seqs_cons' (HExec.setc _ _ _) (HExec.seqs_cons' (HExec.setc _ _ _)
      (HExec.seqs_cons' (HExec.setc _ _ _) (HExec.seqs_cons' (HExec.mov _ _ _)
        (HExec.seqs_cons' E3 (HExec.seqs_nil _)))))).cast rfl (by simp)
  refine ⟨t1 + ((cC 0 + (cC (-1) + (cC 1 + (2 + (t3 + 0))))) + (t4 + 0)), A4,
    (HExec.seqs_cons' E1 (HExec.seqs_cons' ER (HExec.seqs_cons' E4
      (HExec.seqs_nil _)))).cast rfl (by simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hvL : L + v < 2 ^ (W - 1) := by linarith
    rw [ka v hv, gm, vmem_inR _ _ _ ⟨by
      have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
      push_cast; omega, by exact_mod_cast hvL⟩]
    congr 1
  · rw [xf.2.2.2, hf3.2.2.1]; simp only [hA2, hB3, St.setv_e]; exact wf.2.2.2
  · intro x hx
    have n1 : x ≠ vQB := fun e => by rw [e] at hx; revert hx; decide
    have n2 : x ≠ vONE := fun e => by rw [e] at hx; revert hx; decide
    have n3 : x ≠ vRUN := fun e => by rw [e] at hx; revert hx; decide
    have n4 : x ≠ vPC := fun e => by rw [e] at hx; revert hx; decide
    rw [xf.1 x (by omega), hf3.1 x hx]
    simp only [hA2, hB3, St.setv_v, if_neg n1, if_neg n2, if_neg n3, if_neg n4]
    exact wf.1 x (by omega)
  · intro t ht hta
    rw [xf.2.2.1 t (by omega) hta, hf3.2.1 t ht]
    simp only [hA2, hB3, St.setv_a]; exact wf.2.2.1 t (by omega)
  · exact ⟨M0', M1', N0', N1', hNs, k0, vm_dinv_congr g1 xf.2.1 (fun t ht =>
      xf.2.2.1 t (I1_arrs_ge t ht) (fun e => by have := I1_arrs_lt t ht; rw [e] at this; omega))⟩
  · set S := (Nat.size Nmax + 2) ^ 2 with hS
    set Q := (KP P + 100000) * S with hQdef
    have hQ : Q = KP P * S + 100000 * S := by rw [hQdef]; ring
    have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hsz : ∀ k, k ≤ Nmax → Nat.size k + 1 ≤ S ∧ (Nat.size k + 1) ^ 2 ≤ S := by
      intro k hk
      have h1 := Nat.size_le_size hk
      have h2 : (Nat.size k + 1) ^ 2 ≤ S := Nat.pow_le_pow_left (by omega) 2
      refine ⟨?_, h2⟩
      have : Nat.size k + 1 ≤ (Nat.size k + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    have hKS : KP P ≤ KP P * S := Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨aL1, aL2⟩ := hsz L (by omega)
    obtain ⟨aN1, -⟩ := hsz N (by omega)
    obtain ⟨b1, b2⟩ := hsz N0' (by omega)
    obtain ⟨c1, -⟩ := hsz N1' (by omega)
    have p1 : L * (cGet * (Nat.size L + 1) ^ 2 + 100) + cIns * isum N ≤ L * Q := by
      have a := cIns_isum_le N
      have b : N * (4000 * (Nat.size N + 1)) ≤ L * (4000 * S) := Nat.mul_le_mul hNL (by omega)
      have c : cGet * (Nat.size L + 1) ^ 2 + 100 + 4000 * S ≤ Q := by
        rw [hQ]; simp only [cGet]; generalize KP P * S = KS at *
        generalize (Nat.size L + 1) ^ 2 = X at *; omega
      have := Nat.mul_le_mul_left L c
      have e : L * (cGet * (Nat.size L + 1) ^ 2 + 100 + 4000 * S) =
          L * (cGet * (Nat.size L + 1) ^ 2 + 100) + L * (4000 * S) := by ring
      omega
    have p3 : time * (KP P + cFlow * S) ≤ time * Q := by
      apply Nat.mul_le_mul_left; rw [hQ]; unfold cFlow; simp only [cGet]
      generalize KP P * S = KS at *; omega
    have p4 : cIns * (isum N0' + isum N1') ≤ Nmax * Q := by
      have a := cIns_isum_le N0'
      have a' := cIns_isum_le N1'
      have b : N0' * (4000 * (Nat.size N0' + 1)) ≤ N0' * (4000 * S) := Nat.mul_le_mul_left _ (by omega)
      have b' : N1' * (4000 * (Nat.size N1' + 1)) ≤ N1' * (4000 * S) :=
        Nat.mul_le_mul_left _ (by omega)
      have c : (N0' + N1') * (4000 * S) ≤ Nmax * Q :=
        Nat.mul_le_mul (by omega) (by rw [hQ]; generalize KP P * S = KS at *; omega)
      rw [Nat.add_mul] at c; rw [Nat.mul_add]; omega
    have p5 : n * (cGet * (Nat.size N0' + 1) ^ 2 + 100) ≤ n * Q := by
      apply Nat.mul_le_mul_left; rw [hQ]; simp only [cGet]
      generalize KP P * S = KS at *; generalize (Nat.size N0' + 1) ^ 2 = X at *; omega
    have p6 : cC 0 + (cC (-1) + (cC 1 + 2)) = 14 := by decide
    have hQb : 100000 ≤ Q := by rw [hQ]; generalize KP P * S = KS at *; omega
    have hsum : (2 * Nmax + 2) * Q = L * Q + n * Q + time * Q + Nmax * Q + Q + Q := by
      rw [hNmax]; ring
    rw [hsum]
    have ht3' : t3 ≤ time * (KP P + cFlow * S) + cIns * (isum N0' + isum N1') := by omega
    generalize L * Q = LQ at *
    generalize n * Q = nQ at *
    generalize time * Q = tQ at *
    generalize Nmax * Q = NQ at *
    generalize time * (KP P + cFlow * S) = T3 at *
    generalize cIns * (isum N0' + isum N1') = I3 at *
    generalize L * (cGet * (Nat.size L + 1) ^ 2 + 100) = T1 at *
    generalize cIns * isum N = I1 at *
    generalize n * (cGet * (Nat.size N0' + 1) ^ 2 + 100) = T4 at *
    omega

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ}

def arcField (e : IntegerArc) (o : ℕ) : ℕ :=
  if o = 0 then e.tail else if o = 1 then e.head else e.capacity

theorem arcWords_length (as : List IntegerArc) : (arcWords as).length = 3 * as.length := by
  induction as with
  | nil => simp [arcWords]
  | cons a as ih =>
    simp only [arcWords, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih]; ring

theorem arcWords_cons (a : IntegerArc) (as : List IntegerArc) :
    arcWords (a :: as) = [(a.tail : ℤ), (a.head : ℤ), (a.capacity : ℤ)] ++ arcWords as := by
  simp [arcWords]

theorem arcWords_getD (as : List IntegerArc) (j o : ℕ) (hj : j < as.length) (ho : o < 3) :
    (arcWords as).getD (3 * j + o) 0 = (arcField as[j] o : ℤ) := by
  induction as generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    rw [arcWords_cons]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add]
      interval_cases o <;> simp [arcField]
    | succ j =>
      have hj' : j < as.length := by simp at hj; omega
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_cons, List.length_nil, List.getElem_cons_succ]
      rw [show 3 * (j + 1) + o - (0 + 1 + 1 + 1) = 3 * j + o by omega]
      exact ih j hj'

theorem inputWords_length (G : IntegerInput) (mode : Option ℕ) :
    (inputWords G mode).length = 3 + 3 * G.arcs.length := by
  simp [inputWords, arcWords_length]; ring

def modeWord (mode : Option ℕ) : ℕ := match mode with | none => 0 | some r => r + 1

theorem inputWords_getD_lt3 (G : IntegerInput) (mode : Option ℕ) (i : ℕ) (hi : i < 3) :
    (inputWords G mode).getD i 0 =
      if i = 0 then (G.n : ℤ) else if i = 1 then (G.arcs.length : ℤ) else (modeWord mode : ℤ) := by
  unfold inputWords
  interval_cases i <;> cases mode <;> simp [modeWord]

theorem inputWords_getD_arc (G : IntegerInput) (mode : Option ℕ) (j o : ℕ)
    (hj : j < G.arcs.length) (ho : o < 3) :
    (inputWords G mode).getD (3 + 3 * j + o) 0 = (arcField G.arcs[j] o : ℤ) := by
  unfold inputWords
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 3 + 3 * j + o - (0 + 1 + 1 + 1) = 3 * j + o by omega]
  exact arcWords_getD _ _ _ hj ho

theorem inputWords_getD_ge (G : IntegerInput) (mode : Option ℕ) (i : ℕ)
    (hi : 3 + 3 * G.arcs.length ≤ i) : (inputWords G mode).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [inputWords_length]; omega)]
  rfl

theorem idx_decomp (i m : ℕ) (h3 : 3 ≤ i) (hi : i < 3 + 3 * m) :
    (i - 3) / 3 < m ∧ (i - 3) % 3 < 3 ∧ i = 3 + 3 * ((i - 3) / 3) + (i - 3) % 3 := by
  refine ⟨by omega, Nat.mod_lt _ (by norm_num), by omega⟩

theorem hmap_of (hW : 1 ≤ W) (rev : Bool) (A : St W) (L : ℕ) (ws : List ℤ)
    (hlen : ws.length = L) (hL : L < 2 ^ (W - 1))
    (hws : ∀ i < L, loadWord rev A i = BitVec.ofInt W (ws.getD i 0)) :
    ∀ a, loadWords W ws a = VMem W (LoadMap rev A L) (fun _ => 0) a := by
  intro a
  have hbeyond : ∀ i : ℕ, L ≤ i → ws.getD i 0 = 0 := by
    intro i hi; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  unfold loadWords VMem LoadMap
  by_cases hr : -2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1)
  · rw [if_pos hr, toInt_ofInt_inR hW hr]
    by_cases ha : a < 0
    · rw [if_pos ha, if_neg (by omega)]
    · rw [if_neg ha]
      by_cases haL : a < L
      · rw [if_pos ⟨by omega, haL⟩, hws _ (by omega)]
      · rw [if_neg (by omega), hbeyond _ (by omega)]; simp
  · rw [if_neg hr]
    have h2 : (0 : ℤ) < 2 ^ (W - 1) := by positivity
    have hL' : (L : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hL
    by_cases ha : a < 0
    · rw [if_pos ha]; split_ifs <;> rfl
    · rw [if_neg ha, hbeyond _ (by omega)]; split_ifs <;> simp

end ChenCapacityTerminals.Exact.HV


end


