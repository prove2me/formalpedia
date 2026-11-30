-- Prove2me | Definitions.hex_68.hex_6c.Def_CCT_SPC_U12
-- name    : CCT_SPC_U12
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:47.913349+00:00
-- url     : https://prove2.me/theorems/686ce783-8505-54f0-942c-333cf0ea6834
-- title:
--   Schedule-and-packing word program, support unit 12
-- statement:
--   Support unit 12 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPV1`, `SPV2`, `SPV3`, `SPV4`, `SPV5`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_48.hex_cc.Def_CCT_SPB_U0

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV TrulySubcubicAPSP

def spv_prog (PT : List Instr) : WordProgram := PT.map WordInstruction.scalar

theorem spv_get (PT : List Instr) (pc : ℕ) (i : Instr) (h : PT.getD pc .reject = i)
    (hl : pc < PT.length) : (spv_prog PT)[pc]? = some (.scalar i) := by
  unfold spv_prog
  rw [List.getElem?_map, List.getElem?_eq_getElem hl]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] at h
  simp only [Option.getD_some] at h
  rw [h]; rfl

theorem spv_wordRun {W : ℕ} (O : IntegerQuery → IntegerAnswer) (PT : List Instr) :
    ∀ (t pc : ℕ) (m out : ℤ → BitVec W), exec PT t pc m = some (true, out) →
      ∃ t', t' ≤ t ∧ WordRun (spv_prog PT) O pc m t' [] out := by
  intro t
  induction t with
  | zero => intro pc m out h; simp [exec] at h
  | succ t ih =>
    intro pc m out h
    by_cases hl : pc < PT.length
    · have hg := spv_get PT pc (PT.getD pc .reject) rfl hl
      generalize hi : PT.getD pc .reject = i at hg
      cases i with
      | one a =>
        simp only [exec, hi] at h
        obtain ⟨t', ht, R⟩ := ih _ _ _ h
        exact ⟨t' + 1, by omega, WordRun.scalar _ _ _ _ _ _ _ _ hg rfl R⟩
      | add a b c =>
        simp only [exec, hi] at h
        obtain ⟨t', ht, R⟩ := ih _ _ _ h
        exact ⟨t' + 1, by omega, WordRun.scalar _ _ _ _ _ _ _ _ hg rfl R⟩
      | sub a b c =>
        simp only [exec, hi] at h
        obtain ⟨t', ht, R⟩ := ih _ _ _ h
        exact ⟨t' + 1, by omega, WordRun.scalar _ _ _ _ _ _ _ _ hg rfl R⟩
      | mul a b c =>
        simp only [exec, hi] at h
        obtain ⟨t', ht, R⟩ := ih _ _ _ h
        exact ⟨t' + 1, by omega, WordRun.scalar _ _ _ _ _ _ _ _ hg rfl R⟩
      | load a b =>
        simp only [exec, hi] at h
        obtain ⟨t', ht, R⟩ := ih _ _ _ h
        exact ⟨t' + 1, by omega, WordRun.scalar _ _ _ _ _ _ _ _ hg rfl R⟩
      | store a b =>
        simp only [exec, hi] at h
        obtain ⟨t', ht, R⟩ := ih _ _ _ h
        exact ⟨t' + 1, by omega, WordRun.scalar _ _ _ _ _ _ _ _ hg rfl R⟩
      | bltz a l =>
        simp only [exec, hi] at h
        obtain ⟨t', ht, R⟩ := ih _ _ _ h
        exact ⟨t' + 1, by omega, WordRun.scalar _ _ _ _ _ _ _ _ hg rfl R⟩
      | accept =>
        simp only [exec, hi, Option.some.injEq, Prod.mk.injEq, true_and] at h
        subst h
        exact ⟨1, by omega, WordRun.halt _ _ hg⟩
      | reject => simp only [exec, hi] at h; simp at h
    · have : PT.getD pc .reject = .reject := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      simp only [exec, this] at h; simp at h

end ChenCapacityTerminals.Exact.SP.SPV


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.SP.SPV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def spv_F (W : ℕ) (ws : List ℤ) : St W :=
  ⟨fun x => if x = wMODE then BitVec.ofInt W (ws.getD 2 0) else 0, fun _ _ => 0,
    fun j => BitVec.ofInt W (ws.getD j 0)⟩

theorem spv_loadWord_F (ws : List ℤ) (k : ℕ) :
    loadWord false (spv_F W ws) k = BitVec.ofInt W (ws.getD k 0) := by
  unfold loadWord
  split_ifs with h
  · subst h; simp [spv_F]
  · simp [spv_F, srcIdx]

def spv_body : List HS :=
  [.eget dIN lS, .mov dKEY lI, dset I0, .add lI lI lONE, .add lS lS lONE, .add lC lC lONE]

def spv_load : HS := .loop lC (seqs spv_body)

def spv_LI (ws : List ℤ) (w0 len : ℕ) (A0 : St W) (k : ℕ) (A : St W) (N : ℕ) : Prop :=
  ChenCapacityTerminals.Exact.HV.DInv I0 A (LoadMap false (spv_F W ws) k) N ∧ N ≤ k ∧ A.v lONE = 1 ∧
  A.v lI = BitVec.ofNat W k ∧ A.v lS = BitVec.ofNat W (w0 + k) ∧
  (A.v lC).toInt = (k : ℤ) - len ∧ WFrame A0 A

theorem spv_WF_setv {A0 A : St W} (h : WFrame A0 A) (x : Fin NV) (hx : x.val < 32)
    (h29 : x ≠ I1.kv) (w : BitVec W) : WFrame A0 (A.setv x w) := by
  obtain ⟨f1, f2, f3, f4⟩ := h
  refine ⟨fun y hy => ?_, by simp [Ne.symm h29, f2], fun t ht => f3 t ht, f4⟩
  have : y ≠ x := fun e => by rw [e] at hy; omega
  simp [this, f1 y hy]

abbrev spv_cost (len : ℕ) : ℕ := 1 + (2 + (wl_G len + 50 + (1 + (1 + (1 + 0)))))

theorem spv_step (hW1 : 1 ≤ W) (ws : List ℤ) (w0 len : ℕ) (A0 : St W)
    (hwin : Win W (8 * len + 8)) (hw0 : w0 + len < 2 ^ (W - 1))
    (he : ∀ j < len, A0.e (w0 + j) = BitVec.ofInt W (ws.getD j 0))
    (k : ℕ) (hk : k < len) (A : St W) (N : ℕ) (h : spv_LI ws w0 len A0 k A N) :
    wl_RP O (seqs spv_body) A N (spv_cost len) (spv_LI ws w0 len A0 (k + 1)) := by
  obtain ⟨hD, hN, h1, hI, hS, hC, hF⟩ := h
  have hlt : w0 + k < 2 ^ (W - 1) := by omega
  have hpi : (A.v lS).toInt = ((w0 + k : ℕ) : ℤ) := by rw [hS, wl_toInt_ofNat hW1 hlt]
  have hnat : A.nat lS = w0 + k := by simp only [St.nat, hpi]; omega
  refine wl_RP.step (HExec.eget dIN lS A (by rw [hpi]; omega))
    (wl_RP.step (HExec.mov dKEY lI _) ?_)
  refine wl_dset hW1 hwin hk (vm_dinv_setv (vm_dinv_setv hD _ (by decide) _) _ (by decide) _) hN
    ?_ ?_ ?_
  · simp [show lI ≠ dIN by decide, hI]
  · simp [show dIN ≠ dKEY by decide, hnat, spv_loadWord_F, hF.2.2.2, he k hk]
  · intro A' N' hD' hN' hDF
    have hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → A'.v x = A.v x := by
      intro x hx hx0
      rw [hDF.1 x hx hx0]
      simp [(wl_small_ne x hx).1, (wl_small_ne x hx).2]
    have hF' : WFrame A0 A' :=
      wl_WF_of hF hv (fun t ht => by rw [hDF.2.1 t ht]; rfl) (by rw [hDF.2.2.1]; rfl)
    have e1 : A'.v lONE = 1 := by rw [hv lONE (by decide) (by decide)]; exact h1
    have eI : A'.v lI = BitVec.ofNat W k := by rw [hv lI (by decide) (by decide)]; exact hI
    have eS : A'.v lS = BitVec.ofNat W (w0 + k) := by rw [hv lS (by decide) (by decide)]; exact hS
    have eC : (A'.v lC).toInt = (k : ℤ) - len := by rw [hv lC (by decide) (by decide)]; exact hC
    refine wl_RP.step (HExec.add _ _ _ _) (wl_RP.step (HExec.add _ _ _ _)
      (wl_RP.step (HExec.add _ _ _ _) (wl_RP.nil ⟨?_, hN', ?_, ?_, ?_, ?_, ?_⟩)))
    · exact vm_dinv_setv (vm_dinv_setv (vm_dinv_setv hD' _ (by decide) _) _ (by decide) _) _
        (by decide) _
    · simp [show lONE ≠ lC by decide, show lONE ≠ lS by decide, show lONE ≠ lI by decide, e1]
    · simp [show lI ≠ lC by decide, show lI ≠ lS by decide, eI, e1]
      exact wl_ofNat_succ k
    · simp [show lS ≠ lC by decide, show lONE ≠ lI by decide, show lS ≠ lI by decide,
        show lONE ≠ lS by decide, eS, e1]
      rw [← Nat.add_assoc]; exact wl_ofNat_succ _
    · simp only [St.setv_v, if_pos rfl, show lC ≠ lS by decide, show lC ≠ lI by decide,
        show lONE ≠ lS by decide, show lONE ≠ lI by decide, if_false, if_true, eC, e1]
      rw [wl_toInt_succ hW1 eC (by omega)]; push_cast; ring
    · exact spv_WF_setv (spv_WF_setv (spv_WF_setv hF' _ (by decide) (by decide) _) _ (by decide)
        (by decide) _) _ (by decide) (by decide) _

theorem spv_load_run (hW1 : 1 ≤ W) (ws : List ℤ) (w0 len : ℕ) (A0 : St W)
    (hwin : Win W (8 * len + 8)) (hw0 : w0 + len < 2 ^ (W - 1))
    (he : ∀ j < len, A0.e (w0 + j) = BitVec.ofInt W (ws.getD j 0))
    (A : St W) (h : spv_LI ws w0 len A0 0 A 0) :
    ∃ t A' N, HExec O spv_load A t [] A' ∧ spv_LI ws w0 len A0 len A' N ∧
      t + 0 ≤ len * (spv_cost len + 5) + 5 + cIns * isum N := by
  obtain ⟨t, A', N', E, p, ht⟩ :=
    wl_loop (O := O) lC (seqs spv_body) len (spv_cost len) (spv_LI ws w0 len A0)
      (fun k A N _ h => h.2.2.2.2.2.1)
      (fun k hk A N h => spv_step hW1 ws w0 len A0 hwin hw0 he k hk A N h) A 0 h
  refine ⟨t, A', N', E, p, ?_⟩
  have : isum 0 = 0 := rfl
  rw [this] at ht; omega

end ChenCapacityTerminals.Exact.SP.SPV


end

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SP.SPV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SPI
  TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def spv_c1 : List HS :=
  [ .mov lS bW0, .mov lT bLEN, .mov lU bN, .mov vQB bQB, .eset vQB wN, .setc lONE 1,
    .add lV vQB lONE, .eset lV wL, .add vQB lV lONE, .mov wN lU, .mov wL lT, .setc I0.kv 0 ]

def spv_pre : List HS :=
  [ seqs spv_c1, dreset I0, .setc I1.kv 0, dreset I1, .setc lI 0, .setc lC 0, .sub lC lC lT ]

def spv_c2 : List HS :=
  [ .setc lONE 1, .sub lV vQB lONE, .sub lS lV lONE, .eget wN lS, .eget wL lV, .setc lU 0,
    .eset lS lU, .eset lV lU ]

def spv_post : List HS := [ seqs spv_c2, dreset I0, dreset I1 ]

def spv_run (PT : List Instr) : List HS :=
  [ .setc vPC 0, .setc vRUN (-1), .setc ChenCapacityTerminals.Exact.HV.vONE 1, vmLoop (spv_prog PT) ]

def bbCall (PT : List Instr) : HS :=
  seqs [ seqs spv_pre, spv_load, seqs (spv_run PT), extract aTF, seqs spv_post ]

theorem spv_toInt_nat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := toInt_ofNat_small hW hk

@[simp] theorem spv_succ (a : ℕ) : BitVec.ofNat W a + 1#W = BitVec.ofNat W (a + 1) := by
  rw [← BitVec.ofNat_add]

theorem spv_ne_lo (x : Fin NV) (hx : 32 ≤ x.val) (k : Fin NV) (hk : k.val < 32) : x ≠ k :=
  fun e => by subst e; omega

theorem spv_cC : cC 0 + cC 1 + cC (-1) ≤ 30 := by decide

theorem spv_c1_run (hW : 1 ≤ W) (B : St W) (w0 len n QB : ℕ)
    (h16 : B.v bW0 = BitVec.ofNat W w0) (h17 : B.v bLEN = BitVec.ofNat W len)
    (h18 : B.v bN = BitVec.ofNat W n) (h19 : B.v bQB = BitVec.ofNat W QB)
    (hQB : QB + 2 < 2 ^ (W - 1)) :
    ∃ t B1, HExec O (seqs spv_c1) B t [] B1 ∧ B1.v I0.kv = 0 ∧ B1.v lONE = 1 ∧
      B1.v lS = BitVec.ofNat W w0 ∧ B1.v lT = BitVec.ofNat W len ∧
      B1.v vQB = BitVec.ofNat W (QB + 2) ∧ B1.v wN = BitVec.ofNat W n ∧
      B1.v wL = BitVec.ofNat W len ∧
      (∀ x : Fin NV, 32 ≤ x.val → x ≠ vQB → x ≠ wN → x ≠ wL → B1.v x = B.v x) ∧
      B1.a = B.a ∧
      (∀ j, B1.e j = if j = QB + 1 then B.v wL else if j = QB then B.v wN else B.e j) ∧
      t ≤ 100 := by
  have q0 : (BitVec.ofNat W QB).toInt = QB := spv_toInt_nat hW (by omega)
  have q1 : (BitVec.ofNat W (QB + 1)).toInt = (QB + 1 : ℕ) := spv_toInt_nat hW (by omega)
  simp only [bW0, bLEN, bN, bQB] at h16 h17 h18 h19
  have E := HExec.seqs_cons (HExec.mov lS bW0 B) (HExec.seqs_cons (HExec.mov lT bLEN _)
    (HExec.seqs_cons (HExec.mov lU bN _) (HExec.seqs_cons (HExec.mov vQB bQB _)
    (HExec.seqs_cons (HExec.eset vQB wN _ ?_)
    (HExec.seqs_cons (HExec.setc lONE 1 _) (HExec.seqs_cons (HExec.add lV vQB lONE _)
    (HExec.seqs_cons (HExec.eset lV wL _ ?_)
    (HExec.seqs_cons (HExec.add vQB lV lONE _) (HExec.seqs_cons (HExec.mov wN lU _)
    (HExec.seqs_cons (HExec.mov wL lT _) (HExec.seqs_cons (HExec.setc I0.kv 0 _)
    (HExec.seqs_nil (O := O) _))))))))))))
  · refine ⟨_, _, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
    all_goals simp [lS, lT, lU, vQB, lONE, lV, wN, wL, I0, bW0, bLEN, bN, bQB, h16, h17, h18, h19,
      St.nat, q0, q1]
    · clear E
      intro x hx h1 h2 h3
      simp only [spv_ne_lo x hx 28 (by decide), spv_ne_lo x hx 24 (by decide),
        spv_ne_lo x hx 26 (by decide), spv_ne_lo x hx 27 (by decide), spv_ne_lo x hx 30 (by decide),
        spv_ne_lo x hx 31 (by decide), h1, h2, h3, if_false]
    · have := spv_cC; omega
  · simp [lS, lT, lU, vQB, lONE, lV, wN, wL, I0, bW0, bLEN, bN, bQB, h16, h17, h18, h19, q0, q1]
  · simp [lS, lT, lU, vQB, lONE, lV, wN, wL, I0, bW0, bLEN, bN, bQB, h16, h17, h18, h19, q0, q1]
    omega

theorem spv_ne_lo' (x : Fin NV) (hx : 32 ≤ x.val) : x ≠ I0.kv ∧ x ≠ I1.kv :=
  ⟨spv_ne_lo x hx _ (by decide), spv_ne_lo x hx _ (by decide)⟩

theorem spv_pre_run (hW : 1 ≤ W) (B : St W) (w0 len n QB : ℕ)
    (h16 : B.v bW0 = BitVec.ofNat W w0) (h17 : B.v bLEN = BitVec.ofNat W len)
    (h18 : B.v bN = BitVec.ofNat W n) (h19 : B.v bQB = BitVec.ofNat W QB)
    (hQB : QB + 2 < 2 ^ (W - 1)) (hlen : len < 2 ^ (W - 1)) (hw4 : Win W 4)
    (hc0 : ∀ i, B.a I0.oc i = 0) (hc1 : ∀ i, B.a I1.oc i = 0) :
    ∃ t B1, HExec O (seqs spv_pre) B t [] B1 ∧ ChenCapacityTerminals.Exact.HV.DInv I0 B1 (fun _ => 0) 0 ∧
      ChenCapacityTerminals.Exact.HV.DInv I1 B1 (fun _ => 0) 0 ∧ B1.v lONE = 1 ∧ B1.v lI = BitVec.ofNat W 0 ∧
      B1.v lS = BitVec.ofNat W (w0 + 0) ∧ (B1.v lC).toInt = ((0 : ℕ) : ℤ) - len ∧
      B1.v vQB = BitVec.ofNat W (QB + 2) ∧ B1.v wN = BitVec.ofNat W n ∧
      B1.v wL = BitVec.ofNat W len ∧
      (∀ x : Fin NV, 32 ≤ x.val → x ≠ vQB → x ≠ wN → x ≠ wL → B1.v x = B.v x) ∧
      (∀ t : Fin NA, 16 ≤ t.val → B1.a t = B.a t) ∧
      (∀ j, B1.e j = if j = QB + 1 then B.v wL else if j = QB then B.v wN else B.e j) ∧
      t ≤ 1000 := by
  obtain ⟨t1, B1, E1, k1, o1, s1, l1, q1, n1, L1, v1, a1, e1, ht1⟩ :=
    spv_c1_run (O := O) hW B w0 len n QB h16 h17 h18 h19 hQB
  obtain ⟨t2, B2, E2, ⟨d0, f0⟩, ht2⟩ :=
    dreset_fresh (O := O) I0 I0_good k1 (fun i => by rw [a1]; exact hc0 i) hw4
  set B3 := B2.setv I1.kv (BitVec.ofInt W 0) with hB3
  have hc1' : ∀ i, B3.a I1.oc i = 0 := fun i => by
    rw [hB3, St.setv_a, f0.2.1 _ (by decide), a1]; exact hc1 i
  obtain ⟨t4, B4, E4, ⟨d1, f1⟩, ht4⟩ :=
    dreset_fresh (O := O) I1 I1_good (by simp [hB3]) hc1' hw4
  have d0' : ChenCapacityTerminals.Exact.HV.DInv I0 B4 (fun _ => 0) 0 :=
    vm_dinv_other10 (vm_dinv_setv d0 _ (by decide) _) f1
  have hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → x ≠ I1.kv → B4.v x = B1.v x := by
    intro x hx h0 h1
    rw [f1.1 x hx h1, hB3, St.setv_v, if_neg h1, f0.1 x hx h0]
  have ha : ∀ t : Fin NA, 16 ≤ t.val → B4.a t = B1.a t := by
    intro t ht
    rw [f1.2.1 t (fun hm => by have := I1_arrs_lt t hm; omega), hB3, St.setv_a,
      f0.2.1 t (fun hm => by have := I0_arrs_lt t hm; omega)]
  have he : B4.e = B1.e := by rw [f1.2.2.1, hB3, St.setv_e, f0.2.2.1]
  have hT : B4.v lT = BitVec.ofNat W len := by rw [hv lT (by decide) (by decide) (by decide), l1]
  have E := HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons (HExec.setc I1.kv 0 B2)
    (HExec.seqs_cons E4 (HExec.seqs_cons (HExec.setc lI 0 B4) (HExec.seqs_cons (HExec.setc lC 0 _)
    (HExec.seqs_cons (HExec.sub lC lC lT _) (HExec.seqs_nil (O := O) _)))))))
  refine ⟨_, _, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact vm_dinv_setv (vm_dinv_setv (vm_dinv_setv d0' _ (by decide) _) _ (by decide) _) _
      (by decide) _
  · exact vm_dinv_setv (vm_dinv_setv (vm_dinv_setv d1 _ (by decide) _) _ (by decide) _) _
      (by decide) _
  · simp [show lONE ≠ lC by decide, show lONE ≠ lI by decide,
      hv lONE (by decide) (by decide) (by decide), o1]
  · simp [show lI ≠ lC by decide]
  · simp [show lS ≠ lC by decide, show lS ≠ lI by decide,
      hv lS (by decide) (by decide) (by decide), s1]
  · simp only [St.setv_v, ↓reduceIte, show lT ≠ lC by decide, show lT ≠ lI by decide, if_false, hT]
    rw [wl_neg_toInt hW hlen]; simp
  · simp [show vQB ≠ lC by decide, show vQB ≠ lI by decide,
      hv vQB (by decide) (by decide) (by decide), q1]
  · simp [show wN ≠ lC by decide, show wN ≠ lI by decide,
      hv wN (by decide) (by decide) (by decide), n1]
  · simp [show wL ≠ lC by decide, show wL ≠ lI by decide,
      hv wL (by decide) (by decide) (by decide), L1]
  · intro x hx h1 h2 h3
    have c1 : x ≠ lC := spv_ne_lo x hx _ (by decide)
    have c2 : x ≠ lI := spv_ne_lo x hx _ (by decide)
    simp only [St.setv_v, c1, c2, if_false]
    rw [hv x (by omega) (spv_ne_lo' x hx).1 (spv_ne_lo' x hx).2]; exact v1 x hx h1 h2 h3
  · intro t ht; simp only [St.setv_a]; rw [ha t ht, a1]
  · intro j; simp only [St.setv_e]; rw [he]; exact e1 j
  · have := spv_cC; have : cRes = 200 := rfl; omega

@[simp] theorem spv_pred1 (a : ℕ) : BitVec.ofNat W (a + 1) - 1#W = BitVec.ofNat W a := by
  rw [← spv_succ a, BitVec.add_sub_cancel]

@[simp] theorem spv_pred2 (a : ℕ) : BitVec.ofNat W (a + 2) - 1#W = BitVec.ofNat W (a + 1) := by
  rw [← spv_succ (a + 1), BitVec.add_sub_cancel]

theorem spv_oc_zero {I : DI} {A : St W} (h : ChenCapacityTerminals.Exact.HV.DInv I A (fun _ => 0) 0) (i : ℕ) : A.a I.oc i = 0 := by
  obtain ⟨L, hL⟩ := h; rw [hL.2.1 i]; simp

theorem spv_c2_run (hW : 1 ≤ W) (B : St W) (QB : ℕ) (hq : B.v vQB = BitVec.ofNat W (QB + 2))
    (hQB : QB + 2 < 2 ^ (W - 1)) :
    ∃ t B1, HExec O (seqs spv_c2) B t [] B1 ∧ B1.v wN = B.e QB ∧
      B1.v wL = B.e (QB + 1) ∧
      (∀ x : Fin NV, 23 ≤ x.val → x ≠ lONE → x ≠ lV → x ≠ lS → x ≠ wN → x ≠ wL → x ≠ lU →
        B1.v x = B.v x) ∧ B1.a = B.a ∧
      (∀ j, B1.e j = if j = QB + 1 then 0 else if j = QB then 0 else B.e j) ∧ t ≤ 100 := by
  have q0 : (BitVec.ofNat W QB).toInt = QB := spv_toInt_nat hW (by omega)
  have q1 : (BitVec.ofNat W (QB + 1)).toInt = (QB + 1 : ℕ) := spv_toInt_nat hW (by omega)
  simp only [vQB] at hq
  have E := HExec.seqs_cons (HExec.setc lONE 1 B) (HExec.seqs_cons (HExec.sub lV vQB lONE _)
    (HExec.seqs_cons (HExec.sub lS lV lONE _) (HExec.seqs_cons (HExec.eget wN lS _ ?_)
    (HExec.seqs_cons (HExec.eget wL lV _ ?_) (HExec.seqs_cons (HExec.setc lU 0 _)
    (HExec.seqs_cons (HExec.eset lS lU _ ?_) (HExec.seqs_cons (HExec.eset lV lU _ ?_)
    (HExec.seqs_nil (O := O) _))))))))
  · refine ⟨_, _, E, ?_, ?_, ?_, rfl, ?_, ?_⟩
    all_goals simp [lS, lU, vQB, lONE, lV, wN, wL, hq, St.nat, q0, q1]
    · clear E
      intro x hx h1 h2 h3 h4 h5 h6
      simp only [h1, h2, h3, h4, h5, h6, if_false]
    · have := spv_cC; omega
  all_goals simp [lS, lU, vQB, lONE, lV, wN, wL, hq, St.nat, q0, q1]
  all_goals omega

theorem spv_post_run (hW : 1 ≤ W) (B : St W) (QB N0 N1 : ℕ) (M0 M1 : BitVec W → BitVec W)
    (hq : B.v vQB = BitVec.ofNat W (QB + 2)) (hQB : QB + 2 < 2 ^ (W - 1))
    (d0 : ChenCapacityTerminals.Exact.HV.DInv I0 B M0 N0) (d1 : ChenCapacityTerminals.Exact.HV.DInv I1 B M1 N1) (hw0 : Win W (Nat.size N0 + 4))
    (hw1 : Win W (Nat.size N1 + 4)) :
    ∃ t B1, HExec O (seqs spv_post) B t [] B1 ∧ B1.v wN = B.e QB ∧
      B1.v wL = B.e (QB + 1) ∧
      (∀ x : Fin NV, 32 ≤ x.val → x ≠ wN → x ≠ wL → B1.v x = B.v x) ∧
      (∀ t : Fin NA, 16 ≤ t.val → B1.a t = B.a t) ∧
      (∀ j, B1.e j = if j = QB + 1 then 0 else if j = QB then 0 else B.e j) ∧
      (∀ i, B1.a I0.oc i = 0) ∧ (∀ i, B1.a I1.oc i = 0) ∧
      t ≤ 100 + cRes * (Nat.size N0 + 1) + cRes * (Nat.size N1 + 1) := by
  obtain ⟨t1, B1, E1, n1, l1, v1, a1, e1, ht1⟩ := spv_c2_run (O := O) hW B QB hq hQB
  have d0' : ChenCapacityTerminals.Exact.HV.DInv I0 B1 M0 N0 := vm_dinv_congr d0 (v1 _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)) (fun t _ => by rw [a1])
  have d1' : ChenCapacityTerminals.Exact.HV.DInv I1 B1 M1 N1 := vm_dinv_congr d1 (v1 _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)) (fun t _ => by rw [a1])
  obtain ⟨t2, B2, E2, ⟨z0, f0⟩, ht2⟩ := dreset_used (O := O) I0 I0_good d0' hw0
  obtain ⟨t3, B3, E3, ⟨z1, f1⟩, ht3⟩ :=
    dreset_used (O := O) I1 I1_good (vm_dinv_other01 d1' f0) hw1
  have E : HExec O (seqs spv_post) B (t1 + (t2 + (t3 + 0))) [] B3 :=
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_nil (O := O) _)))
  have hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → x ≠ I1.kv → B3.v x = B1.v x := by
    intro x hx h0 h1; rw [f1.1 x hx h1, f0.1 x hx h0]
  refine ⟨_, _, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv wN (by decide) (by decide) (by decide), n1]
  · rw [hv wL (by decide) (by decide) (by decide), l1]
  · intro x hx h1 h2
    rw [hv x (by omega) (spv_ne_lo' x hx).1 (spv_ne_lo' x hx).2]
    exact v1 x (by omega) (spv_ne_lo x hx _ (by decide)) (spv_ne_lo x hx _ (by decide))
      (spv_ne_lo x hx _ (by decide)) h1 h2 (spv_ne_lo x hx _ (by decide))
  · intro t ht
    rw [f1.2.1 t (fun hm => by have := I1_arrs_lt t hm; omega),
      f0.2.1 t (fun hm => by have := I0_arrs_lt t hm; omega), a1]
  · intro j; rw [f1.2.2.1, f0.2.2.1]; exact e1 j
  · intro i; rw [f1.2.1 _ (by decide)]; exact spv_oc_zero z0 i
  · exact spv_oc_zero z1
  · omega

end ChenCapacityTerminals.Exact.SP.SPV


end

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SP.SPV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SPI
  TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spv_bv (hW : 1 ≤ W) (PT : List Instr) (hP : ∀ ins ∈ spv_prog PT, InsGood W ins)
    (hlenP : (spv_prog PT).length < 2 ^ (W - 1))
    (B : St W) (w0 len n QB T time : ℕ) (ws : List ℤ) (out : ℤ → BitVec W)
    (h16 : B.v bW0 = BitVec.ofNat W w0) (h17 : B.v bLEN = BitVec.ofNat W len)
    (h18 : B.v bN = BitVec.ofNat W n) (h19 : B.v bQB = BitVec.ofNat W QB)
    (hws : ws.length = len) (he : ∀ j < len, B.e (w0 + j) = BitVec.ofInt W (ws.getD j 0))
    (hwq : w0 + len ≤ QB) (hz : ∀ j, QB ≤ j → B.e j = 0) (hn : n ≤ len)
    (hc0 : ∀ i, B.a I0.oc i = 0) (hc1 : ∀ i, B.a I1.oc i = 0)
    (hrun : WordRun (spv_prog PT) O 0 (loadWords W ws) time [] out) (htime : time ≤ T)
    (hB : VBound W (len + T) (QB + 2)) :
    ∃ t B', HExec O (bbCall PT) B t [] B' ∧ (∀ v < n, B'.a aTF v = out ((len + v : ℕ) : ℤ)) ∧
      B'.e = B.e ∧ (∀ x : Fin NV, 56 ≤ x.val → B'.v x = B.v x) ∧
      (∀ t : Fin NA, 17 ≤ t.val → B'.a t = B.a t) ∧ (∀ i, B'.a I0.oc i = 0) ∧
      (∀ i, B'.a I1.oc i = 0) ∧
      t ≤ (3 * (len + T) + 10) * ((KP (spv_prog PT) + 100000) * (Nat.size (len + T) + 2) ^ 2) := by
  set Nmax := len + T with hNmax
  have hwin : Win W (8 * Nmax + 8) := hB.1
  have h31 : 2 ^ (W - 3) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQB : QB + 2 < 2 ^ (W - 1) := by have := hB.2; omega
  have hbig : 32 * (8 * Nmax + 8) + 132 ≤ 2 ^ (W - 1) := by
    have h : 100 + 32 * (8 * Nmax + 8) + 32 ≤ 2 ^ (W - 1) := hwin
    linarith
  have hlen : len < 2 ^ (W - 1) := by omega

  obtain ⟨t1, B1, E1, d0, d1, o1, i1, s1, c1, q1, n1, L1, v1, a1, e1, ht1⟩ :=
    spv_pre_run (O := O) hW B w0 len n QB h16 h17 h18 h19 hQB hlen (win_mono (by omega) hwin)
      hc0 hc1

  have he1 : ∀ j < len, B1.e (w0 + j) = BitVec.ofInt W (ws.getD j 0) := by
    intro j hj; rw [e1, if_neg (by omega), if_neg (by omega)]; exact he j hj
  obtain ⟨t2, B2, N, E2, ⟨dL, hNL, -, -, -, -, wf⟩, ht2⟩ :=
    spv_load_run (O := O) hW ws w0 len B1 (win_mono (by omega) hwin) (by omega) he1 B1
      ⟨by rw [wl_loadmap_zero]; exact d0, le_refl _, o1, i1, s1, c1,
        ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩⟩
  have d1' : ChenCapacityTerminals.Exact.HV.DInv I1 B2 (fun _ => 0) 0 :=
    vm_dinv_congr d1 wf.2.1 (fun t ht => wf.2.2.1 t (I1_arrs_ge t ht))

  set B3 := ((B2.setv vPC (BitVec.ofInt W 0)).setv vRUN (BitVec.ofInt W (-1))).setv ChenCapacityTerminals.Exact.HV.vONE
    (BitVec.ofInt W 1) with hB3
  have hq3 : B3.v vQB = BitVec.ofNat W (QB + 2) := by
    simp only [hB3, St.setv_v, show vQB ≠ ChenCapacityTerminals.Exact.HV.vONE by decide, show vQB ≠ vRUN by decide,
      show vQB ≠ vPC by decide, if_false]
    rw [wf.1 vQB (by decide), q1]
  have hqi : (B3.v vQB).toInt = ((QB + 2 : ℕ) : ℤ) := by rw [hq3, toInt_ofNat_small hW hQB]
  have hv3 : VRel B3 (loadWords W ws) 0 N 0 := by
    refine ⟨LoadMap false (spv_F W ws) len, fun _ => 0,
      vm_dinv_setv (vm_dinv_setv (vm_dinv_setv dL _ (by decide) _) _ (by decide) _) _ (by decide) _,
      vm_dinv_setv (vm_dinv_setv (vm_dinv_setv d1' _ (by decide) _) _ (by decide) _) _ (by decide) _,
      hmap_of hW false (spv_F W ws) len ws hws hlen (fun i _ => spv_loadWord_F ws i),
      ?_, ?_, ?_, ?_, ?_⟩
    · simp [hB3, show vPC ≠ ChenCapacityTerminals.Exact.HV.vONE by decide, show vPC ≠ vRUN by decide]
    · simp [hB3, show vRUN ≠ ChenCapacityTerminals.Exact.HV.vONE by decide]
    · simp [hB3]
    · rw [hqi]; omega
    · intro j hj
      rw [hqi] at hj
      simp only [hB3, St.setv_e]; rw [wf.2.2.2, e1, if_neg (by omega), if_neg (by omega)]
      exact hz j (by omega)
  obtain ⟨t3, B4, N0', N1', E3, hout, hf3, hN0, -, hNs, ht3⟩ :=
    vm_run (O := O) hW (spv_prog PT) hP hlenP Nmax (QB + 2) hB 0 _ time [] out hrun B3 N 0 hv3
      (by rw [hqi]; omega) (by omega)
  obtain ⟨M0', M1', g0, g1, gm, -, -, -⟩ := hout
  have hv4 : ∀ x : Fin NV, 56 ≤ x.val → B4.v x = B1.v x := by
    intro x hx
    have n1' : x ≠ ChenCapacityTerminals.Exact.HV.vONE := fun e => by rw [e] at hx; revert hx; decide
    have n2 : x ≠ vRUN := fun e => by rw [e] at hx; revert hx; decide
    have n3 : x ≠ vPC := fun e => by rw [e] at hx; revert hx; decide
    rw [hf3.1 x hx]
    simp only [hB3, St.setv_v, if_neg n1', if_neg n2, if_neg n3]
    exact wf.1 x (by omega)

  have hN4 : B4.v wN = BitVec.ofNat W n := by rw [hv4 wN (by decide), n1]
  have hL4 : B4.v wL = BitVec.ofNat W len := by rw [hv4 wL (by decide), L1]
  obtain ⟨t4, B5, E4, ⟨k0, ka, xf⟩, ht4⟩ :=
    extract_spec_stub W O aTF (by decide) B4 M0' N0' n len g0 hN4 hL4 (win_mono (by omega) hwin)
      (win_mono (by omega) hwin) (by omega)
  have g1' : ChenCapacityTerminals.Exact.HV.DInv I1 B5 M1' N1' := vm_dinv_congr g1 xf.2.1 (fun t ht =>
    xf.2.2.1 t (I1_arrs_ge t ht) (fun e => by have := I1_arrs_lt t ht; rw [e] at this; revert this; decide))
  have hq5 : B5.v vQB = BitVec.ofNat W (QB + 2) := by
    rw [xf.1 vQB (by decide), hf3.2.2.2, hq3]
  have hsz : ∀ k, k ≤ Nmax → Win W (Nat.size k + 4) := fun k hk =>
    win_mono (by have := Nat.size_le_size hk; have : Nat.size Nmax ≤ Nmax := Nat.size_le.mpr Nat.lt_two_pow_self; omega) hwin

  obtain ⟨t5, B6, E5, n6, l6, v6, a6, e6, z0, z1, ht5⟩ :=
    spv_post_run (O := O) hW B5 QB N0' N1' M0' M1' hq5 hQB k0 g1' (hsz N0' (by omega))
      (hsz N1' (by omega))
  have he5 : B5.e = B1.e := by rw [xf.2.2.2, hf3.2.2.1, hB3]; simp only [St.setv_e]; exact wf.2.2.2
  have ER : HExec O (seqs (spv_run PT)) B2 (cC 0 + (cC (-1) + (cC 1 + (t3 + 0)))) [] B4 :=
    HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.setc _ _ _)
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons E3 (HExec.seqs_nil _))))
  refine ⟨t1 + (t2 + ((cC 0 + (cC (-1) + (cC 1 + (t3 + 0)))) + (t4 + (t5 + 0)))), B6,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons ER (HExec.seqs_cons E4
      (HExec.seqs_cons E5 (HExec.seqs_nil _))))), ?_, ?_, ?_, ?_, z0, z1, ?_⟩
  · intro v hv
    have hvL : len + v < 2 ^ (W - 1) := by omega
    rw [a6 aTF (by decide), ka v hv, gm, vmem_inR _ _ _ ⟨by
      have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
      push_cast; omega, by exact_mod_cast hvL⟩]
    congr 1
  · funext j
    rw [e6 j, he5, e1 j]
    split_ifs <;> first | rfl | (symm; exact hz _ (by omega))
  · intro x hx
    by_cases hxN : x = wN
    · subst hxN; rw [n6, he5, e1, if_neg (by omega), if_pos rfl]
    by_cases hxL : x = wL
    · subst hxL; rw [l6, he5, e1, if_pos rfl]
    rw [v6 x (by omega) hxN hxL, xf.1 x (by omega), hv4 x hx]
    exact v1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide) hxN hxL
  · intro t ht
    rw [a6 t (by omega), xf.2.2.1 t (by omega) (fun e => by rw [e] at ht; revert ht; decide),
      hf3.2.1 t (by omega)]
    simp only [hB3, St.setv_a]; rw [wf.2.2.1 t (by omega), a1 t (by omega)]
  · have hcC := spv_cC
    set P := spv_prog PT
    set S := (Nat.size Nmax + 2) ^ 2 with hS
    set Q := (KP P + 100000) * S with hQdef
    have hQ : Q = KP P * S + 100000 * S := by rw [hQdef]; ring
    have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hsz2 : ∀ k, k ≤ Nmax → Nat.size k + 1 ≤ S ∧ (Nat.size k + 1) ^ 2 ≤ S := by
      intro k hk
      have h1 := Nat.size_le_size hk
      have h2 : (Nat.size k + 1) ^ 2 ≤ S := Nat.pow_le_pow_left (by omega) 2
      refine ⟨?_, h2⟩
      have : Nat.size k + 1 ≤ (Nat.size k + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    obtain ⟨-, aL2⟩ := hsz2 len (by omega)
    obtain ⟨b1, b2⟩ := hsz2 N0' (by omega)
    obtain ⟨c1', -⟩ := hsz2 N1' (by omega)
    have hQb : 100000 * S ≤ Q := by rw [hQ]; omega
    have p1 : len * (spv_cost len + 5) ≤ len * Q := by
      apply Nat.mul_le_mul_left
      simp only [spv_cost, wl_G, cGet]
      omega
    have p3 : time * (KP P + cFlow * S) ≤ T * Q := by
      apply Nat.mul_le_mul htime; rw [hQ]; unfold cFlow; simp only [cGet]
      have hK : KP P ≤ KP P * S := Nat.le_mul_of_pos_right _ (by omega)
      generalize KP P * S = KS at *; omega
    have p4 : cIns * (isum N0' + isum N1') ≤ Nmax * Q := by
      have a := cIns_isum_le N0'
      have a' := cIns_isum_le N1'
      have b : N0' * (4000 * (Nat.size N0' + 1)) ≤ N0' * (4000 * S) := Nat.mul_le_mul_left _ (by omega)
      have b' : N1' * (4000 * (Nat.size N1' + 1)) ≤ N1' * (4000 * S) :=
        Nat.mul_le_mul_left _ (by omega)
      have c : (N0' + N1') * (4000 * S) ≤ Nmax * Q :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.add_mul] at c; rw [Nat.mul_add]; omega
    have p5 : n * (cGet * (Nat.size N0' + 1) ^ 2 + 100) ≤ Nmax * Q := by
      apply Nat.mul_le_mul (by omega); simp only [cGet]; omega
    have p6 : 100 + cRes * (Nat.size N0' + 1) + cRes * (Nat.size N1' + 1) ≤ Q := by
      simp only [cRes]; omega
    have hsum : (3 * Nmax + 10) * Q = len * Q + T * Q + Nmax * Q + Nmax * Q + 10 * Q := by
      rw [hNmax]; ring
    rw [hsum]
    have hi0 : isum 0 = 0 := rfl
    rw [hi0] at ht3
    generalize len * Q = LQ at *
    generalize T * Q = TQ at *
    generalize Nmax * Q = NQ at *
    generalize time * (KP P + cFlow * S) = T3 at *
    generalize cIns * (isum N0' + isum N1') = I3 at *
    generalize cIns * isum N = I1 at *
    generalize len * (spv_cost len + 5) = T2 at *
    generalize n * (cGet * (Nat.size N0' + 1) ^ 2 + 100) = T4 at *
    generalize 100 + cRes * (Nat.size N0' + 1) + cRes * (Nat.size N1' + 1) = T5 at *
    omega

end ChenCapacityTerminals.Exact.SP.SPV


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.SP.SPV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SPI
  TrulySubcubicAPSP

def BBCallSpecC (PT : List TrulySubcubicAPSP.Instr) (bb : HS) : Prop :=
  ∃ cB wB : ℕ, ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (A : ISt) (w0 len n QB T ticks : ℕ)
    (ws : List ℤ) (m : ℤ → BitVec W),
    A.v bW0 = w0 → A.v bLEN = len → A.v bN = n → A.v bQB = QB →
    ws.length = len → (∀ j < len, A.e (w0 + j) = ws.getD j 0) → w0 + len ≤ QB →
    (∀ j, QB ≤ j → A.e j = 0) → n ≤ len →
    (∀ i, A.a 2 i = 0) → (∀ i, A.a 10 i = 0) →
    TrulySubcubicAPSP.exec PT ticks 0 (TrulySubcubicAPSP.loadWords W ws) = some (true, m) →
    ticks ≤ T → wB ≤ W → (wB * (len + T + QB + 2)) ^ 4 < 2 ^ (W - 4) →
    XR W O bb A (cB * (T + len + 8) * (Nat.size (T + len + 8) + 2) ^ 2) (fun tr A' =>
      tr = [] ∧ A'.e = A.e ∧ (∀ x : Fin NV, 56 ≤ x.val → A'.v x = A.v x) ∧
      (∀ t : Fin NA, 17 ≤ t.val → A'.a t = A.a t) ∧
      (∀ v < n, A'.a aTF v = (m ((len + v : ℕ) : ℤ)).toInt) ∧
      (∀ i, A'.a 2 i = 0) ∧ (∀ i, A'.a 10 i = 0))

theorem spv_ofInt_nat {W : ℕ} (k : ℕ) : BitVec.ofInt W (k : ℤ) = BitVec.ofNat W k := by simp

theorem spv_final_c (PT : List TrulySubcubicAPSP.Instr) : BBCallSpecC PT (bbCall PT) := by
  refine ⟨3 * (KP (spv_prog PT) + 100000), PMag (spv_prog PT) + 1000, ?_⟩
  intro W O A w0 len n QB T ticks ws m h16 h17 h18 h19 hws he hwq hz hn hc0 hc1 hex hT hwB hbig
  set P := spv_prog PT
  set X := len + T + QB + 2 with hX
  have hX2 : 2 ≤ X := by omega
  have hwX : (PMag P + 1000) * X ≤ ((PMag P + 1000) * X) ^ 4 :=
    Nat.le_self_pow (by norm_num) _
  have hW5 : 5 ≤ W := by
    by_contra hc
    have : W - 4 = 0 := by omega
    rw [this] at hbig
    have : 1 ≤ (PMag P + 1000) * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := Nat.one_le_pow 4 _ this
    omega
  have hW1 : 1 ≤ W := by omega
  have p41 : 2 ^ (W - 1) = 8 * 2 ^ (W - 4) := by
    rw [show W - 1 = (W - 4) + 3 by omega, pow_add]; ring
  have p43 : 2 ^ (W - 3) = 2 * 2 ^ (W - 4) := by
    rw [show W - 3 = (W - 4) + 1 by omega, pow_add]; ring
  have hlin : (PMag P + 1000) * X < 2 ^ (W - 4) := by omega
  have hX' : 1000 * X ≤ (PMag P + 1000) * X := Nat.mul_le_mul_right _ (by omega)
  have hPX : PMag P ≤ (PMag P + 1000) * X := by nlinarith
  obtain ⟨hP, hlenP⟩ := pgood (W := W) P (by omega)
  have hB : VBound W (len + T) (QB + 2) := by
    refine ⟨?_, ?_⟩
    · unfold Win; omega
    · omega
  obtain ⟨t', ht', R⟩ := spv_wordRun O PT ticks 0 (TrulySubcubicAPSP.loadWords W ws) m hex
  set B := toBV W A with hBdef
  have hv : ∀ (x : Fin NV) (k : ℕ), A.v x = k → B.v x = BitVec.ofNat W k := by
    intro x k h; simp [hBdef, toBV, h]
  obtain ⟨t, B', E, ho, hee, hvv, haa, z0, z1, htime⟩ :=
    spv_bv (O := O) hW1 PT hP hlenP B w0 len n QB T t' ws m (hv _ _ h16) (hv _ _ h17) (hv _ _ h18)
      (hv _ _ h19) hws (fun j hj => by simp [hBdef, toBV, he j hj]) hwq
      (fun j hj => by simp [hBdef, toBV, hz j hj]) hn
      (fun i => by simp [hBdef, toBV, I0, hc0 i]) (fun i => by simp [hBdef, toBV, I1, hc1 i])
      R (by omega) hB
  let A' : ISt := ⟨fun x => if 56 ≤ x.val then A.v x else (B'.v x).toInt,
    fun s k => if 17 ≤ s.val then A.a s k else (B'.a s k).toInt, A.e⟩
  have hA' : toBV W A' = B' := by
    obtain ⟨bv, ba, be⟩ := B'
    simp only [toBV, St.mk.injEq] at *
    refine ⟨funext fun x => ?_, funext fun s => funext fun k => ?_, funext fun j => ?_⟩
    · show BitVec.ofInt W (if 56 ≤ x.val then A.v x else (bv x).toInt) = bv x
      split_ifs with h
      · rw [hvv x h]; rfl
      · simp
    · show BitVec.ofInt W (if 17 ≤ s.val then A.a s k else (ba s k).toInt) = ba s k
      split_ifs with h
      · rw [haa s h]; rfl
      · simp
    · show BitVec.ofInt W (A.e j) = be j
      rw [hee]; rfl
  refine ⟨t, [], A', by unfold HExecI; rw [hA']; exact E, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have s1 : (Nat.size (len + T) + 2) ^ 2 ≤ (Nat.size (T + len + 8) + 2) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.size_le_size (show len + T ≤ T + len + 8 by omega); omega) 2
    have s2 : (3 * (len + T) + 10) * ((KP P + 100000) * (Nat.size (len + T) + 2) ^ 2) ≤
        (3 * (T + len + 8)) * ((KP P + 100000) * (Nat.size (T + len + 8) + 2) ^ 2) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ s1)
    have s3 : (3 * (T + len + 8)) * ((KP P + 100000) * (Nat.size (T + len + 8) + 2) ^ 2) =
        3 * (KP P + 100000) * (T + len + 8) * (Nat.size (T + len + 8) + 2) ^ 2 := by ring
    have ht2 : t ≤ (3 * (len + T) + 10) * ((KP P + 100000) * (Nat.size (len + T) + 2) ^ 2) :=
      htime
    show t ≤ 3 * (KP P + 100000) * (T + len + 8) * (Nat.size (T + len + 8) + 2) ^ 2
    omega
  · intro x hx; simp only [A', if_pos hx]
  · intro s hs; funext k; simp only [A', if_pos hs]
  · intro v hv'
    show (B'.a aTF v).toInt = _
    exact congrArg BitVec.toInt (ho v hv')
  · intro i; simp only [A']; rw [if_neg (by decide)]
    have := z0 i; simp only [I0] at this; rw [this]; simp
  · intro i; simp only [A']; rw [if_neg (by decide)]
    have := z1 i; simp only [I1] at this; rw [this]; simp

end ChenCapacityTerminals.Exact.SP.SPV


end


