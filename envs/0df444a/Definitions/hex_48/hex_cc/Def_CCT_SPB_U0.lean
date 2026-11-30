-- Prove2me | Definitions.hex_48.hex_cc.Def_CCT_SPB_U0
-- name    : CCT_SPB_U0
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:47:15.231459+00:00
-- url     : https://prove2.me/theorems/48cc7743-c844-591e-bbb6-9a615d12eadd
-- title:
--   Schedule-and-packing word program, support unit 0
-- statement:
--   Support unit 0 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `Wrap3`, `RevLemmas`, `Wrap4`, `Wrap5`, `Wrap6`, `Wrap7` and others: abstract schedule definitions, interface propositions, the integer-view Hoare logic, phase programs (preprocessing, black-box terminal call, probes, conditioning test, batch levels, joint-query blocks, final output) and their correctness, resource and word-size proofs.
--
--   **Formalization Note** Each module is wrapped in its own `section`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_81.hex_ea.Def_CCT_SP_U1
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_72.hex_92.Def_ChenCapacityTerminals_Exact_RootedHeadline

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def header : HS :=
  seqs [ .setc fP 0, .eget wN fP, .setc fP 1, .eget wM fP, .setc fP 2, .eget fT fP,
    .setc fC 3, .mul fH fC wM, .add wL fH fC, dreset I0, dreset I1, .setc fONE 1,
    .sub fD fT fONE ]

def pass (rev : Bool) (arr : Fin NA) (P : WordProgram) : HS :=
  seqs [loadIn rev, runVM P, extract arr]

def globalB (P : WordProgram) : HS :=
  seqs [ .setc wMODE 1, pass false aX P, dreset I0, dreset I1, pass true aY P, finishG ]

def rootedB (P : WordProgram) : HS :=
  seqs [ .mov wMODE fT, pass false aX P, finishR ]

def wrap (P : WordProgram) : HS :=
  seqs [ header, .ite fD (globalB P) (rootedB P) ]

def initSt (W : ℕ) (ws : List ℤ) : St W :=
  ⟨fun _ => 0, fun _ _ => 0, fun j => BitVec.ofInt W (ws.getD j 0)⟩

theorem initSt_rep (ws : List ℤ) : Rep (loadWords W ws) (initSt W ws) := by
  refine ⟨fun x => ?_, fun t k => ?_, fun n => ?_⟩
  · simp only [loadWords, initSt]; rw [if_pos (by unfold vaddr; omega)]
  · simp only [loadWords, initSt]; rw [if_pos (by unfold aaddr; omega)]
  · simp only [loadWords, initSt]; rw [if_neg (by omega)]; simp

theorem toInt_nat_small (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofInt W (k : ℤ)).toInt = k := by
  rw [BitVec.ofInt_natCast]; exact toInt_ofNat_small hW hk

theorem dreset_used (I : DI) (hI : I.Good) {A : St W} {M : BitVec W → BitVec W} {N : ℕ}
    (h : DInv I A M N) (hw : Win W (Nat.size N + 4)) :
    Runs O (dreset I) A (cRes * (Nat.size N + 1))
      (fun A' => DInv I A' (fun _ => 0) 0 ∧ DFrame I A A') := by
  obtain ⟨L, hL⟩ := h
  refine dreset_spec_stub W O I hI A (Nat.size N) hL.1 (fun i hi => ?_) hw
  rw [hL.2.1 i, if_neg]; simp only [Bool.not_eq_true]
  apply Nat.testBit_eq_false_of_lt
  exact lt_of_lt_of_le (Nat.lt_size_self N) (Nat.pow_le_pow_right (by norm_num) hi)

theorem dreset_fresh (I : DI) (hI : I.Good) {A : St W} (hk : A.v I.kv = 0)
    (ho : ∀ i, A.a I.oc i = 0) (hw : Win W 4) :
    Runs O (dreset I) A (cRes * 1)
      (fun A' => DInv I A' (fun _ => 0) 0 ∧ DFrame I A A') := by
  refine dreset_spec_stub W O I hI A 0 (by rw [hk]; simp) (fun i _ => ho i) (by simpa using hw)

theorem whdr (hW : 3 ≤ W) (ws : List ℤ) (n m c : ℕ) (h0 : ws.getD 0 0 = n)
    (h1 : ws.getD 1 0 = m) (h2 : ws.getD 2 0 = c) (hn : n < 2 ^ (W - 1))
    (hm : 3 + 3 * m < 2 ^ (W - 1)) (hc : c < 2 ^ (W - 1)) (hw4 : Win W 4) :
    ∃ t A1, HExec O header (initSt W ws) t [] A1 ∧ DInv I0 A1 (fun _ => 0) 0 ∧
      DInv I1 A1 (fun _ => 0) 0 ∧ A1.v wN = BitVec.ofNat W n ∧ A1.v wM = BitVec.ofNat W m ∧
      A1.v wL = BitVec.ofNat W (3 + 3 * m) ∧ A1.v fT = BitVec.ofNat W c ∧
      ((A1.v fD).toInt < 0 ↔ c = 0) ∧ A1.e = (initSt W ws).e ∧
      (∀ t : Fin NA, 16 ≤ t.val → A1.a t = (initSt W ws).a t) ∧ t ≤ 1000 := by
  have hW1 : 1 ≤ W := by omega
  have hp : 4 ≤ 2 ^ (W - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have t0 : (BitVec.ofInt W ((0 : ℕ) : ℤ)).toInt = 0 := toInt_nat_small hW1 (by omega)
  have t1 : (BitVec.ofInt W ((1 : ℕ) : ℤ)).toInt = 1 := toInt_nat_small hW1 (by omega)
  have t2 : (BitVec.ofInt W ((2 : ℕ) : ℤ)).toInt = 2 := toInt_nat_small hW1 (by omega)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at t0 t1 t2
  have t1' : (BitVec.ofNat W 1).toInt = 1 := by
    have := toInt_ofNat_small hW1 (show 1 < 2 ^ (W - 1) by omega); simpa using this
  have t2' : (BitVec.ofNat W 2).toInt = 2 := by
    have := toInt_ofNat_small hW1 (show 2 < 2 ^ (W - 1) by omega); simpa using this
  rw [List.getD_eq_getElem?_getD] at h0 h1 h2
  set A0 := initSt W ws with hA0
  set B1 := A0.setv fP (BitVec.ofInt W 0)
  set B2 := B1.setv wN (B1.e (B1.nat fP))
  set B3 := B2.setv fP (BitVec.ofInt W 1)
  set B4 := B3.setv wM (B3.e (B3.nat fP))
  set B5 := B4.setv fP (BitVec.ofInt W 2)
  set B6 := B5.setv fT (B5.e (B5.nat fP))
  set B7 := B6.setv fC (BitVec.ofInt W 3)
  set B8 := B7.setv fH (B7.v fC * B7.v wM)
  set B9 := B8.setv wL (B8.v fH + B8.v fC)
  have v2 : B2.v wN = BitVec.ofNat W n := by
    simp [B2, B1, St.nat, hA0, initSt, t0, h0, fP, wN, List.getD_eq_getElem?_getD]
  have v4 : B4.v wM = BitVec.ofNat W m := by
    simp [B4, B3, B2, B1, St.nat, hA0, initSt, t1, t1', h1, fP, wM, wN, List.getD_eq_getElem?_getD]
  have v6 : B6.v fT = BitVec.ofNat W c := by
    simp [B6, B5, B4, B3, B2, B1, St.nat, hA0, initSt, t2, t2', h2, fP, wM, wN, fT,
      List.getD_eq_getElem?_getD]
  have v9 : B9.v wL = BitVec.ofNat W (3 + 3 * m) := by
    have c7 : B7.v fC = BitVec.ofInt W 3 := by simp [B7]
    have m7 : B7.v wM = BitVec.ofNat W m := by rw [← v4]; simp [B7, B6, B5, fC, wM, fT, fP]
    have h8 : B8.v fH = B7.v fC * B7.v wM := by simp [B8]
    have c8 : B8.v fC = B7.v fC := by simp [B8, fH, fC]
    have this : B8.v fH + B8.v fC = BitVec.ofInt W 3 * BitVec.ofNat W m + BitVec.ofInt W 3 := by
      rw [h8, c8, c7, m7]
    have e9 : B9.v wL = B8.v fH + B8.v fC := by simp [B9]
    rw [e9, this, show BitVec.ofInt W 3 = BitVec.ofNat W 3 by simp, ← BitVec.ofNat_mul,
      ← BitVec.ofNat_add]
    congr 1; ring
  have E9 : HExec O (seqs [ .setc fP 0, .eget wN fP, .setc fP 1, .eget wM fP, .setc fP 2,
      .eget fT fP, .setc fC 3, .mul fH fC wM, .add wL fH fC]) A0
      (cC 0 + (1 + (cC 1 + (1 + (cC 2 + (1 + (cC 3 + (1 + (1 + 0))))))))) [] B9 :=
    HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B1, t0]))
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B3, t1, t1']))
        (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B5, t2, t2']))
          (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.mul _ _ _ _)
            (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))))))
  have k9 : ∀ x : Fin NV, x.val < 32 → B9.v x = 0 := by
    intro x hx
    have n1 : x ≠ fP := fun e => by rw [e] at hx; revert hx; decide
    have n2 : x ≠ wN := fun e => by rw [e] at hx; revert hx; decide
    have n3 : x ≠ wM := fun e => by rw [e] at hx; revert hx; decide
    have n4 : x ≠ fT := fun e => by rw [e] at hx; revert hx; decide
    have n5 : x ≠ fC := fun e => by rw [e] at hx; revert hx; decide
    have n6 : x ≠ fH := fun e => by rw [e] at hx; revert hx; decide
    have n7 : x ≠ wL := fun e => by rw [e] at hx; revert hx; decide
    simp [B9, B8, B7, B6, B5, B4, B3, B2, B1, hA0, initSt, St.setv_v, n1, n2, n3, n4, n5, n6, n7]
  have a9 : ∀ t : Fin NA, ∀ i, B9.a t i = 0 := by
    intro t i; simp [B9, B8, B7, B6, B5, B4, B3, B2, B1, hA0, initSt]
  obtain ⟨t10, B10, E10, ⟨d0, df0⟩, ht10⟩ :=
    dreset_fresh (O := O) I0 I0_good (k9 _ (by decide)) (fun i => a9 _ i) hw4
  obtain ⟨t11, B11, E11, ⟨d1, df1⟩, ht11⟩ :=
    dreset_fresh (O := O) I1 I1_good (by rw [df0.1 _ (by decide) (by decide)]; exact k9 _ (by decide))
      (fun i => by rw [df0.2.1 _ (by decide)]; exact a9 _ i) hw4
  have d0' := vm_dinv_other10 d0 df1
  have hdec : (4 : ℕ) ≤ 4 := le_rfl
  set B12 := B11.setv fONE (BitVec.ofInt W 1)
  set B13 := B12.setv fD (B12.v fT - B12.v fONE)
  have keep : ∀ x : Fin NV, 32 ≤ x.val → x ≠ fONE → x ≠ fD → B13.v x = B9.v x := by
    intro x hx h1 h2
    simp only [B13, B12, St.setv_v, if_neg h1, if_neg h2]
    rw [df1.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide),
      df0.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide)]
  have vT : B13.v fT = BitVec.ofNat W c := by
    rw [keep fT (by decide) (by decide) (by decide), ← v6]; simp [B9, B8, B7, fT, fC, fH, wL]
  have vONE' : B12.v fONE = 1 := by simp [B12]
  have vT12 : B12.v fT = BitVec.ofNat W c := by
    rw [← vT]; simp [B13, B12, fD, fT]
  refine ⟨_, B13, HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B1, t0]))
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B3, t1, t1']))
        (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B5, t2, t2']))
          (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.mul _ _ _ _)
            (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_cons E10 (HExec.seqs_cons E11
              (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.sub _ _ _ _)
                (HExec.seqs_nil _))))))))))))),
    vm_dinv_setv (vm_dinv_setv d0' _ (by decide) _) _ (by decide) _,
    vm_dinv_setv (vm_dinv_setv d1 _ (by decide) _) _ (by decide) _, ?_, ?_, ?_, vT, ?_, ?_, ?_, ?_⟩
  · rw [keep wN (by decide) (by decide) (by decide), ← v2]; simp [B9, B8, B7, B6, B5, B4, B3, wN, wM,
      fT, fC, fH, wL, fP]
  · rw [keep wM (by decide) (by decide) (by decide), ← v4]; simp [B9, B8, B7, B6, B5, wM,
      fT, fC, fH, wL, fP]
  · rw [keep wL (by decide) (by decide) (by decide), v9]
  · have e13 : B13.v fD = BitVec.ofNat W c - 1 := by
      simp only [B13, St.setv_v, if_pos rfl, if_true]; rw [vT12, vONE']
    rw [e13]
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · subst hc0; rw [toInt_m1 hW1]; simp
    · have : BitVec.ofNat W c - 1 = BitVec.ofNat W (c - 1) := by
        have e1 : BitVec.ofNat W c = BitVec.ofNat W (c - 1) + 1 := by
          rw [pc_succ, Nat.sub_add_cancel hc0]
        rw [e1, add_sub_cancel_right]
      rw [this, toInt_ofNat_small hW1 (by omega)]; omega
  · simp only [B13, B12, St.setv_e]; rw [df1.2.2.1, df0.2.2.1]
    simp [B9, B8, B7, B6, B5, B4, B3, B2, B1]
  · intro t ht
    simp only [B13, B12, St.setv_a]
    rw [df1.2.1 t (fun hm => by have := I1_arrs_lt t hm; omega),
      df0.2.1 t (fun hm => by have := I0_arrs_lt t hm; omega)]
    simp [B9, B8, B7, B6, B5, B4, B3, B2, B1, hA0]
  · have : cC 0 + (1 + (cC 1 + (1 + (cC 2 + (1 + (cC 3 + (1 + (1 + 0)))))))) ≤ 100 := by decide
    have : cC 1 ≤ 4 := by decide
    simp only [cRes] at ht10 ht11
    omega

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact

theorem rev_cut_complement (G : Network) (hG : G.Valid) (Y : Finset ℕ) :
    cut (reverseNetwork G) Y = cut G (G.vertices \ Y) := by
  unfold cut weight reverseNetwork
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have h := hG e he
  simp only [Function.comp_apply, Finset.mem_sdiff]
  by_cases h1 : e.head ∈ Y <;> by_cases h2 : e.tail ∈ Y <;> simp [h1, h2, h.1, h.2.1]

def IntegerInput.reverse (G : IntegerInput) : IntegerInput :=
  ⟨G.n, G.arcs.map fun e => ⟨e.head, e.tail, e.capacity⟩⟩

theorem IntegerInput.reverse_network (G : IntegerInput) :
    G.reverse.network = reverseNetwork G.network := by
  simp [IntegerInput.reverse, IntegerInput.network, reverseNetwork, List.map_map, Function.comp_def]

theorem weight_reverse_single (G : Network) (a b : ℕ) :
    weight (reverseNetwork G) {a} {b} = weight G {b} {a} := by
  unfold weight reverseNetwork
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, Finset.mem_singleton]
  by_cases h1 : e.head = a <;> by_cases h2 : e.tail = b <;> simp [h1, h2]

theorem coalesce_length_eq_card (G : Network) (r : ℕ) :
    (coalesce G r).arcs.length = ((G.vertices ×ˢ G.vertices).filter fun p =>
      p.1 ≠ p.2 ∧ p.2 ≠ r ∧ 0 < weight G {p.1} {p.2}).card := by
  classical
  unfold coalesce
  simp only [List.length_map]
  rw [Finset.card_def, Finset.filter_val, ← Finset.coe_toList, Multiset.filter_coe, Multiset.coe_card]
  rfl

theorem reverseNetwork_vertices (G : Network) : (reverseNetwork G).vertices = G.vertices := rfl

theorem supportSize_reverse (G : IntegerInput) :
    supportSize G.reverse = supportSize G := by
  classical
  unfold supportSize
  rw [IntegerInput.reverse_network, coalesce_length_eq_card, coalesce_length_eq_card,
    reverseNetwork_vertices]
  have hn : G.reverse.n = G.n := rfl
  rw [hn]
  congr 1
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hp
    rw [weight_reverse_single] at h5
    refine ⟨⟨h2, h1⟩, Ne.symm h3, ?_, h5⟩
    simp [IntegerInput.network] at h1; omega
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro q hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hq
    refine ⟨⟨h2, h1⟩, Ne.symm h3, ?_, by rw [weight_reverse_single]; exact h5⟩
    simp [IntegerInput.network] at h1; omega

end ChenCapacityTerminals.Exact


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem inputWords_getD_ne2 (G : IntegerInput) (mode mode' : Option ℕ) (i : ℕ) (hi : i ≠ 2) :
    (inputWords G mode).getD i 0 = (inputWords G mode').getD i 0 := by
  by_cases h3 : i < 3
  · interval_cases i <;> simp_all [inputWords]
  · unfold inputWords
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega),
      List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp

theorem hws_fwd (A : St W) (G : IntegerInput) (mode mode' : Option ℕ)
    (hmode : A.v wMODE = BitVec.ofInt W (modeWord mode' : ℤ))
    (he : ∀ j, A.e j = BitVec.ofInt W ((inputWords G mode).getD j 0)) :
    ∀ i < 3 + 3 * G.arcs.length,
      loadWord false A i = BitVec.ofInt W ((inputWords G mode').getD i 0) := by
  intro i _
  unfold loadWord
  by_cases h2 : i = 2
  · subst h2; rw [if_pos rfl, hmode, inputWords_getD_lt3 _ _ _ (by norm_num)]; simp
  · rw [if_neg h2, show srcIdx false i = i by simp [srcIdx], he, inputWords_getD_ne2 _ _ _ _ h2]

theorem hws_rev (A : St W) (G : IntegerInput)
    (hmode : A.v wMODE = BitVec.ofInt W 1)
    (he : ∀ j, A.e j = BitVec.ofInt W ((inputWords G none).getD j 0)) :
    ∀ i < 3 + 3 * G.arcs.length,
      loadWord true A i = BitVec.ofInt W ((inputWords G.reverse (some 0)).getD i 0) := by
  intro i hi
  unfold loadWord
  by_cases h2 : i = 2
  · subst h2; rw [if_pos rfl, hmode, inputWords_getD_lt3 _ _ _ (by norm_num)]; simp [modeWord]
  rw [if_neg h2]
  by_cases h3 : i < 3
  · rw [show srcIdx true i = i by unfold srcIdx; rw [if_neg (by omega), if_neg (by omega)], he]
    interval_cases i
    · simp [inputWords, IntegerInput.reverse]
    · simp [inputWords, IntegerInput.reverse]
    · omega
  · obtain ⟨hj, ho, hi'⟩ := idx_decomp i _ (by omega) hi
    set j := (i - 3) / 3
    set o := (i - 3) % 3
    have hjr : j < G.reverse.arcs.length := by simp [IntegerInput.reverse]; exact hj
    rw [hi', he]
    have hget : G.reverse.arcs[j] = ⟨G.arcs[j].head, G.arcs[j].tail, G.arcs[j].capacity⟩ := by
      simp [IntegerInput.reverse]
    interval_cases o
    · rw [show srcIdx true (3 + 3 * j + 0) = 3 + 3 * j + 1 by
          unfold srcIdx; rw [if_pos ⟨rfl, by omega, by omega⟩],
        inputWords_getD_arc _ _ _ _ hj (by norm_num), inputWords_getD_arc _ _ _ _ hjr (by norm_num),
        hget]
      simp [arcField]
    · rw [show srcIdx true (3 + 3 * j + 1) = 3 + 3 * j + 0 by
          unfold srcIdx; rw [if_neg (by omega), if_pos ⟨rfl, by omega, by omega⟩]; omega,
        inputWords_getD_arc _ _ _ _ hj (by norm_num), inputWords_getD_arc _ _ _ _ hjr (by norm_num),
        hget]
      simp [arcField]
    · rw [show srcIdx true (3 + 3 * j + 2) = 3 + 3 * j + 2 by
          unfold srcIdx; rw [if_neg (by omega), if_neg (by omega)],
        inputWords_getD_arc _ _ _ _ hj (by norm_num), inputWords_getD_arc _ _ _ _ hjr (by norm_num),
        hget]
      simp [arcField]

theorem bit_word (out : ℤ → BitVec W) (L n v : ℕ) (hv : v < n) (h : (out ((L + v : ℕ) : ℤ)).toNat ≤ 1) :
    out ((L + v : ℕ) : ℤ) = BitVec.ofNat W (if v ∈ wordShore out L n then 1 else 0) := by
  unfold wordShore
  simp only [Finset.mem_filter, Finset.mem_range, hv, true_and]
  apply BitVec.eq_of_toNat_eq
  split_ifs with h1
  · rw [h1]; simp only [BitVec.toNat_ofNat]
    have : 1 < 2 ^ W ∨ W = 0 := by
      rcases Nat.eq_zero_or_pos W with h0 | h0
      · right; exact h0
      · left; exact Nat.one_lt_two_pow (by omega)
    rcases this with h3 | h3
    · rw [Nat.mod_eq_of_lt h3]
    · subst h3; have := (out ((L + v : ℕ) : ℤ)).isLt; simp at this; omega
  · simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem pow_W3 (hW : 3 ≤ W) : 2 ^ (W - 1) = 4 * 2 ^ (W - 3) ∧ 2 ^ (W - 2) = 2 * 2 ^ (W - 3) := by
  constructor
  · rw [show W - 1 = (W - 3) + 2 by omega, pow_add]; ring
  · rw [show W - 2 = (W - 3) + 1 by omega, pow_add]; ring

theorem vbound_of (hW : 3 ≤ W) {N L : ℕ} (hL : L ≤ N) (h : 300 * (N + 1) ≤ 2 ^ (W - 3)) :
    VBound W N L := by
  obtain ⟨h1, -⟩ := pow_W3 hW
  refine ⟨?_, ?_⟩
  · unfold Win; rw [h1]; linarith
  · linarith

theorem win_of (hW : 3 ≤ W) {k N : ℕ} (hk : k ≤ 8 * N + 8) (h : 300 * (N + 1) ≤ 2 ^ (W - 3)) :
    Win W k := by
  obtain ⟨h1, -⟩ := pow_W3 hW
  unfold Win; rw [h1]; linarith

theorem wglobal (hW : 3 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (hG : G.Valid) (A : St W)
    (time1 time2 : ℕ) (tr1 tr2 : List IntegerQuery) (out1 out2 : ℤ → BitVec W)
    (h0 : DInv I0 A (fun _ => 0) 0) (h1 : DInv I1 A (fun _ => 0) 0)
    (hN : A.v wN = BitVec.ofNat W G.n) (hM : A.v wM = BitVec.ofNat W G.arcs.length)
    (hL : A.v wL = BitVec.ofNat W (3 + 3 * G.arcs.length))
    (he : ∀ j, A.e j = BitVec.ofInt W ((inputWords G none).getD j 0))
    (hr1 : WordRun P O 0 (loadWords W (inputWords G (some 0))) time1 tr1 out1)
    (hr2 : WordRun P O 0 (loadWords W (inputWords G.reverse (some 0))) time2 tr2 out2)
    (ho1 : ∀ v < G.n, (out1 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (ho2 : ∀ v < G.n, (out2 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (hbig : 300 * (3 + 3 * G.arcs.length + G.n + time1 + time2 + 1 +
      (G.arcs.map IntegerArc.capacity).sum) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (globalB P) A t (tr1 ++ tr2) A' ∧
      (∀ j : ℕ, A'.e j = if 3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n then
          BitVec.ofNat W (if j - (3 + 3 * G.arcs.length) ∈
            (if sumIn G.arcs (wordShore out1 (3 + 3 * G.arcs.length) G.n) ≤
                sumOut G.arcs (wordShore out2 (3 + 3 * G.arcs.length) G.n)
              then wordShore out1 (3 + 3 * G.arcs.length) G.n
              else Finset.range G.n \ wordShore out2 (3 + 3 * G.arcs.length) G.n) then 1 else 0)
        else A.e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 10) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2) := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  set m := G.arcs.length with hm
  set n := G.n with hn
  set L := 3 + 3 * m with hLd
  set Ntot := L + n + time1 + time2 with hNtot
  have hsm : 300 * (Ntot + 1) ≤ 2 ^ (W - 3) := by
    have := Nat.zero_le (G.arcs.map IntegerArc.capacity).sum; linarith
  have hLt : L < 2 ^ (W - 1) := by rw [hp1]; linarith

  set A1 := A.setv wMODE (BitVec.ofInt W 1) with hA1
  have hM1 : A1.v wM = BitVec.ofNat W m := by simp [hA1, hM, show wM ≠ wMODE by decide]
  have hN1 : A1.v wN = BitVec.ofNat W n := by simp [hA1, hN, show wN ≠ wMODE by decide]
  have hL1 : A1.v wL = BitVec.ofNat W L := by simp [hA1, hL, show wL ≠ wMODE by decide]
  have he1 : ∀ j, A1.e j = BitVec.ofInt W ((inputWords G none).getD j 0) := by simp [hA1, he]
  obtain ⟨t2, A2, E2, haX, he2, hv2, ha2, ⟨M0, M1, N0, N1, hNs, d0, d1⟩, ht2⟩ :=
    wpass (O := O) hW1 P hP hlen false aX (by decide) A1 m n (inputWords G (some 0)) time1 tr1 out1
      (vm_dinv_setv h0 _ (by decide) _) (vm_dinv_setv h1 _ (by decide) _) hM1 hN1 hL1
      (fun j hj => by rw [he1, inputWords_getD_ge _ _ _ hj]; simp)
      (hmap_of hW1 false A1 L _ (inputWords_length _ _) hLt
        (hws_fwd A1 G none (some 0) (by simp [hA1, modeWord]) he1))
      hr1 (vbound_of hW (by omega) (by linarith))

  have hsz : ∀ k, k ≤ Ntot → Win W (Nat.size k + 4) := by
    intro k hk
    have := Nat.size_le_size hk
    have : Nat.size Ntot ≤ Ntot := Nat.size_le.2 Nat.lt_two_pow_self
    exact win_of hW (N := Ntot) (by omega) hsm
  obtain ⟨t3, A3, E3, ⟨e0, df0⟩, ht3⟩ := dreset_used (O := O) I0 I0_good d0 (hsz N0 (by omega))
  have d1' := vm_dinv_other01 d1 df0
  obtain ⟨t4, A4, E4, ⟨e1, df1⟩, ht4⟩ := dreset_used (O := O) I1 I1_good d1' (hsz N1 (by omega))
  have e0' := vm_dinv_other10 e0 df1
  have kv4 : ∀ x : Fin NV, 56 ≤ x.val → A4.v x = A1.v x := by
    intro x hx
    rw [df1.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide),
      df0.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide), hv2 x hx]
  have ke4 : A4.e = A1.e := by rw [df1.2.2.1, df0.2.2.1, he2]
  have ka4 : A4.a aX = A2.a aX := by rw [df1.2.1 aX (by decide), df0.2.1 aX (by decide)]

  have he4 : ∀ j, A4.e j = BitVec.ofInt W ((inputWords G none).getD j 0) := by rw [ke4]; exact he1
  obtain ⟨t5, A5, E5, haY, he5, hv5, ha5, -, ht5⟩ :=
    wpass (O := O) hW1 P hP hlen true aY (by decide) A4 m n (inputWords G.reverse (some 0)) time2
      tr2 out2 e0' e1 (by rw [kv4 _ (by decide), hM1]) (by rw [kv4 _ (by decide), hN1])
      (by rw [kv4 _ (by decide), hL1])
      (fun j hj => by rw [he4, inputWords_getD_ge _ _ _ hj]; simp)
      (hmap_of hW1 true A4 L _ (by rw [inputWords_length]; simp [IntegerInput.reverse, hLd, hm]) hLt
        (hws_rev A4 G (by rw [kv4 _ (by decide)]; simp [hA1]) he4))
      hr2 (vbound_of hW (by omega) (by linarith))

  have he5' : ∀ j, A5.e j = BitVec.ofInt W ((inputWords G none).getD j 0) := by rw [he5]; exact he4
  have hN5 : A5.v wN = BitVec.ofNat W n := by rw [hv5 _ (by decide), kv4 _ (by decide), hN1]
  have hL5 : A5.v wL = BitVec.ofNat W L := by rw [hv5 _ (by decide), kv4 _ (by decide), hL1]
  have hM5 : A5.v wM = BitVec.ofNat W m := by rw [hv5 _ (by decide), kv4 _ (by decide), hM1]
  have harc : ∀ j (h : j < G.arcs.length), A5.e (3 + 3 * j) = BitVec.ofNat W G.arcs[j].tail ∧
      A5.e (4 + 3 * j) = BitVec.ofNat W G.arcs[j].head ∧
      A5.e (5 + 3 * j) = BitVec.ofNat W G.arcs[j].capacity := by
    intro j h
    refine ⟨?_, ?_, ?_⟩
    · rw [he5', show 3 + 3 * j = 3 + 3 * j + 0 by omega, inputWords_getD_arc _ _ _ _ h (by norm_num)]
      simp [arcField]
    · rw [he5', show 4 + 3 * j = 3 + 3 * j + 1 by omega, inputWords_getD_arc _ _ _ _ h (by norm_num)]
      simp [arcField]
    · rw [he5', show 5 + 3 * j = 3 + 3 * j + 2 by omega, inputWords_getD_arc _ _ _ _ h (by norm_num)]
      simp [arcField]
  have hbx : ∀ v < n, A5.a aX v =
      BitVec.ofNat W (if v ∈ wordShore out1 L n then 1 else 0) := by
    intro v hv
    rw [ha5 aX (by decide) (by decide), ka4, haX v hv]
    exact bit_word out1 L n v hv (ho1 v hv)
  have hby : ∀ v < n, A5.a aY v =
      BitVec.ofNat W (if v ∈ wordShore out2 L n then 1 else 0) := by
    intro v hv
    rw [haY v hv]
    exact bit_word out2 L n v hv (ho2 v hv)
  obtain ⟨t6, A6, E6, he6, ht6⟩ :=
    finishG_spec_stub W O A5 n L G.arcs (wordShore out1 L n) (wordShore out2 L n) hN5 hL5 hM5 rfl
      harc (fun e he => hG.2 e he) hbx hby (win_of hW (N := Ntot) (by omega) hsm)
      (by rw [hp2]; linarith) (by rw [hp1]; linarith)
  refine ⟨cC 1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0))))), A6,
    (HExec.seqs_cons' (HExec.setc _ _ _) (HExec.seqs_cons' (E2 : HExec O (pass false aX P) _ _ _ _)
      (HExec.seqs_cons' E3 (HExec.seqs_cons' E4 (HExec.seqs_cons' (E5 : HExec O (pass true aY P) _ _ _ _)
        (HExec.seqs_cons' E6 (HExec.seqs_nil _))))))).cast rfl (by simp), ?_, ?_⟩
  · intro j; rw [he6 j, he5, ke4]; simp [hA1]
  · set S := (Nat.size Ntot + 2) ^ 2 with hS
    set Q := (KP P + 100000) * S with hQ
    have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hQ1 : 100000 * S ≤ Q := by rw [hQ, Nat.add_mul]; exact Nat.le_add_left _ _
    have qmono : ∀ k, k ≤ Ntot → (KP P + 100000) * (Nat.size k + 2) ^ 2 ≤ Q := by
      intro k hk
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := Nat.size_le_size hk; omega) 2)
    have smono : ∀ k, k ≤ Ntot → Nat.size k + 1 ≤ S := by
      intro k hk
      have := Nat.size_le_size hk
      have : Nat.size Ntot + 2 ≤ S := Nat.le_self_pow (by norm_num) _
      omega
    have b2 : t2 ≤ (2 * Ntot + 2) * Q :=
      le_trans ht2 (Nat.mul_le_mul (by omega) (qmono _ (by omega)))
    have b5 : t5 ≤ (2 * Ntot + 2) * Q :=
      le_trans ht5 (Nat.mul_le_mul (by omega) (qmono _ (by omega)))
    have b3 : t3 ≤ Q := by
      have := Nat.mul_le_mul_left 200 (smono N0 (by omega)); simp only [cRes] at ht3; omega
    have b4 : t4 ≤ Q := by
      have := Nat.mul_le_mul_left 200 (smono N1 (by omega)); simp only [cRes] at ht4; omega
    have b6 : t6 ≤ (Ntot + 1) * Q := by
      have : (Ntot + 1) * 300 ≤ (Ntot + 1) * Q := Nat.mul_le_mul_left _ (by omega)
      have : 300 * (m + n) + 300 ≤ (Ntot + 1) * 300 := by omega
      omega
    have c1 : cC 1 ≤ Q := by rw [cC_1]; omega
    have e1 : (5 * Ntot + 10) * Q = 5 * (Ntot * Q) + 10 * Q := by ring
    have e2 : (2 * Ntot + 2) * Q = 2 * (Ntot * Q) + 2 * Q := by ring
    have e3 : (Ntot + 1) * Q = Ntot * Q + Q := by ring
    rw [e1]; rw [e2] at b2 b5; rw [e3] at b6
    generalize Ntot * Q = NQ at *
    omega

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wrooted (hW : 3 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (r : ℕ) (A : St W)
    (time : ℕ) (tr : List IntegerQuery) (out : ℤ → BitVec W)
    (h0 : DInv I0 A (fun _ => 0) 0) (h1 : DInv I1 A (fun _ => 0) 0)
    (hN : A.v wN = BitVec.ofNat W G.n) (hM : A.v wM = BitVec.ofNat W G.arcs.length)
    (hL : A.v wL = BitVec.ofNat W (3 + 3 * G.arcs.length))
    (hT : A.v fT = BitVec.ofNat W (r + 1))
    (he : ∀ j, A.e j = BitVec.ofInt W ((inputWords G (some r)).getD j 0))
    (hr : WordRun P O 0 (loadWords W (inputWords G (some r))) time tr out)
    (hbig : 300 * (3 + 3 * G.arcs.length + G.n + time + 1) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (rootedB P) A t tr A' ∧
      (∀ v < G.n, A'.e (3 + 3 * G.arcs.length + v) = out ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)) ∧
      (∀ j : ℕ, ¬ (3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n) → A'.e j = A.e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time + 0) + 10) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time + 0) + 2) ^ 2) := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  set m := G.arcs.length with hm
  set n := G.n with hn
  set L := 3 + 3 * m with hLd
  set Ntot := L + n + time + 0 with hNtot
  have hsm : 300 * (Ntot + 1) ≤ 2 ^ (W - 3) := by rw [hNtot]; linarith
  have hLt : L < 2 ^ (W - 1) := by rw [hp1]; linarith
  set A1 := A.setv wMODE (A.v fT) with hA1
  have hM1 : A1.v wM = BitVec.ofNat W m := by simp [hA1, hM, show wM ≠ wMODE by decide]
  have hN1 : A1.v wN = BitVec.ofNat W n := by simp [hA1, hN, show wN ≠ wMODE by decide]
  have hL1 : A1.v wL = BitVec.ofNat W L := by simp [hA1, hL, show wL ≠ wMODE by decide]
  have he1 : ∀ j, A1.e j = BitVec.ofInt W ((inputWords G (some r)).getD j 0) := by simp [hA1, he]
  obtain ⟨t2, A2, E2, haX, he2, hv2, ha2, -, ht2⟩ :=
    wpass (O := O) hW1 P hP hlen false aX (by decide) A1 m n (inputWords G (some r)) time tr out
      (vm_dinv_setv h0 _ (by decide) _) (vm_dinv_setv h1 _ (by decide) _) hM1 hN1 hL1
      (fun j hj => by rw [he1, inputWords_getD_ge _ _ _ hj]; simp)
      (hmap_of hW1 false A1 L _ (inputWords_length _ _) hLt
        (hws_fwd A1 G (some r) (some r) (by simp [hA1, hT, modeWord]; rw [← BitVec.ofInt_natCast]; push_cast; rfl) he1))
      hr (vbound_of hW (by omega) (by rw [hNtot] at hsm; linarith))
  have hN2 : A2.v wN = BitVec.ofNat W n := by rw [hv2 _ (by decide), hN1]
  have hL2 : A2.v wL = BitVec.ofNat W L := by rw [hv2 _ (by decide), hL1]
  obtain ⟨t3, A3, E3, he3, ht3⟩ :=
    finishR_spec_stub W O A2 n L hN2 hL2 (win_of hW (N := Ntot) (by omega) hsm) (by rw [hp1]; linarith)
  refine ⟨2 + (t2 + (t3 + 0)), A3,
    (HExec.seqs_cons' (HExec.mov _ _ _) (HExec.seqs_cons' (E2 : HExec O (pass false aX P) _ _ _ _)
      (HExec.seqs_cons' E3 (HExec.seqs_nil _)))).cast rfl (by simp), ?_, ?_, ?_⟩
  · intro v hv
    rw [he3, if_pos ⟨by omega, by omega⟩, show L + v - L = v by omega, haX v hv]
  · intro j hj
    rw [he3, if_neg hj, he2]; simp [hA1]
  · set S := (Nat.size Ntot + 2) ^ 2 with hS
    set Q := (KP P + 100000) * S with hQ
    have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hQ1 : 100000 * S ≤ Q := by rw [hQ, Nat.add_mul]; exact Nat.le_add_left _ _
    have b2 : t2 ≤ (2 * Ntot + 2) * Q :=
      le_trans ht2 (Nat.mul_le_mul (by omega) (le_of_eq (by rw [hQ, hS, hNtot]; rfl)))
    have b3 : t3 ≤ (Ntot + 1) * Q := by
      have : (Ntot + 1) * 100 ≤ (Ntot + 1) * Q := Nat.mul_le_mul_left _ (by omega)
      omega
    have e1 : (5 * Ntot + 10) * Q = 5 * (Ntot * Q) + 10 * Q := by ring
    have e2 : (2 * Ntot + 2) * Q = 2 * (Ntot * Q) + 2 * Q := by ring
    have e3 : (Ntot + 1) * Q = Ntot * Q + Q := by ring
    rw [e1]; rw [e2] at b2; rw [e3] at b3
    generalize Ntot * Q = NQ at *
    omega

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wrap_global (hW : 3 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (hG : G.Valid)
    (time1 time2 : ℕ) (tr1 tr2 : List IntegerQuery) (out1 out2 : ℤ → BitVec W)
    (hr1 : WordRun P O 0 (loadWords W (inputWords G (some 0))) time1 tr1 out1)
    (hr2 : WordRun P O 0 (loadWords W (inputWords G.reverse (some 0))) time2 tr2 out2)
    (ho1 : ∀ v < G.n, (out1 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (ho2 : ∀ v < G.n, (out2 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (hbig : 300 * (3 + 3 * G.arcs.length + G.n + time1 + time2 + 1 +
      (G.arcs.map IntegerArc.capacity).sum) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (wrap P) (initSt W (inputWords G none)) t (tr1 ++ tr2) A' ∧
      (∀ j : ℕ, A'.e j = if 3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n then
          BitVec.ofNat W (if j - (3 + 3 * G.arcs.length) ∈
            (if sumIn G.arcs (wordShore out1 (3 + 3 * G.arcs.length) G.n) ≤
                sumOut G.arcs (wordShore out2 (3 + 3 * G.arcs.length) G.n)
              then wordShore out1 (3 + 3 * G.arcs.length) G.n
              else Finset.range G.n \ wordShore out2 (3 + 3 * G.arcs.length) G.n) then 1 else 0)
        else (initSt W (inputWords G none)).e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2000) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2) := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  have hcs := Nat.zero_le (G.arcs.map IntegerArc.capacity).sum
  obtain ⟨t1, A1, E1, d0, d1, hN, hM, hL, hT, hD, he, -, ht1⟩ :=
    whdr (O := O) hW (inputWords G none) G.n G.arcs.length 0
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp [modeWord])
      (by rw [hp1]; linarith) (by rw [hp1]; linarith) (by rw [hp1]; linarith)
      (win_of hW (N := 0) (by omega) (by linarith))
  obtain ⟨t2, A2, E2, he2, ht2⟩ :=
    wglobal (O := O) hW P hP hlen G hG A1 time1 time2 tr1 tr2 out1 out2 d0 d1 hN hM hL
      (fun j => by rw [he]; rfl) hr1 hr2 ho1 ho2 hbig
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

theorem wrap_rooted (hW : 3 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (r : ℕ) (hr : r < G.n)
    (time : ℕ) (tr : List IntegerQuery) (out : ℤ → BitVec W)
    (hrun : WordRun P O 0 (loadWords W (inputWords G (some r))) time tr out)
    (hbig : 300 * (3 + 3 * G.arcs.length + G.n + time + 1) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (wrap P) (initSt W (inputWords G (some r))) t tr A' ∧
      (∀ v < G.n, A'.e (3 + 3 * G.arcs.length + v) = out ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)) ∧
      (∀ j : ℕ, ¬ (3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n) →
        A'.e j = (initSt W (inputWords G (some r))).e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time + 0) + 2000) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time + 0) + 2) ^ 2) := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  obtain ⟨t1, A1, E1, d0, d1, hN, hM, hL, hT, hD, he, -, ht1⟩ :=
    whdr (O := O) hW (inputWords G (some r)) G.n G.arcs.length (r + 1)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp [modeWord])
      (by rw [hp1]; linarith) (by rw [hp1]; linarith) (by rw [hp1]; linarith)
      (win_of hW (N := 0) (by omega) (by linarith))
  obtain ⟨t2, A2, E2, hv2, hz2, ht2⟩ :=
    wrooted (O := O) hW P hP hlen G r A1 time tr out d0 d1 hN hM hL hT
      (fun j => by rw [he]; rfl) hrun hbig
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

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

def WrapTimeBound : Prop :=
  ∀ (K : ℕ) (CP : ℝ) (kP p q : ℕ), 0 < CP →
    ∃ CQ : ℝ, 0 < CQ ∧ ∀ (G : IntegerInput), G.Valid → G.polynomial p q →
      ∀ time1 time2 : ℕ,
        ((time1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
          CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
            polylog G.n G.arcs.length kP →
        ((time2 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
          CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
            polylog G.n G.arcs.length kP →
        (((5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2000) *
            ((K + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2) +
            1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
          CQ * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
            polylog G.n G.arcs.length (kP + 2)

def WrapWordBound : Prop :=
  ∀ (CP : ℝ) (kP p q : ℕ), 0 < CP →
    ∃ B0 : ℕ, 0 < B0 ∧ ∀ (G : IntegerInput), G.Valid → G.polynomial p q →
      ∀ time1 time2 : ℕ,
        ((time1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
          CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
            polylog G.n G.arcs.length kP →
        ((time2 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
          CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
            polylog G.n G.arcs.length kP →
        ∀ W ≥ B0 * (Nat.log2 G.n + 1),
          3 ≤ W ∧ 300 * (3 + 3 * G.arcs.length + G.n + time1 + time2 + 1 + G.n ^ (p + q)) ≤
            2 ^ (W - 3)

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

theorem wb_n_ge (G : IntegerInput) (hv : G.Valid) : 2 ≤ G.n := hv.1

theorem wb_support (G : IntegerInput) : supportSize G ≤ G.n + G.n ^ 2 := by
  classical
  unfold supportSize
  rw [coalesce_length_eq_card]
  have h1 := Finset.card_filter_le (G.network.vertices ×ˢ G.network.vertices) (fun p =>
      p.1 ≠ p.2 ∧ p.2 ≠ G.n ∧ 0 < weight G.network {p.1} {p.2})
  rw [Finset.card_product] at h1
  have : G.network.vertices.card = G.n := by simp [IntegerInput.network]
  rw [this] at h1
  have : G.n * G.n = G.n ^ 2 := by ring
  omega

theorem wb_R_le (G : IntegerInput) (hv : G.Valid) :
    (supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length ≤
      4 * (2 + (G.n : ℝ) + G.arcs.length) ^ 3 := by
  have hn : (2 : ℝ) ≤ G.n := by exact_mod_cast wb_n_ge G hv
  have hs : (supportSize G : ℝ) ≤ G.n + (G.n : ℝ) ^ 2 := by exact_mod_cast wb_support G
  have hsq : Real.sqrt G.n ≤ G.n := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hm : (0 : ℝ) ≤ G.arcs.length := by positivity
  set X := 2 + (G.n : ℝ) + G.arcs.length with hX
  have hnX : (G.n : ℝ) ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have h1 : (supportSize G : ℝ) * Real.sqrt G.n ≤ (G.n + (G.n : ℝ) ^ 2) * G.n :=
    mul_le_mul hs hsq (Real.sqrt_nonneg _) (by positivity)
  have h2 : (G.n + (G.n : ℝ) ^ 2) * G.n ≤ (X + X ^ 2) * X :=
    mul_le_mul (by nlinarith) hnX (by positivity) (by positivity)
  have h3 : X ≤ X ^ 3 := by nlinarith
  have h4 : X ^ 2 ≤ X ^ 3 := by nlinarith
  nlinarith

theorem wb_log_ge (G : IntegerInput) (hv : G.Valid) :
    1 ≤ Real.log (2 + (G.n : ℝ) + G.arcs.length) := by
  have hn : (2 : ℝ) ≤ G.n := by exact_mod_cast wb_n_ge G hv
  have hm : (0 : ℝ) ≤ G.arcs.length := by positivity
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; norm_num at this; linarith

theorem wb_log_le (G : IntegerInput) :
    Real.log (2 + (G.n : ℝ) + G.arcs.length) ≤ 2 + (G.n : ℝ) + G.arcs.length := by
  have hm : (0 : ℝ) ≤ G.arcs.length := by positivity
  have hn : (0 : ℝ) ≤ G.n := by positivity
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + (G.n : ℝ) + G.arcs.length by linarith)
  linarith

theorem wb_Ntot (G : IntegerInput) (CP : ℝ) (kP time1 time2 : ℕ)
    (h1 : ((time1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
      CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
        polylog G.n G.arcs.length kP)
    (h2 : ((time2 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
      CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
        polylog G.n G.arcs.length kP) :
    ((3 + 3 * G.arcs.length + G.n + time1 + time2 : ℕ) : ℝ) ≤
      2 * (CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
        polylog G.n G.arcs.length kP) := by
  have : ((3 + 3 * G.arcs.length + G.n + time1 + time2 : ℕ) : ℝ) ≤
      ((time1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) +
        ((time2 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) := by
    push_cast; nlinarith [(by positivity : (0 : ℝ) ≤ G.arcs.length),
      (by positivity : (0 : ℝ) ≤ G.n)]
  linarith

theorem wb_Ntot_poly (G : IntegerInput) (hv : G.Valid) (CP : ℝ) (hCP : 0 < CP) (kP : ℕ)
    (N : ℕ) (hN : (N : ℝ) ≤ 2 * (CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
        polylog G.n G.arcs.length kP)) :
    (N : ℝ) ≤ 8 * CP * (2 + (G.n : ℝ) + G.arcs.length) ^ (kP + 3) := by
  have hR := wb_R_le G hv
  have hL1 := wb_log_ge G hv
  have hL2 := wb_log_le G
  set X := 2 + (G.n : ℝ) + G.arcs.length
  set R := (supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length
  have hR0 : 0 ≤ R := by positivity
  have hp : polylog G.n G.arcs.length kP ≤ X ^ kP := by
    unfold polylog; exact pow_le_pow_left₀ (by linarith) hL2 _
  have hp0 : 0 ≤ polylog G.n G.arcs.length kP := by unfold polylog; positivity
  calc (N : ℝ) ≤ 2 * (CP * R * polylog G.n G.arcs.length kP) := hN
    _ ≤ 2 * (CP * (4 * X ^ 3) * X ^ kP) := by gcongr
    _ = 8 * CP * X ^ (kP + 3) := by ring

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

theorem wb_size_le (N : ℕ) (hN : 1 ≤ N) :
    ((Nat.size N : ℕ) : ℝ) ≤ 1 + Real.log N / Real.log 2 := by
  have hs : 0 < Nat.size N := Nat.size_pos.mpr (by omega)
  obtain ⟨k, hk⟩ : ∃ k, Nat.size N = k + 1 := ⟨Nat.size N - 1, by omega⟩
  have h2 : 2 ^ k ≤ N := by
    by_contra h; push Not at h
    have := Nat.size_le.mpr h; omega
  have h2r : (2 : ℝ) ^ k ≤ N := by exact_mod_cast h2
  have hl : (k : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hk]; push_cast
  have : (k : ℝ) ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hl2]; exact hl
  linarith

theorem wrap_time_bound : WrapTimeBound := by
  intro K CP kP p q hCP
  set a := |Real.log (8 * CP)| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := 3 + (a + kP + 3) / Real.log 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨(10 * CP + 2000) * (K + 100000) * c ^ 2 + 1 + CP, by positivity, ?_⟩
  intro G hv hpoly time1 time2 h1 h2
  have hN := wb_Ntot G CP kP time1 time2 h1 h2
  have hNp := wb_Ntot_poly G hv CP hCP kP _ hN
  set N := 3 + 3 * G.arcs.length + G.n + time1 + time2 with hNdef
  have hL1 := wb_log_ge G hv
  set X := 2 + (G.n : ℝ) + G.arcs.length with hX
  set Λ := Real.log X with hΛ
  set R := (supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length with hR
  have hn : (2 : ℝ) ≤ G.n := by exact_mod_cast wb_n_ge G hv
  have hX1 : 1 ≤ X := by
    have : (0 : ℝ) ≤ G.arcs.length := by positivity
    linarith
  have hR2 : 2 ≤ R := by
    have : 0 ≤ (supportSize G : ℝ) * Real.sqrt G.n := by positivity
    have : (0 : ℝ) ≤ G.arcs.length := by positivity
    linarith
  have hpl : polylog G.n G.arcs.length kP = Λ ^ kP := rfl
  have hpl2 : polylog G.n G.arcs.length (kP + 2) = Λ ^ kP * Λ ^ 2 := by
    show Λ ^ (kP + 2) = _; ring
  have hΛk : 1 ≤ Λ ^ kP := one_le_pow₀ hL1
  set Q := R * Λ ^ kP with hQ
  have hQ1 : 1 ≤ Q := by nlinarith
  clear_value Q R Λ X

  have hN1 : 1 ≤ N := by omega
  have hsz := wb_size_le N hN1
  clear_value N
  have hlogN : Real.log N ≤ (a + kP + 3) * Λ := by
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h8 : (0 : ℝ) < 8 * CP := by positivity
    have := Real.log_le_log hpos hNp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    have : Real.log (8 * CP) ≤ a := le_abs_self _
    have hΛ0 : 0 ≤ Λ := by linarith
    have : a ≤ a * Λ := by nlinarith
    push_cast at *
    nlinarith
  have hsz2 : ((Nat.size N : ℕ) : ℝ) + 2 ≤ c * Λ := by
    have : Real.log N / Real.log 2 ≤ (a + kP + 3) / Real.log 2 * Λ := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl2]; linarith
    have : (3 : ℝ) ≤ 3 * Λ := by linarith
    rw [hc]; nlinarith
  have hsq : (((Nat.size N : ℕ) : ℝ) + 2) ^ 2 ≤ c ^ 2 * Λ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsz2 2

  have e1 : (5 * (N : ℝ) + 2000) ≤ (10 * CP + 2000) * Q := by
    have : (N : ℝ) ≤ 2 * (CP * Q) := by rw [hpl] at hN; rw [hQ]; linarith
    linarith
  have e3 : (1 + ((3 + 3 * G.arcs.length : ℕ) : ℝ) + G.n) ≤ (1 + CP) * Q := by
    have : ((time1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤ CP * Q := by
      have h1' := h1; rw [hpl] at h1'; rw [hQ]; linarith
    push_cast at this ⊢
    have : (0 : ℝ) ≤ time1 := by positivity
    linarith
  have hK : (0 : ℝ) ≤ K + 100000 := by positivity
  have prod : (5 * (N : ℝ) + 2000) * ((K + 100000) * (((Nat.size N : ℕ) : ℝ) + 2) ^ 2) ≤
      (10 * CP + 2000) * Q * ((K + 100000) * (c ^ 2 * Λ ^ 2)) :=
    mul_le_mul e1 (mul_le_mul_of_nonneg_left hsq hK) (by positivity) (by positivity)
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hL1
  have hQΛ : (1 + CP) * Q ≤ (1 + CP) * (Q * Λ ^ 2) := by
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hΛ2) (by linarith)
  rw [hpl2]
  have goal_eq : ((10 * CP + 2000) * (K + 100000) * c ^ 2 + 1 + CP) * R * (Λ ^ kP * Λ ^ 2) =
      (10 * CP + 2000) * Q * ((K + 100000) * (c ^ 2 * Λ ^ 2)) + (1 + CP) * (Q * Λ ^ 2) := by
    rw [hQ]; ring
  rw [goal_eq]
  push_cast at prod e3 ⊢
  linarith

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

theorem wb_N_nat (G : IntegerInput) (hv : G.Valid) (p : ℕ) (hm : G.arcs.length ≤ G.n ^ p)
    (CP : ℝ) (hCP : 0 < CP) (kP N : ℕ)
    (hNp : (N : ℝ) ≤ 8 * CP * (2 + (G.n : ℝ) + G.arcs.length) ^ (kP + 3)) :
    N ≤ ⌈8 * CP * 3 ^ (kP + 3)⌉₊ * G.n ^ ((p + 1) * (kP + 3)) := by
  have hn : (2 : ℝ) ≤ G.n := by exact_mod_cast wb_n_ge G hv
  have hn1 : (1 : ℝ) ≤ G.n := by linarith
  have hmr : (G.arcs.length : ℝ) ≤ (G.n : ℝ) ^ p := by exact_mod_cast hm
  have h1 : (G.n : ℝ) ^ p ≤ (G.n : ℝ) ^ (p + 1) := pow_le_pow_right₀ hn1 (by omega)
  have h2 : (G.n : ℝ) ≤ (G.n : ℝ) ^ (p + 1) := by
    calc (G.n : ℝ) = (G.n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hn1 (by omega)
  have hX : 2 + (G.n : ℝ) + G.arcs.length ≤ 3 * (G.n : ℝ) ^ (p + 1) := by linarith
  have hX0 : (0 : ℝ) ≤ 2 + (G.n : ℝ) + G.arcs.length := by positivity
  have hXp : (2 + (G.n : ℝ) + G.arcs.length) ^ (kP + 3) ≤
      3 ^ (kP + 3) * (G.n : ℝ) ^ ((p + 1) * (kP + 3)) := by
    calc _ ≤ (3 * (G.n : ℝ) ^ (p + 1)) ^ (kP + 3) := pow_le_pow_left₀ hX0 hX _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hce := Nat.le_ceil (8 * CP * 3 ^ (kP + 3))
  have : (N : ℝ) ≤ (⌈8 * CP * 3 ^ (kP + 3)⌉₊ : ℝ) * (G.n : ℝ) ^ ((p + 1) * (kP + 3)) := by
    calc (N : ℝ) ≤ 8 * CP * (3 ^ (kP + 3) * (G.n : ℝ) ^ ((p + 1) * (kP + 3))) :=
          le_trans hNp (mul_le_mul_of_nonneg_left hXp (by positivity))
      _ = 8 * CP * 3 ^ (kP + 3) * (G.n : ℝ) ^ ((p + 1) * (kP + 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hce (by positivity)
  exact_mod_cast this

theorem wrap_word_bound : WrapWordBound := by
  intro CP kP p q hCP
  obtain ⟨A, hA⟩ : ∃ A, A = ⌈8 * CP * 3 ^ (kP + 3)⌉₊ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * (kP + 3) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = D + p + q := ⟨_, rfl⟩
  obtain ⟨c0, hc0d⟩ : ∃ c0, c0 = Nat.log2 (300 * (A + 2)) + 1 := ⟨_, rfl⟩
  refine ⟨E + c0 + 3, by omega, ?_⟩
  intro G hv hpoly time1 time2 h1 h2 W hW
  have hn2 := wb_n_ge G hv
  have hN := wb_Ntot G CP kP time1 time2 h1 h2
  have hNp := wb_Ntot_poly G hv CP hCP kP _ hN
  have hNn := wb_N_nat G hv p hpoly.1 CP hCP kP _ hNp
  rw [← hA, ← hD] at hNn
  obtain ⟨N, hNd⟩ : ∃ N, N = 3 + 3 * G.arcs.length + G.n + time1 + time2 := ⟨_, rfl⟩
  rw [← hNd] at hNn ⊢
  obtain ⟨n, hnd⟩ : ∃ n, n = G.n := ⟨_, rfl⟩
  rw [← hnd] at hNn hW hn2 ⊢
  have hn1 : 1 ≤ n := by omega
  have e1 : n ^ D ≤ n ^ E := Nat.pow_le_pow_right hn1 (by omega)
  have e2 : n ^ (p + q) ≤ n ^ E := Nat.pow_le_pow_right hn1 (by omega)
  have e3 : 1 ≤ n ^ E := Nat.one_le_pow _ _ (by omega)
  have e4 : A * n ^ D ≤ A * n ^ E := Nat.mul_le_mul_left _ e1
  have key : 300 * (N + 1 + n ^ (p + q)) ≤ 300 * (A + 2) * n ^ E := by
    have : 300 * (A + 2) * n ^ E = 300 * (A * n ^ E) + 600 * n ^ E := by ring
    rw [this]; generalize A * n ^ E = AZ at *; generalize n ^ E = Z at *; omega
  have hc0 : 300 * (A + 2) < 2 ^ c0 := by rw [hc0d]; exact Nat.lt_log2_self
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
  calc 300 * (N + 1 + n ^ (p + q)) ≤ 300 * (A + 2) * n ^ E := key
    _ ≤ 2 ^ c0 * 2 ^ ((l + 1) * E) := Nat.mul_le_mul (le_of_lt hc0) hnE
    _ = 2 ^ ((l + 1) * E + c0) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ (W - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ}

def insMag : WordInstruction → ℕ
  | .scalar (.one a) => a.natAbs
  | .scalar (.add a b c) => a.natAbs + b.natAbs + c.natAbs
  | .scalar (.sub a b c) => a.natAbs + b.natAbs + c.natAbs
  | .scalar (.mul a b c) => a.natAbs + b.natAbs + c.natAbs
  | .scalar (.load a b) => a.natAbs + b.natAbs
  | .scalar (.store a b) => a.natAbs + b.natAbs
  | .scalar (.bltz a _) => a.natAbs
  | .scalar .accept => 0
  | .scalar .reject => 0
  | .flow r s => r.natAbs + s.natAbs

def PMag (P : WordProgram) : ℕ := (P.map insMag).sum + P.length

theorem inR_of_natAbs {a : ℤ} (h : a.natAbs < 2 ^ (W - 1)) : InR W a := by
  have h' : (a.natAbs : ℤ) < 2 ^ (W - 1) := by exact_mod_cast h
  constructor <;> omega

theorem pgood (P : WordProgram) (h : PMag P < 2 ^ (W - 1)) :
    (∀ ins ∈ P, InsGood W ins) ∧ P.length < 2 ^ (W - 1) := by
  refine ⟨fun ins hi => ?_, by unfold PMag at h; omega⟩
  have hle : insMag ins ≤ (P.map insMag).sum := List.le_sum_of_mem (List.mem_map_of_mem hi)
  have hm : insMag ins < 2 ^ (W - 1) := by unfold PMag at h; omega
  rcases ins with i | ⟨r, s⟩
  · cases i <;> simp only [insMag, InsGood] at hm ⊢ <;>
      first
      | trivial
      | exact inR_of_natAbs (by omega)
      | exact ⟨inR_of_natAbs (by omega), inR_of_natAbs (by omega)⟩
      | exact ⟨inR_of_natAbs (by omega), inR_of_natAbs (by omega), inR_of_natAbs (by omega)⟩
  · simp only [insMag, InsGood] at hm ⊢
    exact ⟨inR_of_natAbs (by omega), inR_of_natAbs (by omega)⟩

theorem capsum_le (G : IntegerInput) (p q : ℕ) (h : G.polynomial p q) :
    (G.arcs.map IntegerArc.capacity).sum ≤ G.n ^ (p + q) := by
  have h1 : (G.arcs.map IntegerArc.capacity).sum ≤ (G.arcs.map IntegerArc.capacity).length • G.n ^ q :=
    List.sum_le_card_nsmul _ _ (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact h.2 e he)
  rw [List.length_map, smul_eq_mul] at h1
  rw [pow_add]
  exact le_trans h1 (Nat.mul_le_mul_right _ h.1)

theorem rev_n (G : IntegerInput) : G.reverse.n = G.n := rfl

theorem rev_len (G : IntegerInput) : G.reverse.arcs.length = G.arcs.length := by
  simp [IntegerInput.reverse]

theorem rev_valid {G : IntegerInput} (hG : G.Valid) : G.reverse.Valid := by
  refine ⟨hG.1, fun e he => ?_⟩
  simp only [IntegerInput.reverse, List.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  exact ⟨(hG.2 a ha).2, (hG.2 a ha).1⟩

theorem rev_poly {G : IntegerInput} {p q : ℕ} (h : G.polynomial p q) : G.reverse.polynomial p q := by
  refine ⟨by rw [rev_len, rev_n]; exact h.1, fun e he => ?_⟩
  simp only [IntegerInput.reverse, List.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  exact h.2 a ha

theorem cut_sumIn (G : IntegerInput) (hG : G.Valid) (X : Finset ℕ) :
    cut G.network X = (sumIn G.arcs X : ℝ) := by
  unfold cut weight IntegerInput.network sumIn
  simp only [List.map_map]
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have := (hG.2 e he).1
  simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_range]
  by_cases h1 : e.tail ∈ X <;> by_cases h2 : e.head ∈ X <;> simp [h1, h2, this]

theorem cut_sumOut (G : IntegerInput) (hG : G.Valid) (Y : Finset ℕ) :
    cut G.network (G.network.vertices \ Y) = (sumOut G.arcs Y : ℝ) := by
  unfold cut weight IntegerInput.network sumOut
  simp only [List.map_map]
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have h3 := (hG.2 e he).1
  have h4 := (hG.2 e he).2
  simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_range]
  by_cases h1 : e.tail ∈ Y <;> by_cases h2 : e.head ∈ Y <;> simp [h1, h2, h3, h4]

theorem flowVolume_append (a b : List IntegerQuery) :
    flowVolume (a ++ b) = flowVolume a + flowVolume b := by
  simp [flowVolume, List.map_append, List.sum_append]

theorem polylog_ge_one (n m k : ℕ) (hn : 2 ≤ n) : 1 ≤ polylog n m k := by
  unfold polylog
  have : 1 ≤ Real.log (2 + (n : ℝ) + m) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have : (4 : ℝ) ≤ 2 + n + m := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    linarith
  exact one_le_pow₀ this

theorem polylog_mono (n m k : ℕ) (hn : 2 ≤ n) : polylog n m k ≤ polylog n m (k + 2) := by
  unfold polylog
  have h1 : 1 ≤ Real.log (2 + (n : ℝ) + m) := by
    have := polylog_ge_one n m 1 hn; unfold polylog at this; simpa using this
  exact pow_le_pow_right₀ h1 (by omega)

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP

open ChenCapacityTerminals.Exact

noncomputable def amass (Gp : IntegerInput) (r v : ℕ) : ℕ := normalizedMass Gp.network r v

def tcap (Gp : IntegerInput) : ℕ := (Gp.arcs.map IntegerArc.capacity).sum

def msz (Gp : IntegerInput) : ℕ := Gp.n + Gp.arcs.length

def icut (arcs : List IntegerArc) (X : Finset ℕ) : ℕ :=
  (arcs.map fun e => if e.tail ∉ X ∧ e.head ∈ X then e.capacity else 0).sum

def ceilSqrt (n : ℕ) : ℕ := if Nat.sqrt n * Nat.sqrt n = n then Nat.sqrt n else Nat.sqrt n + 1

structure INode where
  k : ℕ
  rt : ℕ
  arcs : List IntegerArc
  J : List ℕ
  phi : List ℕ

def INode.ph (nd : INode) (x : ℕ) : ℕ := nd.phi.getD x 0

def INode.net (nd : INode) : IntegerInput := ⟨nd.k, nd.arcs⟩

def halfL (J : List ℕ) : List ℕ := J.take (J.length / 2)
def halfR (J : List ℕ) : List ℕ := J.drop (J.length / 2)

def encQI (nd : INode) (H : List ℕ) (U : ℕ) : IntegerQuery :=
  ⟨⟨nd.k + 1, nd.arcs ++ H.map (fun t => ⟨t, nd.k, U⟩)⟩, nd.rt, nd.k⟩

def leafQI (nd : INode) (t : ℕ) : IntegerQuery := ⟨nd.net, nd.rt, t⟩

def rankI (S : Finset ℕ) (x : ℕ) : ℕ := ((List.range x).filter (· ∈ S)).length

def INode.child (nd : INode) (H : List ℕ) (S : Finset ℕ) : INode :=
  let B := (List.range nd.k).filter (· ∈ S)
  { k := B.length + 1
    rt := B.length
    arcs := (nd.arcs.filter (fun e => e.head ∈ S ∧ e.head < nd.k)).map (fun e =>
      ⟨if e.tail ∈ S ∧ e.tail < nd.k then rankI S e.tail else B.length, rankI S e.head, e.capacity⟩)
    J := (H.filter (fun t => t ∈ S ∧ t < nd.k)).map (rankI S)
    phi := B.map nd.ph ++ [nd.ph nd.rt] }

def leafVal (nd : INode) (S : Finset ℕ) : ℕ := icut nd.arcs S

def shoreList (nd : INode) (S : Finset ℕ) : List ℕ :=
  ((List.range nd.k).filter (· ∈ S)).map nd.ph

inductive Comp where
  | leaf (nd : INode) (t : ℕ)
  | enc (nd : INode) (H : List ℕ)

def Comp.query (U : ℕ) : Comp → IntegerQuery
  | .leaf nd t => leafQI nd t
  | .enc nd H => encQI nd H U

def nodeComps (nd : INode) : List Comp :=
  if nd.J.length ≤ 1 then [.leaf nd (nd.J.headD 0)]
  else [.enc nd (halfL nd.J), .enc nd (halfR nd.J)]

def cmap (Q : IntegerQuery) (off x : ℕ) : ℕ :=
  if x = Q.source then 0 else if x = Q.sink then 1 else off + x

def joinOffs : List IntegerQuery → ℕ → List ℕ
  | [], _ => []
  | Q :: qs, off => off :: joinOffs qs (off + Q.graph.n)

def joinArcs : List IntegerQuery → ℕ → List IntegerArc
  | [], _ => []
  | Q :: qs, off => Q.graph.arcs.map (fun e => ⟨cmap Q off e.tail, cmap Q off e.head, e.capacity⟩) ++
      joinArcs qs (off + Q.graph.n)

def joinN (qs : List IntegerQuery) : ℕ := 2 + (qs.map fun Q => Q.graph.n).sum

def joinQ (qs : List IntegerQuery) : IntegerQuery := ⟨⟨joinN qs, joinArcs qs 2⟩, 0, 1⟩

def projShore (Q : IntegerQuery) (off : ℕ) (X : Finset ℕ) : Finset ℕ :=
  (Finset.range Q.graph.n).filter (fun x => cmap Q off x ∈ X)

def packGo {α : Type} (sz : α → ℕ × ℕ) (nB mB : ℕ) : List α → List α → ℕ → ℕ → List (List α)
  | [], cur, _, _ => if cur = [] then [] else [cur.reverse]
  | x :: xs, cur, a, b =>
    if nB ≤ a + (sz x).1 ∨ mB ≤ b + (sz x).2 then (x :: cur).reverse :: packGo sz nB mB xs [] 0 0
    else packGo sz nB mB xs (x :: cur) (a + (sz x).1) (b + (sz x).2)

def pack {α : Type} (sz : α → ℕ × ℕ) (nB mB : ℕ) (xs : List α) : List (List α) :=
  packGo sz nB mB xs [] 0 0

def qsz (Q : IntegerQuery) : ℕ × ℕ := (Q.graph.n, Q.graph.arcs.length)

structure LvlOut where
  trace : List IntegerQuery
  cands : List (ℕ × List ℕ)
  next : List INode

def compRes (U : ℕ) (c : Comp) (S : Finset ℕ) : List (ℕ × List ℕ) × List INode :=
  match c with
  | .leaf nd _ => (if leafVal nd S < U then [(leafVal nd S, shoreList nd S)] else [], [])
  | .enc nd H => ([], if (nd.child H S).J = [] then [] else [nd.child H S])

def blockOut (O : IntegerQuery → IntegerAnswer) (U : ℕ) (cs : List Comp) : LvlOut :=
  let qs := cs.map (Comp.query U)
  let X := (O (joinQ qs)).shore
  let res := (cs.zip (joinOffs qs 2)).map (fun p => compRes U p.1 (projShore (p.1.query U) p.2 X))
  ⟨[joinQ qs], (res.map Prod.fst).flatten, (res.map Prod.snd).flatten⟩

def levelOut (O : IntegerQuery → IntegerAnswer) (U nB mB : ℕ) (lvl : List INode) : LvlOut :=
  let outs := (pack (fun c => qsz (Comp.query U c)) nB mB (lvl.flatMap nodeComps)).map (blockOut O U)
  ⟨(outs.map LvlOut.trace).flatten, (outs.map LvlOut.cands).flatten, (outs.map LvlOut.next).flatten⟩

def batchGo (O : IntegerQuery → IntegerAnswer) (U nB mB : ℕ) :
    ℕ → List INode → List IntegerQuery × List (ℕ × List ℕ)
  | 0, _ => ([], [])
  | f + 1, lvl =>
    if lvl = [] then ([], []) else
      let o := levelOut O U nB mB lvl
      let r := batchGo O U nB mB f o.next
      (o.trace ++ r.1, o.cands ++ r.2)

def gNode (Gp : IntegerInput) (r : ℕ) : INode := ⟨Gp.n, r, Gp.arcs, [], List.range Gp.n⟩

def regionS (n r : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun v => v ≠ r ∧ v ∉ A)

def listOf (n : ℕ) (S : Finset ℕ) : List ℕ := (List.range n).filter (· ∈ S)

def bRoot (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (J : List ℕ) : INode :=
  (gNode Gp r).child J (regionS Gp.n r A)

def testD (n d : ℕ) : ℕ := 3 * d * terminalCoefficient n d

noncomputable def testQ (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (d L : ℕ) : IntegerQuery :=
  let nd := bRoot Gp r A []
  ⟨⟨nd.k + 1, nd.arcs.map (fun e => ⟨e.tail, e.head, testD Gp.n d * e.capacity⟩) ++
      ((List.range nd.k).filter (· ≠ nd.rt)).map (fun x => ⟨x, nd.k, L * amass Gp r (nd.ph x)⟩)⟩,
    nd.rt, nd.k⟩

noncomputable def testTotal (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (L : ℕ) : ℕ :=
  (((List.range (bRoot Gp r A []).k).filter (· ≠ (bRoot Gp r A []).rt)).map
    (fun x => L * amass Gp r ((bRoot Gp r A []).ph x))).sum

noncomputable abbrev testPass (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r : ℕ)
    (A : Finset ℕ) (d L : ℕ) : Prop :=
  testTotal Gp r A L ≤ icut (testQ Gp r A d L).graph.arcs (O (testQ Gp r A d L)).shore

def probeQ (Gp : IntegerInput) (r p : ℕ) : IntegerQuery := ⟨Gp, r, p⟩

def probeCand (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r p : ℕ) : ℕ × List ℕ :=
  (icut Gp.arcs (O (probeQ Gp r p)).shore, listOf Gp.n (O (probeQ Gp r p)).shore)

structure SOut where
  trace : List IntegerQuery
  cands : List (ℕ × List ℕ)
  stg : ℕ
  bb : List (ℕ × ℕ)

def SOut.app (a b : SOut) : SOut :=
  ⟨a.trace ++ b.trace, a.cands ++ b.cands, a.stg + b.stg, a.bb ++ b.bb⟩

def SOut.nil : SOut := ⟨[], [], 0, []⟩

noncomputable def stageGo (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ)
    (Gp : IntegerInput) (r L : ℕ) : ℕ → ℕ → Finset ℕ → SOut
  | 0, _, _ => SOut.nil
  | f + 1, d, A =>
    if regionS Gp.n r A = ∅ then ⟨[], [], 1, []⟩ else
    if ¬ testPass O Gp r A d L then ⟨[testQ Gp r A d L], [], 1, []⟩ else
    let g := max 1 (d / 2)
    let J : Finset ℕ := if 1 < g then Tf g ∩ regionS Gp.n r A else regionS Gp.n r A
    let bt : List IntegerQuery × List (ℕ × List ℕ) :=
      if listOf Gp.n J = [] then ([], [])
      else batchGo O (2 * L) Gp.n (msz Gp) ((listOf Gp.n J).length + 1)
        [bRoot Gp r A (listOf Gp.n J)]
    let rest : SOut := if 1 < g then stageGo O Tf Gp r L f g (A ∪ J) else SOut.nil
    SOut.app ⟨testQ Gp r A d L :: bt.1, bt.2, 1, if 1 < g then [(L, g)] else []⟩ rest

noncomputable def scaleOut (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ)
    (Gp : IntegerInput) (r L : ℕ) : SOut :=
  let d0 := ceilSqrt Gp.n
  let ps := listOf Gp.n (Tf d0)
  SOut.app ⟨ps.map (probeQ Gp r), ps.map (probeCand O Gp r), 1, [(L, d0)]⟩
    (stageGo O Tf Gp r L (Gp.n + 1) d0 (Tf d0))

def nScales (Gp : IntegerInput) : ℕ := Nat.clog 2 (tcap Gp)

noncomputable def schedAll (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → ℕ → Finset ℕ)
    (Gp : IntegerInput) (r : ℕ) : SOut :=
  ((List.range (nScales Gp + 1)).map fun i => scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).foldr
    SOut.app SOut.nil

def v0 (r : ℕ) : ℕ := if r = 0 then 1 else 0

def initCand (Gp : IntegerInput) (r : ℕ) : ℕ × List ℕ := (icut Gp.arcs {v0 r}, [v0 r])

def bestOf (init : ℕ × List ℕ) (cs : List (ℕ × List ℕ)) : ℕ × List ℕ :=
  cs.foldl (fun b c => if c.1 < b.1 then c else b) init

noncomputable def reachSet (G : IntegerInput) (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range G.n).filter (fun v => PositiveReachable G.network r v)

def inArcs (G : IntegerInput) (r v : ℕ) : List IntegerArc :=
  if v = r then [] else G.arcs.filter (fun e => e.head = v ∧ e.tail ≠ v ∧ 0 < e.capacity)

def firstTails (l : List IntegerArc) : List ℕ :=
  l.foldl (fun acc e => if e.tail ∈ acc then acc else acc ++ [e.tail]) []

def prepArcs (G : IntegerInput) (r : ℕ) : List IntegerArc :=
  (List.range G.n).flatMap fun v => (firstTails (inArcs G r v)).map fun u =>
    ⟨u, v, (((inArcs G r v).filter (fun e => e.tail = u)).map IntegerArc.capacity).sum⟩

def prepG (G : IntegerInput) (r : ℕ) : IntegerInput := ⟨G.n, prepArcs G r⟩

def PrepOK (G : IntegerInput) (r : ℕ) (Gp : IntegerInput) : Prop :=
  Gp.n = G.n ∧ Prepared Gp.network r ∧
  (∀ X : Finset ℕ, X ⊆ Finset.range G.n → r ∉ X → cut Gp.network X = cut G.network X) ∧
  Gp.n + Gp.arcs.length ≤ supportSize G ∧ tcap Gp ≤ tcap G

noncomputable def finalShore (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → ℕ → Finset ℕ)
    (G Gp : IntegerInput) (r : ℕ) : Finset ℕ :=
  if reachSet G r = Finset.range G.n then
    ((bestOf (initCand Gp r) (schedAll O Tf Gp r).cands).2).toFinset
  else Finset.range G.n \ reachSet G r

noncomputable def finalTrace (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → ℕ → Finset ℕ)
    (G Gp : IntegerInput) (r : ℕ) : List IntegerQuery :=
  if reachSet G r = Finset.range G.n then (schedAll O Tf Gp r).trace else []

end ChenCapacityTerminals.Exact.SP


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP

open ChenCapacityTerminals.Exact

noncomputable def twords (Gp : IntegerInput) (r d L : ℕ) : List ℤ :=
  terminalWords Gp r d (L : ℚ) (amass Gp r) (3 * d)

def BBRun (PT : List TrulySubcubicAPSP.Instr) (W : ℕ) (Gp : IntegerInput) (r L d ticks : ℕ)
    (m : ℤ → BitVec W) : Prop :=
  TrulySubcubicAPSP.exec PT ticks 0 (TrulySubcubicAPSP.loadWords W (twords Gp r d L)) = some (true, m)

noncomputable def tfOf (PT : List TrulySubcubicAPSP.Instr) (W : ℕ) (Gp : IntegerInput) (r : ℕ)
    (L d : ℕ) : Finset ℕ := by
  classical
  exact if h : ∃ p : ℕ × (ℤ → BitVec W), BBRun PT W Gp r L d p.1 p.2 then
    wordShore h.choose.2 (twords Gp r d L).length Gp.n else ∅

def TfOK (Gp : IntegerInput) (r : ℕ) (C : ℝ) (Tf : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ i ≤ nScales Gp, ∀ d, 1 ≤ d → d ≤ Gp.n →
    Tf (2 ^ i) d ⊆ Finset.range Gp.n \ {r} ∧
    ((Tf (2 ^ i) d).card : ℝ) ≤ C * ((Gp.n : ℝ) / d) * Real.log (2 + (Gp.arcs.length : ℝ)) +
      (mass (amass Gp r) (Finset.range Gp.n) : ℝ) / ((3 * d + 1 : ℕ) : ℝ) ∧
    (RootLowerBound Gp.network r ((2 ^ i : ℕ) : ℝ) →
      ∀ X ⊆ Finset.range Gp.n \ (Tf (2 ^ i) d ∪ {r}),
        (mass (amass Gp r) X : ℝ) ≤
          (terminalCoefficient Gp.n d : ℝ) * ((3 * d : ℕ) : ℝ) * cut Gp.network X / ((2 ^ i : ℕ) : ℝ))

def PrepCorrect : Prop :=
  ∀ (G : IntegerInput) (r : ℕ), G.Valid → r < G.n → reachSet G r = Finset.range G.n →
    PrepOK G r (prepG G r)

def ZeroCorrect : Prop :=
  ∀ (G : IntegerInput) (r : ℕ), G.Valid → r < G.n → reachSet G r ≠ Finset.range G.n →
    OptimalRoot G.network r (Finset.range G.n \ reachSet G r)

def SchedCorrect : Prop :=
  ∀ (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ) (Gp : IntegerInput) (C : ℝ)
    (Tf : ℕ → ℕ → Finset ℕ),
    LawfulWordOracle O → G.Valid → r < G.n → PrepOK G r Gp → TfOK Gp r C Tf →
    OptimalRoot G.network r ((bestOf (initCand Gp r) (schedAll O Tf Gp r).cands).2.toFinset)

def capB (Gp : IntegerInput) : ℕ := testD Gp.n Gp.n * tcap Gp + 4 * (Gp.n + 1) * (tcap Gp + 1)

def SchedValid : Prop :=
  ∀ (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ) (Gp : IntegerInput) (C : ℝ)
    (Tf : ℕ → ℕ → Finset ℕ),
    LawfulWordOracle O → G.Valid → r < G.n → PrepOK G r Gp → TfOK Gp r C Tf →
    (∀ Q ∈ (schedAll O Tf Gp r).trace,
      Q.Valid ∧ Q.graph.n ≤ 3 * G.n + 4 ∧ Q.graph.arcs.length ≤ 3 * msz Gp ∧
      ∀ e ∈ Q.graph.arcs, e.capacity ≤ capB Gp) ∧
    (∀ c ∈ (schedAll O Tf Gp r).cands, c.1 ≤ (msz Gp + 1) * capB Gp ∧ c.2.length ≤ G.n ∧
      ∀ v ∈ c.2, v < G.n)

def SchedCount : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧
    ∀ (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ) (Gp : IntegerInput)
      (Tf : ℕ → ℕ → Finset ℕ),
      LawfulWordOracle O → G.Valid → r < G.n → PrepOK G r Gp → TfOK Gp r C Tf →
      ((schedAll O Tf Gp r).trace.length : ℝ) ≤
          K * (nScales Gp + 1) * Real.sqrt G.n * (Real.log (2 + (msz Gp : ℝ))) ^ 4 ∧
      ((schedAll O Tf Gp r).stg : ℝ) ≤ K * (nScales Gp + 1) * Real.log (2 + (msz Gp : ℝ)) ∧
      ((schedAll O Tf Gp r).bb.length : ℝ) ≤ K * (nScales Gp + 1) * Real.log (2 + (msz Gp : ℝ)) ∧
      (∀ p ∈ (schedAll O Tf Gp r).bb, (∃ i ≤ nScales Gp, p.1 = 2 ^ i) ∧ 1 ≤ p.2 ∧ p.2 ≤ G.n) ∧
      (((schedAll O Tf Gp r).bb.map Prod.snd).sum : ℝ) ≤
          K * (nScales Gp + 1) * (Real.sqrt G.n + 1)

def bbCost (T S : ℕ) : ℕ := (T + S + 8) * (Nat.size (T + S + 8) + 2) ^ 2

def ImplOK (PT : List TrulySubcubicAPSP.Instr) : Prop :=
  ∃ (spP : WordProgram) (cI wB : ℕ), ∀ (G : IntegerInput) (r W : ℕ) (T : ℕ → ℕ)
    (O : IntegerQuery → IntegerAnswer),
    G.Valid → r < G.n → LawfulWordOracle O → Monotone T → wB ≤ W →
    (wB * (G.n + G.arcs.length + tcap G + T G.n + 2)) ^ 20 < 2 ^ (W - 4) →
    (∀ i ≤ nScales (prepG G r), ∀ d, 1 ≤ d → d ≤ G.n →
      ∃ ticks m, ticks ≤ T d ∧ BBRun PT W (prepG G r) r (2 ^ i) d ticks m) →
    ∃ time out,
      WordRun spP O 0 (TrulySubcubicAPSP.loadWords W (inputWords G (some r))) time
        (finalTrace O (tfOf PT W (prepG G r) r) G (prepG G r) r) out ∧
      (∀ v < G.n, (out ((inputWords G (some r)).length + v : ℕ)).toNat ≤ 1) ∧
      wordShore out (inputWords G (some r)).length G.n =
        finalShore O (tfOf PT W (prepG G r) r) G (prepG G r) r ∧
      time ≤ cI * ((G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) +
        flowVolume (finalTrace O (tfOf PT W (prepG G r) r) G (prepG G r) r) +
        (finalTrace O (tfOf PT W (prepG G r) r) G (prepG G r) r).length +
        (if reachSet G r = Finset.range G.n then
          (msz (prepG G r) + 1) * (schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).stg +
          (((schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).bb.map fun p =>
            bbCost (T p.2) (msz (prepG G r))).sum)
         else 0))

end ChenCapacityTerminals.Exact.SP


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPG

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

def ImplOK2 (PT : List TrulySubcubicAPSP.Instr) (C : ℝ) : Prop :=
  ∃ (spP : WordProgram) (cI wB : ℕ), ∀ (G : IntegerInput) (r W : ℕ) (T : ℕ → ℕ)
    (O : IntegerQuery → IntegerAnswer),
    G.Valid → r < G.n → LawfulWordOracle O → Monotone T → wB ≤ W →
    (wB * (G.n + G.arcs.length + tcap G + T G.n + 2)) ^ 20 < 2 ^ (W - 4) →
    (reachSet G r = Finset.range G.n → ∀ i ≤ nScales (prepG G r), ∀ d, 1 ≤ d → d ≤ G.n →
      ∃ ticks m, ticks ≤ T d ∧ BBRun PT W (prepG G r) r (2 ^ i) d ticks m) →
    (reachSet G r = Finset.range G.n → TfOK (prepG G r) r C (tfOf PT W (prepG G r) r)) →
    ∃ time out,
      WordRun spP O 0 (TrulySubcubicAPSP.loadWords W (inputWords G (some r))) time
        (finalTrace O (tfOf PT W (prepG G r) r) G (prepG G r) r) out ∧
      (∀ v < G.n, (out ((inputWords G (some r)).length + v : ℕ)).toNat ≤ 1) ∧
      wordShore out (inputWords G (some r)).length G.n =
        finalShore O (tfOf PT W (prepG G r) r) G (prepG G r) r ∧
      time ≤ cI * ((G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) +
        flowVolume (finalTrace O (tfOf PT W (prepG G r) r) G (prepG G r) r) +
        (finalTrace O (tfOf PT W (prepG G r) r) G (prepG G r) r).length +
        (if reachSet G r = Finset.range G.n then
          (msz (prepG G r) + 1) * (schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).stg +
          (((schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).bb.map fun p =>
            bbCost (T p.2) (msz (prepG G r))).sum)
         else 0))

theorem spg_exec_succ (P : List TrulySubcubicAPSP.Instr) {W : ℕ} :
    ∀ (t pc : ℕ) (m : ℤ → BitVec W) (x : Bool × (ℤ → BitVec W)),
      TrulySubcubicAPSP.exec P t pc m = some x → TrulySubcubicAPSP.exec P (t + 1) pc m = some x := by
  intro t
  induction t with
  | zero => intro pc m x h; simp [TrulySubcubicAPSP.exec] at h
  | succ t ih =>
    intro pc m x h
    rw [TrulySubcubicAPSP.exec] at h ⊢
    cases hI : P.getD pc .reject <;> rw [hI] at h <;> simp only at h ⊢ <;> first | exact ih _ _ _ h | exact h

theorem spg_exec_mono (P : List TrulySubcubicAPSP.Instr) {W : ℕ} (pc : ℕ) (m : ℤ → BitVec W)
    (x : Bool × (ℤ → BitVec W)) (t : ℕ) (h : TrulySubcubicAPSP.exec P t pc m = some x) :
    ∀ k, TrulySubcubicAPSP.exec P (t + k) pc m = some x := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih => rw [← Nat.add_assoc]; exact spg_exec_succ P _ _ _ _ ih

theorem spg_exec_det (P : List TrulySubcubicAPSP.Instr) {W : ℕ} (pc : ℕ) (m : ℤ → BitVec W)
    (x y : Bool × (ℤ → BitVec W)) (t s : ℕ) (hx : TrulySubcubicAPSP.exec P t pc m = some x)
    (hy : TrulySubcubicAPSP.exec P s pc m = some y) : x = y := by
  rcases le_total t s with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [spg_exec_mono P pc m x t hx k] at hy; exact Option.some.inj hy
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [spg_exec_mono P pc m y s hy k] at hx; exact (Option.some.inj hx).symm

theorem spg_tfOf_eq (PT : List TrulySubcubicAPSP.Instr) (W : ℕ) (Gp : IntegerInput) (r L d ticks : ℕ)
    (m : ℤ → BitVec W) (h : BBRun PT W Gp r L d ticks m) :
    tfOf PT W Gp r L d = wordShore m (twords Gp r d L).length Gp.n := by
  classical
  have hex : ∃ p : ℕ × (ℤ → BitVec W), BBRun PT W Gp r L d p.1 p.2 := ⟨(ticks, m), h⟩
  unfold tfOf
  rw [dif_pos hex]
  have hc := hex.choose_spec
  have := spg_exec_det PT 0 _ _ _ _ _ hc h
  have hm : hex.choose.2 = m := congrArg Prod.snd this
  rw [hm]

theorem spg_mass_pos (Gp : IntegerInput) (r : ℕ) (hr : r < Gp.n) :
    0 < mass (amass Gp r) Gp.network.vertices := by
  unfold mass
  have hmem : r ∈ Gp.network.vertices := by simp [IntegerInput.network, hr]
  have h1 : amass Gp r r = 1 := by simp [amass, normalizedMass]
  calc 0 < amass Gp r r := by rw [h1]; norm_num
    _ ≤ ∑ v ∈ Gp.network.vertices, amass Gp r v :=
      Finset.single_le_sum (f := amass Gp r) (fun _ _ => Nat.zero_le _) hmem

theorem spg_params (G : IntegerInput) (r : ℕ) (Gp : IntegerInput) (hP : PrepOK G r Gp)
    (hG : G.Valid) (hr : r < G.n) (i d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ G.n) :
    TerminalParameters Gp r d (((2 ^ i : ℕ) : ℚ)) (amass Gp r) (3 * d) := by
  obtain ⟨hn, hprep, -, -, -⟩ := hP
  refine ⟨⟨by rw [hn]; exact hG.1, fun e he => ?_⟩, hprep, hd1, by rw [hn]; exact hdn,
    by positivity, by omega, spg_mass_pos Gp r (by rw [hn]; exact hr)⟩
  have hv := hprep.1
  have he' : (⟨e.tail, e.head, (e.capacity : ℝ)⟩ : Arc) ∈ Gp.network.arcs := by
    simp only [IntegerInput.network, List.mem_map]; exact ⟨e, he, rfl⟩
  have := hv _ he'
  simp [IntegerInput.network] at this
  exact ⟨this.1, this.2⟩

theorem spg_twords (Gp : IntegerInput) (r d i : ℕ) :
    terminalWords Gp r d (((2 ^ i : ℕ) : ℚ)) (amass Gp r) (3 * d) = twords Gp r d (2 ^ i) := rfl

theorem spg_tfok (PT : List TrulySubcubicAPSP.Instr) (W : ℕ) (C : ℝ) (G Gp : IntegerInput) (r : ℕ)
    (hP : PrepOK G r Gp) (hG : G.Valid) (hr : r < G.n)
    (hshape : ∀ (L : ℚ) (d : ℕ), TerminalParameters Gp r d L (amass Gp r) (3 * d) →
      ∀ c, LegalConstruction Gp.network r d L (amass Gp r) (3 * d) c →
        TerminalShape C Gp.network r d L (amass Gp r) (3 * d) c)
    (hrun : ∀ i ≤ nScales Gp, ∀ d, 1 ≤ d → d ≤ Gp.n → ∃ time,
      TerminalRun PT W time Gp r d (((2 ^ i : ℕ) : ℚ)) (amass Gp r) (3 * d)) :
    TfOK Gp r C (tfOf PT W Gp r) := by
  intro i hi d hd1 hdn
  have hn : Gp.n = G.n := hP.1
  obtain ⟨time, ticks, m, c, hex, hleg, -, hsh, -⟩ := hrun i hi d hd1 hdn
  have hbb : BBRun PT W Gp r (2 ^ i) d ticks m := hex
  have htf := spg_tfOf_eq PT W Gp r (2 ^ i) d ticks m hbb
  rw [← spg_twords] at htf
  rw [hsh] at htf
  have hpar := spg_params G r Gp hP hG hr i d hd1 (by rw [← hn]; exact hdn)
  obtain ⟨h1, h2, h3, -⟩ := hshape _ d hpar c hleg
  have hV : Gp.network.vertices = Finset.range Gp.n := by simp [IntegerInput.network]
  have hcard : Gp.network.vertices.card = Gp.n := by simp [IntegerInput.network]
  have hL : (((((2 ^ i : ℕ) : ℚ)) : ℝ)) = ((2 ^ i : ℕ) : ℝ) := by push_cast; ring
  rw [htf]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hV]; exact h1
  · rw [hV, hcard] at *
    have e1 : (((3 * d + 1 : ℕ)) : ℝ) = ((3 * d + 1 : ℕ) : ℝ) := rfl
    simpa [IntegerInput.network] using h2
  · intro hRLB X hX
    rw [hL] at h3
    have := h3 hRLB X (by rw [hV]; exact hX)
    rw [hcard] at this
    have e3 : (((3 * d : ℕ)) : ℝ) = ((3 * d : ℕ) : ℝ) := rfl
    simpa [hL] using this

end ChenCapacityTerminals.Exact.SP.SPG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP

open ChenCapacityTerminals.Exact

def PackProj : Prop :=
  ∀ (qs : List IntegerQuery), (∀ Q ∈ qs, Q.Valid) → ∀ X : Finset ℕ,
    OptimalPair (joinQ qs).graph.network 0 1 X →
    (joinQ qs).Valid ∧
    ∀ p ∈ qs.zip (joinOffs qs 2),
      OptimalPair p.1.graph.network p.1.source p.1.sink (projShore p.1 p.2 X)

def PackCount : Prop :=
  ∀ {α : Type} (sz : α → ℕ × ℕ) (nB mB : ℕ) (xs : List α), 1 ≤ nB → 1 ≤ mB →
    (pack sz nB mB xs).flatten = xs ∧
    (∀ bl ∈ pack sz nB mB xs, bl ≠ [] ∧
      (bl.map fun x => (sz x).1).sum < nB + (bl.map fun x => (sz x).1).foldr max 0 ∧
      (bl.map fun x => (sz x).2).sum < mB + (bl.map fun x => (sz x).2).foldr max 0) ∧
    ((pack sz nB mB xs).length : ℝ) ≤
      1 + ((xs.map fun x => (sz x).1).sum : ℝ) / nB + ((xs.map fun x => (sz x).2).sum : ℝ) / mB

def GpOK (Gp : IntegerInput) (r : ℕ) : Prop :=
  Prepared Gp.network r ∧ r < Gp.n

def RegionCond (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (L D : ℕ) : Prop :=
  ∀ X ⊆ regionS Gp.n r A, ((L * mass (amass Gp r) X : ℕ) : ℝ) ≤ (D : ℝ) * cut Gp.network X

def TestSound : Prop :=
  ∀ (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (d L : ℕ),
    LawfulWordOracle O → GpOK Gp r → 1 ≤ d → 1 ≤ L → regionS Gp.n r A ≠ ∅ →
    testPass O Gp r A d L → RegionCond Gp r A L (testD Gp.n d)

def TestComplete : Prop :=
  ∀ (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (d L : ℕ),
    LawfulWordOracle O → GpOK Gp r → 1 ≤ d → 1 ≤ L → regionS Gp.n r A ≠ ∅ →
    RegionCond Gp r A L (testD Gp.n d) → testPass O Gp r A d L

def TestValid : Prop :=
  ∀ (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (d L : ℕ),
    GpOK Gp r → 1 ≤ d → regionS Gp.n r A ≠ ∅ →
    (testQ Gp r A d L).Valid ∧ (testQ Gp r A d L).graph.n ≤ Gp.n + 1 ∧
    (testQ Gp r A d L).graph.arcs.length ≤ msz Gp ∧
    ∀ e ∈ (testQ Gp r A d L).graph.arcs,
      e.capacity ≤ testD Gp.n d * tcap Gp + L * (Gp.n + 1)

def batchRes (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ)
    (Jl : List ℕ) (L : ℕ) : List IntegerQuery × List (ℕ × List ℕ) :=
  batchGo O (2 * L) Gp.n (msz Gp) (Jl.length + 1) [bRoot Gp r A Jl]

def BatchHyp (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ)
    (Jl : List ℕ) (L D : ℕ) : Prop :=
  LawfulWordOracle O ∧ GpOK Gp r ∧ 1 ≤ L ∧ 1 ≤ D ∧
  (∃ J : Finset ℕ, J.Nonempty ∧ J ⊆ regionS Gp.n r A ∧ Jl = listOf Gp.n J) ∧
  RegionCond Gp r A L D

def BatchValid : Prop :=
  ∀ (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (Jl : List ℕ)
    (L D : ℕ), BatchHyp O Gp r A Jl L D →
    (∀ Q ∈ (batchRes O Gp r A Jl L).1,
      Q.Valid ∧ Q.graph.n ≤ 3 * Gp.n + 4 ∧ Q.graph.arcs.length ≤ 3 * msz Gp ∧
      ∀ e ∈ Q.graph.arcs, e.capacity ≤ 2 * L + tcap Gp) ∧
    (∀ c ∈ (batchRes O Gp r A Jl L).2,
      c.2.toFinset ⊆ regionS Gp.n r A ∧ c.2.toFinset.Nonempty ∧ c.2.length ≤ Gp.n ∧
      (c.1 : ℝ) = cut Gp.network c.2.toFinset ∧ c.1 < 2 * L)

def BatchCover : Prop :=
  ∀ (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (Jl : List ℕ)
    (L D : ℕ), BatchHyp O Gp r A Jl L D →
    ∀ t ∈ Jl, ∀ Y ⊆ regionS Gp.n r A, t ∈ Y → cut Gp.network Y < 2 * L →
      ∃ c ∈ (batchRes O Gp r A Jl L).2, (c.1 : ℝ) ≤ cut Gp.network Y

def BatchCount : Prop :=
  ∀ (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (Jl : List ℕ)
    (L D : ℕ), BatchHyp O Gp r A Jl L D →
    ((batchRes O Gp r A Jl L).1.length : ℝ) ≤
      ((Nat.clog 2 Jl.length : ℝ) + 2) * (3 + (4 * (D : ℝ) + 6) * Jl.length / Gp.n)

def levels (O : IntegerQuery → IntegerAnswer) (U nB mB : ℕ) : ℕ → List INode → List (List INode)
  | 0, _ => []
  | f + 1, lvl => if lvl = [] then [] else lvl :: levels O U nB mB f (levelOut O U nB mB lvl).next

def BatchNodesWF : Prop :=
  ∀ (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r : ℕ) (A : Finset ℕ) (Jl : List ℕ)
    (L D : ℕ), BatchHyp O Gp r A Jl L D →
    ∀ lvl ∈ levels O (2 * L) Gp.n (msz Gp) (Jl.length + 1) [bRoot Gp r A Jl], ∀ nd ∈ lvl,
      nd.J ≠ [] ∧ nd.rt < nd.k ∧ nd.k ≤ Gp.n ∧ nd.arcs.length ≤ msz Gp ∧ nd.phi.length = nd.k ∧
      (∀ e ∈ nd.arcs, e.tail < nd.k ∧ e.head < nd.k ∧ e.capacity ≤ tcap Gp) ∧
      (∀ t ∈ nd.J, t < nd.k ∧ t ≠ nd.rt) ∧ nd.J.Nodup ∧ (∀ x ∈ nd.phi, x < Gp.n) ∧
      ∀ c ∈ nodeComps nd, (c.query (2 * L)).Valid

end ChenCapacityTerminals.Exact.SP


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPN

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spn_log_ge_one (M : ℕ) (hM : 2 ≤ M) : 1 ≤ Real.log (2 + (M : ℝ)) := by
  have h4 : (4 : ℝ) ≤ 2 + (M : ℝ) := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have he : Real.exp 1 ≤ 2 + (M : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact he

theorem spn_pow_le (M k : ℕ) (h : 2 ^ k ≤ 2 + M) : (k : ℝ) ≤ 2 * Real.log (2 + (M : ℝ)) := by
  have h2 : ((2 : ℝ) ^ k) ≤ 2 + (M : ℝ) := by exact_mod_cast h
  have hl : Real.log ((2 : ℝ) ^ k) ≤ Real.log (2 + (M : ℝ)) :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hl
  have hl2 := Real.log_two_gt_d9
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

theorem spn_natlog_le (M x : ℕ) (hx : x ≤ M) :
    (Nat.log 2 x : ℝ) ≤ 2 * Real.log (2 + (M : ℝ)) := by
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · subst h0; simp only [Nat.log_zero_right, Nat.cast_zero]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + (M : ℝ) by have := Nat.cast_nonneg (α := ℝ) M; linarith)
    linarith
  · apply spn_pow_le
    have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 hpos)
    omega

theorem spn_clog_le (M x : ℕ) (hx : x ≤ M) :
    (Nat.clog 2 x : ℝ) ≤ 2 * Real.log (2 + (M : ℝ)) + 1 := by
  rcases Nat.lt_or_ge 1 x with h1 | h1
  · have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h1
    have := spn_pow_le M (Nat.clog 2 x).pred (by omega)
    have hc : (Nat.clog 2 x : ℝ) ≤ ((Nat.clog 2 x).pred : ℕ) + 1 := by
      have : Nat.clog 2 x ≤ (Nat.clog 2 x).pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
      exact_mod_cast this
    linarith
  · rw [Nat.clog_of_right_le_one h1]
    simp only [Nat.cast_zero]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + (M : ℝ) by have := Nat.cast_nonneg (α := ℝ) M; linarith)
    linarith

theorem spn_ceilLog_le (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M) :
    (ceilLog₂ n : ℝ) ≤ 2 * Real.log (2 + (M : ℝ)) + 1 := by
  have h1 : ceilLog₂ n ≤ Nat.log2 n + 1 := by
    unfold ceilLog₂; split_ifs <;> omega
  have h2 := spn_pow_le M (Nat.log2 n) (by have := Nat.log2_self_le (n := n) (by omega); omega)
  have : (ceilLog₂ n : ℝ) ≤ (Nat.log2 n : ℕ) + 1 := by exact_mod_cast h1
  linarith

theorem spn_ceilSqrt_sq (n : ℕ) : n ≤ ceilSqrt n * ceilSqrt n := by
  unfold ceilSqrt; split_ifs with h
  · omega
  · exact le_of_lt (Nat.lt_succ_sqrt n)

theorem spn_ceilSqrt_le (n : ℕ) : ceilSqrt n ≤ Nat.sqrt n + 1 := by
  unfold ceilSqrt; split_ifs <;> omega

theorem spn_ceilSqrt_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ ceilSqrt n := by
  have := spn_ceilSqrt_sq n
  rcases Nat.eq_zero_or_pos (ceilSqrt n) with h | h
  · rw [h] at this; omega
  · exact h

theorem spn_ceilSqrt_le_n (n : ℕ) (hn : 2 ≤ n) : ceilSqrt n ≤ n := by
  unfold ceilSqrt; split_ifs
  · exact Nat.sqrt_le_self n
  · have := Nat.sqrt_lt_self (by omega : 1 < n); omega

theorem spn_ceilSqrt_real (n : ℕ) : (ceilSqrt n : ℝ) ≤ Real.sqrt n + 1 := by
  have h1 : (ceilSqrt n : ℝ) ≤ (Nat.sqrt n : ℕ) + 1 := by exact_mod_cast spn_ceilSqrt_le n
  have := Real.nat_sqrt_le_real_sqrt (a := n)
  linarith

theorem spn_div_ceilSqrt (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / (ceilSqrt n : ℝ) ≤ Real.sqrt n := by
  have hd : (0 : ℝ) < ceilSqrt n := by exact_mod_cast spn_ceilSqrt_pos n hn
  rw [div_le_iff₀ hd]
  have hsq : (n : ℝ) ≤ (ceilSqrt n : ℝ) * (ceilSqrt n : ℝ) := by exact_mod_cast spn_ceilSqrt_sq n
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)

  have hc : Real.sqrt n ≤ ceilSqrt n := by
    rw [Real.sqrt_le_left (by positivity)]
    · nlinarith
  nlinarith

theorem spn_listOf_len_card (n : ℕ) (S : Finset ℕ) : (listOf n S).length ≤ S.card := by
  have hnd : (listOf n S).Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro x hx
  simp only [listOf, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.2

theorem spn_listOf_len_le (n : ℕ) (S : Finset ℕ) : (listOf n S).length ≤ n := by
  unfold listOf
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem spn_indeg_sum (l : List Arc) (S : Finset ℕ) :
    ∑ v ∈ S, (l.filter (fun e => e.head = v)).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hsplit : ∑ v ∈ S, ((a :: l).filter (fun e => e.head = v)).length =
        ∑ v ∈ S, ((l.filter (fun e => e.head = v)).length + if a.head = v then 1 else 0) := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases h : a.head = v <;> simp [List.filter_cons, h]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [List.length_cons]
    split_ifs <;> omega

theorem spn_mass_le (Gp : IntegerInput) (r : ℕ) :
    mass (amass Gp r) (Finset.range Gp.n) ≤ 3 * Gp.n := by
  unfold mass amass normalizedMass
  have hcard : Gp.network.vertices.card = Gp.n := by simp [IntegerInput.network]
  have hsize : Gp.network.size = Gp.n + Gp.arcs.length := by
    simp [Network.size, IntegerInput.network]
  rw [hcard, hsize]
  set M := Gp.n + Gp.arcs.length with hM
  have hind : ∑ v ∈ Finset.range Gp.n, indegree Gp.network v ≤ Gp.arcs.length := by
    have := spn_indeg_sum Gp.network.arcs (Finset.range Gp.n)
    simpa [indegree, IntegerInput.network] using this

  have hterm : ∀ v ∈ Finset.range Gp.n,
      (if v = r then 1 else 1 + (Gp.n * indegree Gp.network v + M - 1) / M) ≤
        1 + (Gp.n * indegree Gp.network v + M - 1) / M := by
    intro v _; split_ifs
    · exact Nat.le_add_right _ _
    · exact le_rfl
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · simp [hM0]; omega
  have hdiv : (∑ v ∈ Finset.range Gp.n, (Gp.n * indegree Gp.network v + M - 1) / M) * M ≤
      ∑ v ∈ Finset.range Gp.n, (Gp.n * indegree Gp.network v + M - 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun v _ => Nat.div_mul_le_self _ _)
  have hsum : ∑ v ∈ Finset.range Gp.n, (Gp.n * indegree Gp.network v + M - 1) ≤
      Gp.n * Gp.arcs.length + Gp.n * M := by
    have : ∀ v ∈ Finset.range Gp.n, Gp.n * indegree Gp.network v + M - 1 ≤
        Gp.n * indegree Gp.network v + M := fun v _ => by omega
    refine le_trans (Finset.sum_le_sum this) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have := Nat.mul_le_mul_left Gp.n hind
    omega
  have hle : Gp.n * Gp.arcs.length + Gp.n * M ≤ 2 * Gp.n * M := by
    have : Gp.arcs.length ≤ M := by omega
    have := Nat.mul_le_mul_left Gp.n this
    nlinarith
  have hfin : (∑ v ∈ Finset.range Gp.n, (Gp.n * indegree Gp.network v + M - 1) / M) * M ≤
      (2 * Gp.n) * M := by
    calc _ ≤ _ := hdiv
      _ ≤ _ := hsum
      _ ≤ 2 * Gp.n * M := hle
  have := Nat.le_of_mul_le_mul_right hfin hMpos
  omega

theorem spn_foldr_le (f : SOut → ℝ) (hf : ∀ a b, f (a.app b) = f a + f b) (hnil : f SOut.nil = 0)
    (B : ℝ) : ∀ l : List SOut, (∀ s ∈ l, f s ≤ B) →
      f (l.foldr SOut.app SOut.nil) ≤ l.length * B := by
  intro l
  induction l with
  | nil => intro _; simp [hnil]
  | cons a l ih =>
    intro h
    simp only [List.foldr_cons, List.length_cons]
    rw [hf]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    push_cast; linarith

theorem spn_foldr_bb (l : List SOut) (p : ℕ × ℕ) (hp : p ∈ (l.foldr SOut.app SOut.nil).bb) :
    ∃ s ∈ l, p ∈ s.bb := by
  induction l with
  | nil => simp [SOut.nil] at hp
  | cons a l ih =>
    simp only [List.foldr_cons, SOut.app, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ⟨a, List.mem_cons_self, hp⟩
    · obtain ⟨s, hs, hps⟩ := ih hp
      exact ⟨s, List.mem_cons_of_mem _ hs, hps⟩

end ChenCapacityTerminals.Exact.SP.SPN


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPG

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spg_size_le (x : ℕ) : (Nat.size x : ℝ) ≤ 2 * Real.log (2 + (x : ℝ)) + 1 := by
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · subst h0; simp only [Nat.size_zero, Nat.cast_zero, add_zero]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
  · have hs : 1 ≤ Nat.size x := by
      by_contra hc
      have : Nat.size x ≤ 0 := by omega
      rw [Nat.size_le] at this; omega
    have hp : 2 ^ (Nat.size x - 1) ≤ x := by
      by_contra hc
      push Not at hc
      have : Nat.size x ≤ Nat.size x - 1 := Nat.size_le.2 hc
      omega
    have := SPN.spn_pow_le x (Nat.size x - 1) (by omega)
    have hc : (Nat.size x : ℝ) = ((Nat.size x - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hs]; ring
    linarith

theorem spg_log_le_mul (B x a : ℕ) (h : 2 + x ≤ B ^ a) (_hB : 1 ≤ B) :
    Real.log (2 + (x : ℝ)) ≤ a * Real.log (B : ℝ) := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast h

theorem spg_clog_pow (x : ℕ) : 2 ^ Nat.clog 2 x ≤ 2 * x + 1 := by
  rcases Nat.lt_or_ge 1 x with h1 | h1
  · have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h1
    have hc : 1 ≤ Nat.clog 2 x := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) h1)
    have : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x).pred := by
      rw [← pow_succ']; congr 1; rw [Nat.pred_eq_sub_one]; omega
    omega
  · rw [Nat.clog_of_right_le_one h1]; simp

theorem spg_cap_le_tcap (G : IntegerInput) (e : IntegerArc) (he : e ∈ G.arcs) :
    e.capacity ≤ tcap G := by
  unfold tcap
  exact List.le_sum_of_mem (List.mem_map_of_mem he)

theorem spg_tcap_le (G : IntegerInput) (p q : ℕ) (h : G.polynomial p q) :
    tcap G ≤ G.arcs.length * G.n ^ q := by
  unfold tcap
  have : ∀ x ∈ G.arcs.map IntegerArc.capacity, x ≤ G.n ^ q := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact h.2 e he
  have := List.sum_le_card_nsmul _ _ this
  simpa [smul_eq_mul] using this

theorem spg_coalesce_le (G : IntegerInput) : (coalesce G.network G.n).arcs.length ≤ G.n ^ 2 := by
  classical
  unfold coalesce
  simp only [List.length_map]
  refine le_trans (List.length_filter_le _ _) ?_
  simp [IntegerInput.network, Finset.length_toList, Finset.card_product, sq]

theorem spg_supp_le (G : IntegerInput) : supportSize G ≤ G.n + G.n ^ 2 := by
  unfold supportSize; have := spg_coalesce_le G; omega

theorem spg_n_le_supp (G : IntegerInput) : G.n ≤ supportSize G := by
  unfold supportSize; omega

theorem spg_flowVolume_le (tr : List IntegerQuery) (c : ℕ)
    (h : ∀ Q ∈ tr, Q.graph.n + Q.graph.arcs.length ≤ c) : flowVolume tr ≤ tr.length * c := by
  unfold flowVolume
  have := List.sum_le_card_nsmul (tr.map fun Q => Q.graph.n + Q.graph.arcs.length) c
    (by intro x hx; obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hx; exact h Q hQ)
  simpa [smul_eq_mul] using this

theorem spg_word (wB D E n X W B : ℕ) (hn : 1 ≤ n) (hX : X ≤ D * n ^ E)
    (hB : 20 * (Nat.log2 (wB * D) + 1 + E) + 4 ≤ B) (hW : B * (Nat.log2 n + 1) ≤ W) :
    (wB * X) ^ 20 < 2 ^ (W - 4) := by
  set a := Nat.log2 (wB * D) + 1
  set L := Nat.log2 n + 1
  have h1 : wB * D < 2 ^ a := Nat.lt_log2_self
  have h2 : n < 2 ^ L := Nat.lt_log2_self
  have h3 : n ^ E ≤ 2 ^ (L * E) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h2.le E
  have hnE : 1 ≤ n ^ E := Nat.one_le_pow _ _ hn
  have h4 : wB * X < 2 ^ (a + L * E) := by
    calc wB * X ≤ (wB * D) * n ^ E := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hX
      _ < 2 ^ a * n ^ E := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ ≤ 2 ^ a * 2 ^ (L * E) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (a + L * E) := (pow_add 2 a (L * E)).symm
  have h5 : (wB * X) ^ 20 < (2 ^ (a + L * E)) ^ 20 :=
    Nat.pow_lt_pow_left h4 (by norm_num)
  rw [← pow_mul] at h5
  refine lt_of_lt_of_le h5 (Nat.pow_le_pow_right (by norm_num) ?_)
  have hL : 1 ≤ L := by omega
  have : (20 * (a + E) + 4) * L ≤ B * L := Nat.mul_le_mul_right _ hB
  have : (a + L * E) * 20 + 4 ≤ (20 * (a + E) + 4) * L := by
    have : a ≤ a * L := Nat.le_mul_of_pos_right _ hL
    have : 4 ≤ 4 * L := by omega
    nlinarith
  omega

end ChenCapacityTerminals.Exact.SP.SPG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPG

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

noncomputable def spgT (C1 : ℝ) (k1 Mz d : ℕ) : ℕ :=
  ⌈C1 * d * (Mz : ℝ) * (Real.log (2 + (Mz : ℝ))) ^ k1⌉₊

theorem spg_log_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.log (2 + x) :=
  Real.log_nonneg (by linarith)

theorem spgT_mono (C1 : ℝ) (hC : 0 < C1) (k1 Mz : ℕ) : Monotone (spgT C1 k1 Mz) := by
  intro a b hab
  unfold spgT
  apply Nat.ceil_mono
  have h0 := spg_log_nonneg (Mz : ℝ) (Nat.cast_nonneg _)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have : 0 ≤ (Mz : ℝ) * (Real.log (2 + (Mz : ℝ))) ^ k1 := by positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab' hC.le) this
  simpa [mul_assoc] using this

theorem spgT_le (C1 : ℝ) (hC : 0 < C1) (k1 Mz d : ℕ) :
    (spgT C1 k1 Mz d : ℝ) ≤ C1 * d * Mz * (Real.log (2 + (Mz : ℝ))) ^ k1 + 1 := by
  unfold spgT
  have h0 := spg_log_nonneg (Mz : ℝ) (Nat.cast_nonneg _)
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem spgT_nat (C1 : ℝ) (hC : 0 < C1) (k1 Mz n : ℕ) (hn : 1 ≤ n) (hMz : Mz ≤ n + n ^ 2) :
    spgT C1 k1 Mz n ≤ ⌈C1⌉₊ * 2 * 4 ^ k1 * n ^ (3 + 2 * k1) + 1 := by
  unfold spgT
  rw [Nat.ceil_le]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hMz' : (Mz : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    have : (Mz : ℝ) ≤ n + (n : ℝ) ^ 2 := by exact_mod_cast hMz
    nlinarith
  have hl0 := spg_log_nonneg (Mz : ℝ) (Nat.cast_nonneg _)
  have hl : Real.log (2 + (Mz : ℝ)) ≤ 4 * (n : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + Mz by positivity)
    nlinarith
  have hc : C1 ≤ (⌈C1⌉₊ : ℝ) := Nat.le_ceil C1
  have hlk : (Real.log (2 + (Mz : ℝ))) ^ k1 ≤ (4 * (n : ℝ) ^ 2) ^ k1 := pow_le_pow_left₀ hl0 hl k1
  have e : (4 * (n : ℝ) ^ 2) ^ k1 = 4 ^ k1 * (n : ℝ) ^ (2 * k1) := by rw [mul_pow, ← pow_mul]
  have hM0 : (0 : ℝ) ≤ Mz := Nat.cast_nonneg _
  calc C1 * n * Mz * (Real.log (2 + (Mz : ℝ))) ^ k1
      ≤ (⌈C1⌉₊ : ℝ) * n * (2 * (n : ℝ) ^ 2) * (4 ^ k1 * (n : ℝ) ^ (2 * k1)) := by
        rw [← e]
        have h1 : C1 * n ≤ (⌈C1⌉₊ : ℝ) * n := mul_le_mul_of_nonneg_right hc (by positivity)
        have h2 : C1 * n * Mz ≤ (⌈C1⌉₊ : ℝ) * n * (2 * (n : ℝ) ^ 2) :=
          mul_le_mul h1 hMz' hM0 (by positivity)
        exact mul_le_mul h2 hlk (by positivity) (by positivity)
    _ = ((⌈C1⌉₊ * 2 * 4 ^ k1 * n ^ (3 + 2 * k1) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((⌈C1⌉₊ * 2 * 4 ^ k1 * n ^ (3 + 2 * k1) + 1 : ℕ) : ℝ) := by push_cast; linarith

theorem spg_ell_ge (n m : ℕ) (hn : 2 ≤ n) : 1 ≤ Real.log (2 + (n : ℝ) + m) := by
  have := SPN.spn_log_ge_one (n + m) (by omega)
  push_cast at this; simpa [add_assoc] using this

theorem spg_log_le_ell (n m x a : ℕ) (h : 2 + x ≤ (2 + n + m) ^ a) :
    Real.log (2 + (x : ℝ)) ≤ a * Real.log (2 + (n : ℝ) + m) := by
  have := spg_log_le_mul (2 + n + m) x a h (by omega)
  push_cast at this; exact this

theorem spg_lm_le (n m Mz : ℕ) (h : Mz ≤ n + n ^ 2) :
    Real.log (2 + (Mz : ℝ)) ≤ 2 * Real.log (2 + (n : ℝ) + m) := by
  have := spg_log_le_ell n m Mz 2 (by rw [sq] at h ⊢; nlinarith)
  simpa using this

theorem spg_logn_le (n m : ℕ) (hn : 1 ≤ n) : Real.log (n : ℝ) ≤ Real.log (2 + (n : ℝ) + m) := by
  apply Real.log_le_log (by exact_mod_cast hn)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  linarith

theorem spg_nS_le (n m q tc : ℕ) (hn : 2 ≤ n) (htc : tc ≤ m * n ^ q) :
    (Nat.clog 2 tc : ℝ) + 1 ≤ (2 * q + 4) * Real.log (2 + (n : ℝ) + m) := by
  have h1 := SPN.spn_clog_le tc tc le_rfl
  have hp : 2 + tc ≤ (2 + n + m) ^ (q + 1) := by
    have hq : n ^ q ≤ (2 + n + m) ^ q := Nat.pow_le_pow_left (by omega) q
    have h1q : 1 ≤ n ^ q := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have h2 := spg_log_le_ell n m tc (q + 1) hp
  have h3 := spg_ell_ge n m hn
  push_cast at h2
  nlinarith

end ChenCapacityTerminals.Exact.SP.SPG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPG

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spg_prep_facts (G : IntegerInput) (r : ℕ) (Gp : IntegerInput) (p q : ℕ)
    (hP : PrepOK G r Gp) (hpoly : G.polynomial p q) :
    Gp.n = G.n ∧ msz Gp ≤ supportSize G ∧ msz Gp ≤ G.n + G.n ^ 2 ∧ Gp.arcs.length ≤ G.n ^ 2 ∧
    tcap Gp ≤ G.arcs.length * G.n ^ q ∧ tcap Gp ≤ G.n ^ (p + q) := by
  obtain ⟨hn, -, -, hs, ht⟩ := hP
  have h1 := spg_supp_le G
  have h2 := spg_tcap_le G p q hpoly
  have h3 : G.arcs.length * G.n ^ q ≤ G.n ^ (p + q) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hpoly.1
  unfold msz at *
  refine ⟨hn, hs, by omega, by omega, by omega, by omega⟩

theorem spg_numeric (G : IntegerInput) (r : ℕ) (Gp : IntegerInput) (p q i d : ℕ)
    (hG : G.Valid) (hP : PrepOK G r Gp) (hpoly : G.polynomial p q) (hi : i ≤ nScales Gp)
    (hdn : d ≤ G.n) :
    NumericClass Gp (((2 ^ i : ℕ) : ℚ)) (amass Gp r) (3 * d) 2 (p + q) (p + q + 3) := by
  obtain ⟨hn, -, -, ha, -, ht⟩ := spg_prep_facts G r Gp p q hP hpoly
  have hn2 : 2 ≤ G.n := hG.1
  have hn3 : 3 * G.n ≤ G.n ^ (p + q + 3) := by
    calc 3 * G.n ≤ G.n ^ 3 := by
          have : G.n ^ 3 = G.n * G.n * G.n := by ring
          rw [this]; nlinarith
      _ ≤ G.n ^ (p + q + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨⟨by rw [hn]; exact ha, fun e he => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hn]; exact le_trans (spg_cap_le_tcap Gp e he) ht
  · rw [hn]; omega
  · have hV : Gp.network.vertices = Finset.range Gp.n := by simp [IntegerInput.network]
    rw [hV, hn]
    have := SPN.spn_mass_le Gp r
    rw [hn] at this; omega
  · have h1 : (((2 ^ i : ℕ) : ℚ)).num.natAbs = 2 ^ i := by
      rw [Rat.num_natCast]; simp
    rw [h1, hn]
    have h2 : 2 ^ i ≤ 2 ^ nScales Gp := Nat.pow_le_pow_right (by norm_num) hi
    have h3 := spg_clog_pow (tcap Gp)
    unfold nScales at h2
    have h4 : 2 * G.n ^ (p + q) + 1 ≤ G.n ^ (p + q + 3) := by
      have : G.n ^ (p + q + 3) = G.n ^ (p + q) * (G.n * G.n * G.n) := by ring
      rw [this]
      have : 1 ≤ G.n ^ (p + q) := Nat.one_le_pow _ _ (by omega)
      have : 8 ≤ G.n * G.n * G.n := by nlinarith
      nlinarith
    omega
  · rw [Rat.den_natCast, hn]; exact Nat.one_le_pow _ _ (by omega)

theorem spg_runs (PT : List TrulySubcubicAPSP.Instr) (p q B1 k1 : ℕ) (C1 : ℝ)
    (hT : ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ),
      TerminalParameters G r d L b t → NumericClass G L b t 2 (p + q) (p + q + 3) →
      ∀ W ≥ B1 * (Nat.log2 G.n + 1), ∃ time : ℕ,
        (time : ℝ) ≤ C1 * d * (G.n + G.arcs.length : ℕ) * polylog G.n G.arcs.length k1 ∧
        TerminalRun PT W time G r d L b t)
    (G : IntegerInput) (r : ℕ) (Gp : IntegerInput) (hG : G.Valid) (hr : r < G.n)
    (hP : PrepOK G r Gp) (hpoly : G.polynomial p q) (W : ℕ) (hW : B1 * (Nat.log2 G.n + 1) ≤ W)
    (i : ℕ) (hi : i ≤ nScales Gp) (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ G.n) :
    ∃ time : ℕ, (time : ℝ) ≤ C1 * d * (msz Gp : ℝ) * (Real.log (2 + (msz Gp : ℝ))) ^ k1 ∧
      TerminalRun PT W time Gp r d (((2 ^ i : ℕ) : ℚ)) (amass Gp r) (3 * d) := by
  have hn : Gp.n = G.n := hP.1
  obtain ⟨time, hb, hrun⟩ := hT Gp r d _ _ _ (spg_params G r Gp hP hG hr i d hd1 hdn)
    (spg_numeric G r Gp p q i d hG hP hpoly hi hdn) W (by rw [hn]; exact hW)
  refine ⟨time, ?_, hrun⟩
  unfold polylog at hb; unfold msz
  push_cast at hb ⊢
  simpa [add_assoc] using hb

end ChenCapacityTerminals.Exact.SP.SPG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPG

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spg_bb_sum (C1 : ℝ) (hC1 : 0 < C1) (k1 Mz n : ℕ) (hn : 1 ≤ n) (hMz : Mz ≤ n + n ^ 2)
    (bb : List (ℕ × ℕ)) (hbb : ∀ p ∈ bb, p.2 ≤ n) :
    (((bb.map fun p => bbCost (spgT C1 k1 Mz p.2) Mz).sum : ℕ) : ℝ) ≤
      ((Nat.size (spgT C1 k1 Mz n + Mz + 8) + 2 : ℕ) : ℝ) ^ 2 *
        (C1 * Mz * (Real.log (2 + (Mz : ℝ))) ^ k1 * ((bb.map Prod.snd).sum : ℕ) +
          bb.length * ((Mz : ℝ) + 9)) := by
  set Qs := Nat.size (spgT C1 k1 Mz n + Mz + 8) + 2
  have h1 : (bb.map fun p => bbCost (spgT C1 k1 Mz p.2) Mz).sum ≤
      (bb.map fun p => Qs ^ 2 * (spgT C1 k1 Mz p.2 + Mz + 8)).sum := by
    apply List.sum_le_sum
    intro p hp
    unfold bbCost
    have hm := spgT_mono C1 hC1 k1 Mz (hbb p hp)
    have : Nat.size (spgT C1 k1 Mz p.2 + Mz + 8) + 2 ≤ Qs :=
      Nat.add_le_add_right (Nat.size_le_size (by omega)) 2
    have := Nat.pow_le_pow_left this 2
    rw [mul_comm]; exact Nat.mul_le_mul_right _ this
  rw [List.sum_map_mul_left] at h1
  have h1' : (((bb.map fun p => bbCost (spgT C1 k1 Mz p.2) Mz).sum : ℕ) : ℝ) ≤
      (Qs : ℝ) ^ 2 * (((bb.map fun p => spgT C1 k1 Mz p.2 + Mz + 8).sum : ℕ) : ℝ) := by
    exact_mod_cast h1
  refine le_trans h1' (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Nat.cast_list_sum, List.map_map]
  have hlm : 0 ≤ C1 * Mz * (Real.log (2 + (Mz : ℝ))) ^ k1 := by
    have := spg_log_nonneg (Mz : ℝ) (Nat.cast_nonneg _); positivity
  calc (bb.map (Nat.cast ∘ fun p => spgT C1 k1 Mz p.2 + Mz + 8)).sum
      ≤ (bb.map fun p => C1 * Mz * (Real.log (2 + (Mz : ℝ))) ^ k1 * (p.2 : ℝ) + ((Mz : ℝ) + 9)).sum := by
        apply List.sum_le_sum
        intro p _
        have := spgT_le C1 hC1 k1 Mz p.2
        simp only [Function.comp, Nat.cast_add, Nat.cast_ofNat]
        nlinarith
    _ = C1 * Mz * (Real.log (2 + (Mz : ℝ))) ^ k1 * (((bb.map Prod.snd).sum : ℕ) : ℝ) +
          bb.length * ((Mz : ℝ) + 9) := by
        rw [List.sum_map_add, List.sum_map_mul_left, Nat.cast_list_sum, List.map_map]
        simp [List.map_const', List.sum_replicate, nsmul_eq_mul, Function.comp_def]; ring

theorem spg_Qs_le (C1 : ℝ) (hC1 : 0 < C1) (k1 Mz n m : ℕ) (hn : 2 ≤ n) (hMz : Mz ≤ n + n ^ 2) :
    ((Nat.size (spgT C1 k1 Mz n + Mz + 8) + 2 : ℕ) : ℝ) ≤
      (2 * ((⌈C1⌉₊ * 2 * 4 ^ k1 : ℕ) + 15 + 2 * k1 : ℝ) + 3) * Real.log (2 + (n : ℝ) + m) := by
  have hT := spgT_nat C1 hC1 k1 Mz n (by omega) hMz
  set D0 := ⌈C1⌉₊ * 2 * 4 ^ k1
  set e := 3 + 2 * k1
  set x := spgT C1 k1 Mz n + Mz + 8
  have hne : 1 ≤ n ^ e := Nat.one_le_pow _ _ (by omega)
  have hn2 : n + n ^ 2 ≤ 2 * n ^ e := by
    have : n ≤ n ^ e := Nat.le_self_pow (by omega) n
    have : n ^ 2 ≤ n ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hx : 2 + x ≤ (D0 + 13) * n ^ e := by
    have : (D0 + 13) * n ^ e = D0 * n ^ e + 13 * n ^ e := by ring
    omega
  have hs := spg_size_le x
  have hl1 : Real.log (2 + (x : ℝ)) ≤ Real.log ((D0 + 13 : ℕ) : ℝ) + e * Real.log (n : ℝ) := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hx
  have hl2 : Real.log ((D0 + 13 : ℕ) : ℝ) ≤ (D0 : ℝ) + 12 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((D0 + 13 : ℕ) : ℝ) by positivity)
    push_cast at this ⊢; linarith
  have hl3 := spg_logn_le n m (by omega)
  have hl := spg_ell_ge n m hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have he : (e : ℝ) = 3 + 2 * k1 := by simp [e]
  push_cast
  rw [he] at hl1
  have hk : (0 : ℝ) ≤ k1 := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ D0 := Nat.cast_nonneg _
  nlinarith

end ChenCapacityTerminals.Exact.SP.SPG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPG

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

noncomputable def spgC5 (K C1 : ℝ) (k1 q : ℕ) : ℝ :=
  4 * K * (2 * q + 4) + (2 * ((⌈C1⌉₊ * 2 * 4 ^ k1 : ℕ) + 15 + 2 * k1 : ℝ) + 3) ^ 2 *
    (2 ^ (k1 + 1) * C1 * K * (2 * q + 4) + 12 * K * (2 * q + 4))

theorem spg_reach_bounds (K C1 : ℝ) (hK : 0 < K) (hC1 : 0 < C1) (k1 p q : ℕ) (G Gp : IntegerInput)
    (r : ℕ) (hG : G.Valid) (hP : PrepOK G r Gp) (hpoly : G.polynomial p q)
    (tr : List IntegerQuery) (stg : ℕ) (bb : List (ℕ × ℕ))
    (hlen : (tr.length : ℝ) ≤ K * (nScales Gp + 1) * Real.sqrt G.n * (Real.log (2 + (msz Gp : ℝ))) ^ 4)
    (hstg : (stg : ℝ) ≤ K * (nScales Gp + 1) * Real.log (2 + (msz Gp : ℝ)))
    (hbbl : (bb.length : ℝ) ≤ K * (nScales Gp + 1) * Real.log (2 + (msz Gp : ℝ)))
    (hbbp : ∀ p ∈ bb, p.2 ≤ G.n)
    (hsum : (((bb.map Prod.snd).sum : ℕ) : ℝ) ≤ K * (nScales Gp + 1) * (Real.sqrt G.n + 1))
    (hQ : ∀ Q ∈ tr, Q.graph.n ≤ 3 * G.n + 4 ∧ Q.graph.arcs.length ≤ 3 * msz Gp) :
    (tr.length : ℝ) ≤ 16 * K * (2 * q + 4) * Real.sqrt G.n *
        (Real.log (2 + (G.n : ℝ) + G.arcs.length)) ^ (k1 + 5) ∧
    (flowVolume tr : ℝ) ≤ 128 * K * (2 * q + 4) * supportSize G * Real.sqrt G.n *
        (Real.log (2 + (G.n : ℝ) + G.arcs.length)) ^ (k1 + 5) ∧
    ((((msz Gp + 1) * stg + (bb.map fun p => bbCost (spgT C1 k1 (msz Gp) p.2) (msz Gp)).sum : ℕ)) : ℝ) ≤
      spgC5 K C1 k1 q * supportSize G * Real.sqrt G.n *
        (Real.log (2 + (G.n : ℝ) + G.arcs.length)) ^ (k1 + 5) := by
  obtain ⟨hn, hMs, hMn, -, htm, -⟩ := spg_prep_facts G r Gp p q hP hpoly
  have hn2 : 2 ≤ G.n := hG.1
  set ℓ := Real.log (2 + (G.n : ℝ) + G.arcs.length) with hℓdef
  set σ := Real.sqrt G.n with hσdef
  set s : ℝ := (supportSize G : ℝ) with hsdef
  set A : ℝ := 2 * q + 4 with hAdef
  set lm := Real.log (2 + (msz Gp : ℝ)) with hlmdef
  set k := k1 + 5
  have hℓ : 1 ≤ ℓ := spg_ell_ge _ _ hn2
  have hσ : 1 ≤ σ := Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ G.n by omega))
  have hsn : (G.n : ℝ) ≤ s := by rw [hsdef]; exact_mod_cast spg_n_le_supp G
  have hn2' : (2 : ℝ) ≤ G.n := by exact_mod_cast hn2
  have hs2 : (2 : ℝ) ≤ s := by linarith
  have hMs' : (msz Gp : ℝ) ≤ s := by rw [hsdef]; exact_mod_cast hMs
  have hA : (nScales Gp : ℝ) + 1 ≤ A * ℓ := spg_nS_le G.n G.arcs.length q (tcap Gp) hn2 htm
  have hlm : lm ≤ 2 * ℓ := spg_lm_le G.n G.arcs.length (msz Gp) hMn
  have hlm0 : 0 ≤ lm := spg_log_nonneg _ (Nat.cast_nonneg _)
  have hA0 : 0 ≤ A := by positivity
  have hnS0 : (0 : ℝ) ≤ (nScales Gp : ℝ) + 1 := by positivity
  have hKA : K * ((nScales Gp : ℝ) + 1) ≤ K * (A * ℓ) := mul_le_mul_of_nonneg_left hA hK.le
  have hp5 : ℓ ^ 5 ≤ ℓ ^ k := pow_le_pow_right₀ hℓ (by omega)
  have hp4 : ℓ ^ 4 ≤ ℓ ^ k := pow_le_pow_right₀ hℓ (by omega)
  have hp3 : ℓ ^ (k1 + 3) ≤ ℓ ^ k := pow_le_pow_right₀ hℓ (by omega)
  have hp2 : ℓ ^ 2 ≤ ℓ ^ k := pow_le_pow_right₀ hℓ (by omega)

  have hL : (tr.length : ℝ) ≤ 16 * K * A * σ * ℓ ^ k := by
    have h1 : lm ^ 4 ≤ (2 * ℓ) ^ 4 := pow_le_pow_left₀ hlm0 hlm 4
    calc (tr.length : ℝ) ≤ K * ((nScales Gp : ℝ) + 1) * σ * lm ^ 4 := hlen
      _ ≤ K * (A * ℓ) * σ * (2 * ℓ) ^ 4 := by gcongr
      _ = 16 * K * A * σ * ℓ ^ 5 := by ring
      _ ≤ 16 * K * A * σ * ℓ ^ k := by gcongr
  refine ⟨hL, ?_, ?_⟩
  ·
    have h1 := spg_flowVolume_le tr (8 * supportSize G) (fun Q hQ' => by
      have := hQ Q hQ'
      have := spg_n_le_supp G
      omega)
    have h2 : (flowVolume tr : ℝ) ≤ tr.length * (8 * s) := by
      rw [hsdef]; exact_mod_cast h1
    calc (flowVolume tr : ℝ) ≤ tr.length * (8 * s) := h2
      _ ≤ (16 * K * A * σ * ℓ ^ k) * (8 * s) := by gcongr
      _ = 128 * K * A * s * σ * ℓ ^ k := by ring
  ·
    have hst : (((msz Gp + 1) * stg : ℕ) : ℝ) ≤ 4 * K * A * s * σ * ℓ ^ k := by
      push_cast
      calc ((msz Gp : ℝ) + 1) * stg ≤ (2 * s) * (K * (A * ℓ) * (2 * ℓ)) := by
            gcongr
            · linarith
            · calc (stg : ℝ) ≤ K * ((nScales Gp : ℝ) + 1) * lm := hstg
                _ ≤ K * (A * ℓ) * (2 * ℓ) := by gcongr
        _ = 4 * K * A * s * 1 * ℓ ^ 2 := by ring
        _ ≤ 4 * K * A * s * σ * ℓ ^ k := by gcongr
    set Λ : ℝ := (((⌈C1⌉₊ * 2 * 4 ^ k1 : ℕ) : ℝ) + 15 + 2 * k1) with hΛ
    have hQs := spg_Qs_le C1 hC1 k1 (msz Gp) G.n G.arcs.length hn2 hMn
    have hbs := spg_bb_sum C1 hC1 k1 (msz Gp) G.n (by omega) hMn bb hbbp
    set Qs : ℝ := ((Nat.size (spgT C1 k1 (msz Gp) G.n + msz Gp + 8) + 2 : ℕ) : ℝ)
    have hQs0 : 0 ≤ Qs := Nat.cast_nonneg _
    have hΛ0 : 0 ≤ Λ := by positivity
    have hQ2 : Qs ^ 2 ≤ ((2 * Λ + 3) * ℓ) ^ 2 := pow_le_pow_left₀ hQs0 hQs 2
    have hlk : lm ^ k1 ≤ (2 * ℓ) ^ k1 := pow_le_pow_left₀ hlm0 hlm k1
    have hσ1 : σ + 1 ≤ 2 * σ := by linarith
    have hin : C1 * (msz Gp : ℝ) * lm ^ k1 * (((bb.map Prod.snd).sum : ℕ) : ℝ) +
        bb.length * ((msz Gp : ℝ) + 9) ≤
        2 ^ (k1 + 1) * C1 * K * A * s * σ * ℓ ^ (k1 + 1) + 12 * K * A * s * ℓ ^ 2 := by
      have e1 : C1 * (msz Gp : ℝ) * lm ^ k1 * (((bb.map Prod.snd).sum : ℕ) : ℝ) ≤
          C1 * s * (2 * ℓ) ^ k1 * (K * (A * ℓ) * (2 * σ)) := by
        gcongr
        calc (((bb.map Prod.snd).sum : ℕ) : ℝ) ≤ K * ((nScales Gp : ℝ) + 1) * (σ + 1) := hsum
          _ ≤ K * (A * ℓ) * (2 * σ) := by gcongr
      have e2 : (bb.length : ℝ) * ((msz Gp : ℝ) + 9) ≤ (K * (A * ℓ) * (2 * ℓ)) * (6 * s) := by
        gcongr
        · calc (bb.length : ℝ) ≤ K * ((nScales Gp : ℝ) + 1) * lm := hbbl
            _ ≤ K * (A * ℓ) * (2 * ℓ) := by gcongr
        · linarith
      have e3 : C1 * s * (2 * ℓ) ^ k1 * (K * (A * ℓ) * (2 * σ)) =
          2 ^ (k1 + 1) * C1 * K * A * s * σ * ℓ ^ (k1 + 1) := by ring
      have e4 : (K * (A * ℓ) * (2 * ℓ)) * (6 * s) = 12 * K * A * s * ℓ ^ 2 := by ring
      linarith
    have hbb2 : ((((bb.map fun p => bbCost (spgT C1 k1 (msz Gp) p.2) (msz Gp)).sum : ℕ)) : ℝ) ≤
        (2 * Λ + 3) ^ 2 * (2 ^ (k1 + 1) * C1 * K * A + 12 * K * A) * s * σ * ℓ ^ k := by
      have hin0 : 0 ≤ C1 * (msz Gp : ℝ) * lm ^ k1 * (((bb.map Prod.snd).sum : ℕ) : ℝ) +
          bb.length * ((msz Gp : ℝ) + 9) := by positivity
      calc ((((bb.map fun p => bbCost (spgT C1 k1 (msz Gp) p.2) (msz Gp)).sum : ℕ)) : ℝ)
          ≤ Qs ^ 2 * (C1 * (msz Gp : ℝ) * lm ^ k1 * (((bb.map Prod.snd).sum : ℕ) : ℝ) +
              bb.length * ((msz Gp : ℝ) + 9)) := hbs
        _ ≤ ((2 * Λ + 3) * ℓ) ^ 2 *
              (2 ^ (k1 + 1) * C1 * K * A * s * σ * ℓ ^ (k1 + 1) + 12 * K * A * s * ℓ ^ 2) := by
            gcongr
        _ = (2 * Λ + 3) ^ 2 * (2 ^ (k1 + 1) * C1 * K * A * s * σ * ℓ ^ (k1 + 3) +
              12 * K * A * s * 1 * ℓ ^ 4) := by ring
        _ ≤ (2 * Λ + 3) ^ 2 * (2 ^ (k1 + 1) * C1 * K * A * s * σ * ℓ ^ k +
              12 * K * A * s * σ * ℓ ^ k) := by gcongr
        _ = (2 * Λ + 3) ^ 2 * (2 ^ (k1 + 1) * C1 * K * A + 12 * K * A) * s * σ * ℓ ^ k := by ring
    have hsplit : ((((msz Gp + 1) * stg + (bb.map fun p => bbCost (spgT C1 k1 (msz Gp) p.2) (msz Gp)).sum : ℕ)) : ℝ) =
        (((msz Gp + 1) * stg : ℕ) : ℝ) +
          ((((bb.map fun p => bbCost (spgT C1 k1 (msz Gp) p.2) (msz Gp)).sum : ℕ)) : ℝ) := by
      push_cast; ring
    rw [hsplit]
    have hC5 : spgC5 K C1 k1 q * s * σ * ℓ ^ k = 4 * K * A * s * σ * ℓ ^ k +
        (2 * Λ + 3) ^ 2 * (2 ^ (k1 + 1) * C1 * K * A + 12 * K * A) * s * σ * ℓ ^ k := by
      unfold spgC5; ring
    rw [hC5]; linarith

end ChenCapacityTerminals.Exact.SP.SPG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPG

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spg_X1 (G : IntegerInput) (p q k : ℕ) (hG : G.Valid) (hpoly : G.polynomial p q) (hk : 1 ≤ k) :
    (((G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2) : ℕ) : ℝ) ≤
      2 * (2 * q + 7) * ((G.n : ℝ) + G.arcs.length) *
        (Real.log (2 + (G.n : ℝ) + G.arcs.length)) ^ k := by
  have hn2 : 2 ≤ G.n := hG.1
  set n := G.n
  set m := G.arcs.length
  have ht := spg_tcap_le G p q hpoly
  have hp1 : 2 + m * n ^ q ≤ (2 + n + m) ^ (q + 1) := by
    have hq : n ^ q ≤ (2 + n + m) ^ q := Nat.pow_le_pow_left (by omega) q
    have h1q : 1 ≤ n ^ q := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; nlinarith
  have hp2 : 2 + (n + m + tcap G) ≤ (2 + n + m) ^ (q + 2) := by
    have h1 : 2 + n + m ≤ (2 + n + m) ^ (q + 1) :=
      Nat.le_self_pow (by omega) _
    have : (2 + n + m) ^ (q + 2) = (2 + n + m) * (2 + n + m) ^ (q + 1) := by ring
    rw [this]; nlinarith
  have hl := spg_log_le_ell n m (n + m + tcap G) (q + 2) hp2
  have hs := spg_size_le (n + m + tcap G)
  have hℓ := spg_ell_ge n m hn2
  have hpk : Real.log (2 + (n : ℝ) + m) ≤ (Real.log (2 + (n : ℝ) + m)) ^ k := by
    calc Real.log (2 + (n : ℝ) + m) = (Real.log (2 + (n : ℝ) + m)) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hℓ hk
  have hsz : ((Nat.size (n + m + tcap G) + 2 : ℕ) : ℝ) ≤ (2 * q + 7) * Real.log (2 + (n : ℝ) + m) := by
    push_cast at hl hs ⊢
    nlinarith
  have hnm : ((n + m + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + m) := by
    push_cast; have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  rw [Nat.cast_mul]
  calc ((n + m + 1 : ℕ) : ℝ) * ((Nat.size (n + m + tcap G) + 2 : ℕ) : ℝ)
      ≤ (2 * ((n : ℝ) + m)) * ((2 * q + 7) * Real.log (2 + (n : ℝ) + m)) := by
        gcongr
    _ ≤ (2 * ((n : ℝ) + m)) * ((2 * q + 7) * (Real.log (2 + (n : ℝ) + m)) ^ k) := by gcongr
    _ = _ := by ring

end ChenCapacityTerminals.Exact.SP.SPG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPG

theorem spg_fin_flow (fv a s σ ℓk Cc : ℝ) (hF : fv ≤ a * s * σ * ℓk) (hC : a ≤ Cc)
    (h0 : 0 ≤ s * σ * ℓk) : fv ≤ Cc * s * σ * ℓk := by
  have := mul_le_mul_of_nonneg_right hC h0
  calc fv ≤ a * s * σ * ℓk := hF
    _ = a * (s * σ * ℓk) := by ring
    _ ≤ Cc * (s * σ * ℓk) := this
    _ = Cc * s * σ * ℓk := by ring

theorem spg_fin_len (len a σ ℓk Cc : ℝ) (hL : len ≤ a * σ * ℓk) (hC : a ≤ Cc)
    (h0 : 0 ≤ σ * ℓk) : len ≤ Cc * σ * ℓk := by
  have := mul_le_mul_of_nonneg_right hC h0
  calc len ≤ a * σ * ℓk := hL
    _ = a * (σ * ℓk) := by ring
    _ ≤ Cc * (σ * ℓk) := this
    _ = Cc * σ * ℓk := by ring

theorem spg_fin_time (cI : ℝ) (hcI : 0 ≤ cI) (time inl X1 fv len br n m s σ ℓk K A C5 q : ℝ)
    (ht : time ≤ cI * (X1 + fv + len + br))
    (hX1 : X1 ≤ 2 * (2 * q + 7) * (n + m) * ℓk)
    (hF : fv ≤ 128 * K * A * s * σ * ℓk) (hL : len ≤ 16 * K * A * σ * ℓk)
    (hB : br ≤ C5 * s * σ * ℓk) (hinl : inl = 3 + 3 * m) (hn : 2 ≤ n) (hm : 0 ≤ m) (hσ : 1 ≤ σ)
    (hs : n ≤ s) (hℓ : 1 ≤ ℓk) (hK : 0 ≤ K) (hA : 0 ≤ A) (hC5 : 0 ≤ C5) (hq : 0 ≤ q) :
    time + inl + n ≤ ((cI * (2 * (2 * q + 7) + 128 * K * A + 16 * K * A + C5) + 5) +
      128 * K * A + 16 * K * A + 5) * (s * σ + n + m) * ℓk := by
  set Z := (s * σ + n + m) * ℓk with hZ
  have hs0 : 0 ≤ s := by linarith
  have hsσ : s ≤ s * σ := by nlinarith
  have hσs : σ ≤ s * σ := by nlinarith
  have hℓ0 : 0 ≤ ℓk := by linarith
  have hZ0 : 0 ≤ Z := by positivity
  have hnm : 0 ≤ (n + m) * ℓk := by positivity
  have e1 : X1 ≤ 2 * (2 * q + 7) * Z := by
    have : (n + m) * ℓk ≤ Z := by rw [hZ]; nlinarith
    have h2 : 0 ≤ 2 * (2 * q + 7) := by positivity
    calc X1 ≤ 2 * (2 * q + 7) * (n + m) * ℓk := hX1
      _ = 2 * (2 * q + 7) * ((n + m) * ℓk) := by ring
      _ ≤ 2 * (2 * q + 7) * Z := mul_le_mul_of_nonneg_left this h2
  have hsσZ : s * σ * ℓk ≤ Z := by rw [hZ]; nlinarith
  have hσZ : σ * ℓk ≤ Z := le_trans (mul_le_mul_of_nonneg_right hσs hℓ0) hsσZ
  have e2 : fv ≤ 128 * K * A * Z := by
    have h2 : 0 ≤ 128 * K * A := by positivity
    calc fv ≤ 128 * K * A * s * σ * ℓk := hF
      _ = 128 * K * A * (s * σ * ℓk) := by ring
      _ ≤ 128 * K * A * Z := mul_le_mul_of_nonneg_left hsσZ h2
  have e3 : len ≤ 16 * K * A * Z := by
    have h2 : 0 ≤ 16 * K * A := by positivity
    calc len ≤ 16 * K * A * σ * ℓk := hL
      _ = 16 * K * A * (σ * ℓk) := by ring
      _ ≤ 16 * K * A * Z := mul_le_mul_of_nonneg_left hσZ h2
  have e4 : br ≤ C5 * Z := by
    calc br ≤ C5 * s * σ * ℓk := hB
      _ = C5 * (s * σ * ℓk) := by ring
      _ ≤ C5 * Z := mul_le_mul_of_nonneg_left hsσZ hC5
  have e5 : time ≤ cI * ((2 * (2 * q + 7) + 128 * K * A + 16 * K * A + C5) * Z) := by
    refine le_trans ht (mul_le_mul_of_nonneg_left ?_ hcI)
    linarith
  have e6 : inl + n ≤ 5 * Z := by
    have : (n + m) ≤ (n + m) * ℓk := by nlinarith
    have : (n + m) * ℓk ≤ Z := by rw [hZ]; nlinarith
    rw [hinl]; linarith
  have e7 : 0 ≤ (128 * K * A + 16 * K * A + 5) * Z := by positivity
  calc time + inl + n ≤ cI * ((2 * (2 * q + 7) + 128 * K * A + 16 * K * A + C5) * Z) + 5 * Z := by
        linarith
    _ = (cI * (2 * (2 * q + 7) + 128 * K * A + 16 * K * A + C5) + 5) * Z := by ring
    _ ≤ (cI * (2 * (2 * q + 7) + 128 * K * A + 16 * K * A + C5) + 5) * Z +
          (128 * K * A + 16 * K * A + 5) * Z := by linarith
    _ = _ := by rw [hZ]; ring

end ChenCapacityTerminals.Exact.SP.SPG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPG

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP

theorem spg_final (hImpl : ∀ (PT : List TrulySubcubicAPSP.Instr) (C : ℝ), 0 < C → ImplOK2 PT C) (hPC : PrepCorrect) (hZC : ZeroCorrect)
    (hSC : SchedCorrect) (hSV : SchedValid) (hCnt : SchedCount)
    (hterm :
      ∃ C : ℝ, ∃ P : List TrulySubcubicAPSP.Instr, 0 < C ∧ TerminalTime P ∧
        ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ),
          TerminalParameters G r d L b t →
          (∃ c, LegalConstruction G.network r d L b t c) ∧
          ∀ c, LegalConstruction G.network r d L b t c →
            TerminalShape C G.network r d L b t c)
    (horacle : ∃ O, LawfulWordOracle O) :
    ∃ P : WordProgram, RootedHeadlineReduction P := by
  obtain ⟨C0, PT, hC0, hTT, hsh⟩ := hterm
  obtain ⟨spP, cI, wB, hI⟩ := hImpl PT C0 hC0
  refine ⟨spP, horacle, fun p q => ?_⟩
  obtain ⟨B1, C1, k1, hB1, hC1, hT⟩ := hTT 2 (p + q) (p + q + 3)
  obtain ⟨K, hK, hcnt⟩ := hCnt C0 hC0
  set A : ℝ := 2 * q + 4 with hA
  set D0 := ⌈C1⌉₊ * 2 * 4 ^ k1 with hD0
  set E := p + q + 3 + 2 * k1 with hE
  set B := B1 + wB + (20 * (Nat.log2 (wB * (D0 + 6)) + 1 + E) + 4) with hB
  set Ct : ℝ := (cI : ℝ) * (2 * (2 * q + 7) + 128 * K * A + 16 * K * A + spgC5 K C1 k1 q) + 5 with hCtdef
  have hA0 : 0 ≤ A := by positivity
  have hC5 : 0 ≤ spgC5 K C1 k1 q := by unfold spgC5; positivity
  have hCt : 0 ≤ Ct := by positivity
  clear_value Ct
  have hKA0 : 0 ≤ K * A := mul_nonneg hK.le hA0
  refine ⟨B, Ct + 128 * K * A + 16 * K * A + 5, k1 + 5, by omega, by positivity, ?_⟩
  intro G r hG hr hpoly W hW O hO
  have hn2 : 2 ≤ G.n := hG.1
  set Gp := prepG G r with hGp
  set Mz' := min (msz Gp) (G.n + G.n ^ 2) with hMz'
  set T := spgT C1 k1 Mz' with hTdef
  have hTm : Monotone T := spgT_mono C1 hC1 k1 Mz'
  have hWB : B * (Nat.log2 G.n + 1) ≤ W := hW
  have hBle : B ≤ B * (Nat.log2 G.n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hwB : wB ≤ W := by omega
  have hW1 : B1 * (Nat.log2 G.n + 1) ≤ W :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hWB

  have hword : (wB * (G.n + G.arcs.length + tcap G + T G.n + 2)) ^ 20 < 2 ^ (W - 4) := by
    have hTn : T G.n ≤ D0 * G.n ^ (3 + 2 * k1) + 1 := spgT_nat C1 hC1 k1 Mz' G.n (by omega) (min_le_right _ _)
    have hnE : 1 ≤ G.n ^ E := Nat.one_le_pow _ _ (by omega)
    have h1 : G.n ≤ G.n ^ E := Nat.le_self_pow (by omega) _
    have h2 : G.arcs.length ≤ G.n ^ E :=
      le_trans hpoly.1 (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : tcap G ≤ G.n ^ E := by
      have := spg_tcap_le G p q hpoly
      have h4 : G.arcs.length * G.n ^ q ≤ G.n ^ (p + q) := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ hpoly.1
      exact le_trans this (le_trans h4 (Nat.pow_le_pow_right (by omega) (by omega)))
    have h5 : G.n ^ (3 + 2 * k1) ≤ G.n ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : D0 * G.n ^ (3 + 2 * k1) ≤ D0 * G.n ^ E := Nat.mul_le_mul_left _ h5
    apply spg_word wB (D0 + 6) E G.n _ W B (by omega) _ (by rw [hB]; omega) hWB
    have : (D0 + 6) * G.n ^ E = D0 * G.n ^ E + 6 * G.n ^ E := by ring
    omega

  have hreach : reachSet G r = Finset.range G.n →
      PrepOK G r Gp ∧ Mz' = msz Gp ∧
      (∀ i ≤ nScales Gp, ∀ d, 1 ≤ d → d ≤ G.n →
        ∃ time : ℕ, (time : ℝ) ≤ C1 * d * (msz Gp : ℝ) * (Real.log (2 + (msz Gp : ℝ))) ^ k1 ∧
          TerminalRun PT W time Gp r d (((2 ^ i : ℕ) : ℚ)) (amass Gp r) (3 * d)) := by
    intro hre
    have hP := hPC G r hG hr hre
    refine ⟨hP, min_eq_left (spg_prep_facts G r Gp p q hP hpoly).2.2.1, ?_⟩
    intro i hi d hd1 hdn
    exact spg_runs PT p q B1 k1 C1 hT G r Gp hG hr hP hpoly W hW1 i hi d hd1 hdn
  have hbbH : reachSet G r = Finset.range G.n → ∀ i ≤ nScales (prepG G r), ∀ d, 1 ≤ d → d ≤ G.n →
      ∃ ticks m, ticks ≤ T d ∧ BBRun PT W (prepG G r) r (2 ^ i) d ticks m := by
    intro hre i hi d hd1 hdn
    obtain ⟨-, hMe, hrun⟩ := hreach hre
    obtain ⟨time, htb, ticks, m, c, hex, -, -, -, htime⟩ := hrun i hi d hd1 hdn
    refine ⟨ticks, m, ?_, hex⟩
    have h1 : ticks ≤ time := by omega
    have h2 : (time : ℝ) ≤ (T d : ℝ) := by
      rw [hTdef, hMe]; unfold spgT
      exact le_trans htb (Nat.le_ceil _)
    exact_mod_cast le_trans (by exact_mod_cast h1 : (ticks : ℝ) ≤ time) h2
  have htf : reachSet G r = Finset.range G.n → TfOK Gp r C0 (tfOf PT W Gp r) := by
    intro hre
    obtain ⟨hP, -, hrun⟩ := hreach hre
    refine spg_tfok PT W C0 G Gp r hP hG hr (fun L d hp => (hsh Gp r d L _ _ hp).2) ?_
    intro i hi d hd1 hdn
    obtain ⟨time, -, h⟩ := hrun i hi d hd1 (by rw [← hP.1]; exact hdn)
    exact ⟨time, h⟩
  obtain ⟨time, out, hrun, hout1, hshore, htime⟩ :=
    hI G r W T O hG hr hO hTm hwB hword hbbH htf
  set tr := finalTrace O (tfOf PT W (prepG G r) r) G (prepG G r) r with htr
  set ℓ := Real.log (2 + (G.n : ℝ) + G.arcs.length) with hℓ
  set σ := Real.sqrt G.n with hσ
  set s : ℝ := (supportSize G : ℝ) with hs
  set k := k1 + 5 with hk
  have hℓ1 : 1 ≤ ℓ := spg_ell_ge _ _ hn2
  have hσ1 : 1 ≤ σ := Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ G.n by omega))
  have hsn : (G.n : ℝ) ≤ s := by rw [hs]; exact_mod_cast spg_n_le_supp G
  have hn2' : (2 : ℝ) ≤ G.n := by exact_mod_cast hn2
  have hm0 : (0 : ℝ) ≤ G.arcs.length := Nat.cast_nonneg _
  have hℓk : 1 ≤ ℓ ^ k := one_le_pow₀ hℓ1

  have hterms : (flowVolume tr : ℝ) ≤ 128 * K * A * s * σ * ℓ ^ k ∧
      (tr.length : ℝ) ≤ 16 * K * A * σ * ℓ ^ k ∧
      (((if reachSet G r = Finset.range G.n then
          (msz (prepG G r) + 1) * (schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).stg +
          (((schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).bb.map fun p =>
            bbCost (T p.2) (msz (prepG G r))).sum)
         else 0 : ℕ) : ℝ) ≤ spgC5 K C1 k1 q * s * σ * ℓ ^ k) ∧
      (∀ Q ∈ tr, Q.graph.n ≤ 3 * G.n + 4 ∧ Q.graph.arcs.length ≤ 3 * supportSize G) := by
    by_cases hre : reachSet G r = Finset.range G.n
    · obtain ⟨hP, hMe, -⟩ := hreach hre
      have htrE : tr = (schedAll O (tfOf PT W Gp r) Gp r).trace := by
        rw [htr]; unfold finalTrace; rw [if_pos hre]
      obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hcnt O G r Gp _ hO hG hr hP (htf hre)
      have hV := (hSV O G r Gp C0 _ hO hG hr hP (htf hre)).1
      obtain ⟨b1, b2, b3⟩ := spg_reach_bounds K C1 hK hC1 k1 p q G Gp r hG hP hpoly
        (schedAll O (tfOf PT W Gp r) Gp r).trace (schedAll O (tfOf PT W Gp r) Gp r).stg
        (schedAll O (tfOf PT W Gp r) Gp r).bb hc1 hc2 hc3 (fun p hp => (hc4 p hp).2.2) hc5
        (fun Q hQ => ⟨(hV Q hQ).2.1, (hV Q hQ).2.2.1⟩)
      have hMs := (spg_prep_facts G r Gp p q hP hpoly).2.1
      refine ⟨by rw [htrE]; exact b2, by rw [htrE]; exact b1, ?_, ?_⟩
      · rw [if_pos hre, hTdef, hMe]; exact b3
      · intro Q hQ
        rw [htrE] at hQ
        have := hV Q hQ
        exact ⟨this.2.1, by have := this.2.2.1; omega⟩
    · have htrE : tr = [] := by rw [htr]; unfold finalTrace; rw [if_neg hre]
      rw [htrE, if_neg hre]
      refine ⟨?_, ?_, ?_, by simp⟩
      · simp only [flowVolume, List.map_nil, List.sum_nil, Nat.cast_zero]; positivity
      · simp only [List.length_nil, Nat.cast_zero]; positivity
      · simp only [Nat.cast_zero]
        have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
        positivity
  obtain ⟨hF, hL, hBr, hQ⟩ := hterms
  have hX1 := spg_X1 G p q k hG hpoly (by omega)
  refine ⟨time, tr, out, hrun, ⟨hout1, ?_⟩, ?_, ?_, ?_, ?_⟩
  ·
    show OptimalRoot G.network r (wordShore out (inputWords G (some r)).length G.n)
    rw [hshore]
    unfold finalShore
    by_cases hre : reachSet G r = Finset.range G.n
    · rw [if_pos hre]
      exact hSC O G r Gp C0 _ hO hG hr (hreach hre).1 (htf hre)
    · rw [if_neg hre]; exact hZC G r hG hr hre
  ·
    unfold polylog
    have h := spg_fin_flow (flowVolume tr : ℝ) (128 * K * A) s σ (ℓ ^ k)
      (Ct + 128 * K * A + 16 * K * A + 5) hF (by linarith) (by positivity)
    exact h
  ·
    unfold polylog
    have hl : (inputWords G (some r)).length = 3 + 3 * G.arcs.length := by
      simp [inputWords, arcWords, List.length_flatMap]; ring
    have ht : (time : ℝ) ≤ (cI : ℝ) * ((((G.n + G.arcs.length + 1) *
          (Nat.size (G.n + G.arcs.length + tcap G) + 2) : ℕ) : ℝ) + flowVolume tr + tr.length +
          (((if reachSet G r = Finset.range G.n then
            (msz (prepG G r) + 1) * (schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).stg +
            (((schedAll O (tfOf PT W (prepG G r) r) (prepG G r) r).bb.map fun p =>
              bbCost (T p.2) (msz (prepG G r))).sum)
           else 0 : ℕ) : ℝ))) := by exact_mod_cast htime
    have hcast : ((time + (inputWords G (some r)).length + G.n : ℕ) : ℝ) =
        (time : ℝ) + ((inputWords G (some r)).length : ℝ) + (G.n : ℝ) := by push_cast; ring
    rw [hcast]
    rw [hCtdef]
    exact spg_fin_time (cI : ℝ) (Nat.cast_nonneg _) _ _ _ _ _ _ _ _ _ _ _ K A _ (q : ℝ) ht hX1 hF hL hBr
      (by rw [hl]; push_cast; ring) hn2' hm0 hσ1 hsn hℓk hK.le hA0 hC5 (Nat.cast_nonneg _)
  ·
    unfold polylog
    have h := spg_fin_len (tr.length : ℝ) (16 * K * A) σ (ℓ ^ k)
      (Ct + 128 * K * A + 16 * K * A + 5) hL (by linarith) (by positivity)
    exact h
  ·
    intro Q hQm
    obtain ⟨h1, h2⟩ := hQ Q hQm
    have hC5' : (5 : ℝ) ≤ Ct + 128 * K * A + 16 * K * A + 5 := by
      have : 0 ≤ 128 * K * A + 16 * K * A := by positivity
      linarith
    have hq1 : (Q.graph.n : ℝ) ≤ 3 * G.n + 4 := by exact_mod_cast h1
    have hq2 : (Q.graph.arcs.length : ℝ) ≤ 3 * s := by rw [hs]; exact_mod_cast h2
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    constructor
    · have : (Q.graph.n : ℝ) ≤ 5 * G.n := by linarith
      exact le_trans this (mul_le_mul_of_nonneg_right hC5' (by positivity))
    · have : (Q.graph.arcs.length : ℝ) ≤ 5 * s := by linarith
      exact le_trans this (mul_le_mul_of_nonneg_right hC5' hs0)

end ChenCapacityTerminals.Exact.SP.SPG


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

structure ISt where
  v : Fin NV → ℤ
  a : Fin NA → ℕ → ℤ
  e : ℕ → ℤ

def ISt.setv (A : ISt) (x : Fin NV) (w : ℤ) : ISt := ⟨Function.update A.v x w, A.a, A.e⟩
def ISt.seta (A : ISt) (t : Fin NA) (k : ℕ) (w : ℤ) : ISt :=
  ⟨A.v, Function.update A.a t (Function.update (A.a t) k w), A.e⟩
def ISt.sete (A : ISt) (n : ℕ) (w : ℤ) : ISt := ⟨A.v, A.a, Function.update A.e n w⟩

@[simp] theorem ISt.setv_v (A : ISt) (x : Fin NV) (w : ℤ) (y : Fin NV) :
    (A.setv x w).v y = if y = x then w else A.v y := by
  simp [ISt.setv, Function.update_apply]
@[simp] theorem ISt.setv_a (A : ISt) (x : Fin NV) (w : ℤ) : (A.setv x w).a = A.a := rfl
@[simp] theorem ISt.setv_e (A : ISt) (x : Fin NV) (w : ℤ) : (A.setv x w).e = A.e := rfl
@[simp] theorem ISt.seta_v (A : ISt) (t : Fin NA) (k : ℕ) (w : ℤ) : (A.seta t k w).v = A.v := rfl
@[simp] theorem ISt.seta_e (A : ISt) (t : Fin NA) (k : ℕ) (w : ℤ) : (A.seta t k w).e = A.e := rfl
@[simp] theorem ISt.seta_a (A : ISt) (t : Fin NA) (k : ℕ) (w : ℤ) (s : Fin NA) (l : ℕ) :
    (A.seta t k w).a s l = if s = t ∧ l = k then w else A.a s l := by
  simp only [ISt.seta, Function.update_apply]
  by_cases hs : s = t
  · subst hs; by_cases hl : l = k <;> simp [hl]
  · simp [hs]
@[simp] theorem ISt.sete_v (A : ISt) (n : ℕ) (w : ℤ) : (A.sete n w).v = A.v := rfl
@[simp] theorem ISt.sete_a (A : ISt) (n : ℕ) (w : ℤ) : (A.sete n w).a = A.a := rfl
@[simp] theorem ISt.sete_e (A : ISt) (n : ℕ) (w : ℤ) (p : ℕ) :
    (A.sete n w).e p = if p = n then w else A.e p := by
  simp [ISt.sete, Function.update_apply]

def IWin (K : ℕ) (i : ℤ) : Prop := 0 ≤ i ∧ 100 + 32 * i + 32 ≤ (K : ℤ)

inductive IExec (K : ℕ) : HS → ISt → ℕ → ISt → Prop where
  | skip (A) : IExec K .skip A 0 A
  | setc (x c A) (h : |c| ≤ (K : ℤ)) : IExec K (.setc x c) A (cC c) (A.setv x c)
  | mov (x y A) : IExec K (.mov x y) A 2 (A.setv x (A.v y))
  | add (x y z A) (h : |A.v y + A.v z| ≤ (K : ℤ)) : IExec K (.add x y z) A 1 (A.setv x (A.v y + A.v z))
  | sub (x y z A) (h : |A.v y - A.v z| ≤ (K : ℤ)) : IExec K (.sub x y z) A 1 (A.setv x (A.v y - A.v z))
  | mul (x y z A) (h : |A.v y * A.v z| ≤ (K : ℤ)) : IExec K (.mul x y z) A 1 (A.setv x (A.v y * A.v z))
  | aget (x t i A) (h : IWin K (A.v i)) :
      IExec K (.aget x t i) A (cA t) (A.setv x (A.a t (A.v i).toNat))
  | aset (t i y A) (h : IWin K (A.v i)) :
      IExec K (.aset t i y) A (cA t) (A.seta t (A.v i).toNat (A.v y))
  | eget (x p A) (h0 : 0 ≤ A.v p) : IExec K (.eget x p) A 1 (A.setv x (A.e (A.v p).toNat))
  | eset (p y A) (h0 : 0 ≤ A.v p) : IExec K (.eset p y) A 1 (A.sete (A.v p).toNat (A.v y))
  | seq (a b A A1 A2 t1 t2) (ha : IExec K a A t1 A1) (hb : IExec K b A1 t2 A2) :
      IExec K (.seq a b) A (t1 + t2) A2
  | iteT (c a b A A' t) (hc : A.v c < 0) (ha : IExec K a A t A') :
      IExec K (.ite c a b) A (t + 1) A'
  | iteF (c a b A A' t) (hc : ¬ A.v c < 0) (hb : IExec K b A t A') :
      IExec K (.ite c a b) A (t + 5) A'
  | loopF (c body A) (hc : ¬ A.v c < 0) : IExec K (.loop c body) A 5 A
  | loopT (c body A A1 A2 t1 t2) (hc : A.v c < 0)
      (hb : IExec K body A t1 A1) (hrest : IExec K (.loop c body) A1 t2 A2) :
      IExec K (.loop c body) A (t1 + 5 + t2) A2

def ISt.Bnd (K : ℕ) (A : ISt) : Prop :=
  (∀ x, |A.v x| ≤ (K : ℤ)) ∧ (∀ t k, |A.a t k| ≤ (K : ℤ)) ∧ ∀ n, |A.e n| ≤ K

def IRel {W : ℕ} (B : St W) (A : ISt) : Prop :=
  (∀ x, B.v x = BitVec.ofInt W (A.v x)) ∧ (∀ t k, B.a t k = BitVec.ofInt W (A.a t k)) ∧
    ∀ n, B.e n = BitVec.ofInt W (A.e n)

theorem IExec.bnd {K : ℕ} {s : HS} {A A' : ISt} {t : ℕ} (h : IExec K s A t A') (hb : A.Bnd K) :
    A'.Bnd K := by
  induction h with
  | skip A => exact hb
  | setc x c A hc =>
    refine ⟨fun y => ?_, hb.2.1, hb.2.2⟩
    simp only [ISt.setv_v]; split_ifs
    · exact hc
    · exact hb.1 y
  | mov x y A =>
    refine ⟨fun z => ?_, hb.2.1, hb.2.2⟩
    simp only [ISt.setv_v]; split_ifs
    · exact hb.1 y
    · exact hb.1 z
  | add x y z A hc | sub x y z A hc | mul x y z A hc =>
    refine ⟨fun w => ?_, hb.2.1, hb.2.2⟩
    simp only [ISt.setv_v]; split_ifs
    · exact hc
    · exact hb.1 w
  | aget x t i A hw =>
    refine ⟨fun w => ?_, hb.2.1, hb.2.2⟩
    simp only [ISt.setv_v]; split_ifs
    · exact hb.2.1 _ _
    · exact hb.1 w
  | aset t i y A hw =>
    refine ⟨hb.1, fun s l => ?_, hb.2.2⟩
    simp only [ISt.seta_a]; split_ifs
    · exact hb.1 y
    · exact hb.2.1 s l
  | eget x p A h0 =>
    refine ⟨fun w => ?_, hb.2.1, hb.2.2⟩
    simp only [ISt.setv_v]; split_ifs
    · exact hb.2.2 _
    · exact hb.1 w
  | eset p y A h0 =>
    refine ⟨hb.1, hb.2.1, fun n => ?_⟩
    simp only [ISt.sete_e]; split_ifs
    · exact hb.1 y
    · exact hb.2.2 n
  | seq a b A A1 A2 t1 t2 _ _ iha ihb => exact ihb (iha hb)
  | iteT c a b A A' t hc _ ih => exact ih hb
  | iteF c a b A A' t hc _ ih => exact ih hb
  | loopF c body A hc => exact hb
  | loopT c body A A1 A2 t1 t2 hc _ _ ihb ihr => exact ihr (ihb hb)

theorem toInt_ofInt_small {W : ℕ} {z : ℤ} {K : ℕ} (hz : |z| ≤ (K : ℤ)) (hK : K < 2 ^ (W - 1)) (hW : 1 ≤ W) :
    (BitVec.ofInt W z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  have hK' : (K : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hK
  rw [abs_le] at hz
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem IExec.sim {W : ℕ} {O : IntegerQuery → IntegerAnswer} {K : ℕ} (hK : K < 2 ^ (W - 1))
    (hW : 1 ≤ W) {s : HS} {A A' : ISt} {t : ℕ} (h : IExec K s A t A') :
    A.Bnd K → ∀ B : St W, IRel B A → ∃ B', HExec O s B t [] B' ∧ IRel B' A' := by
  have toI : ∀ z : ℤ, |z| ≤ (K : ℤ) → (BitVec.ofInt W z).toInt = z := fun z hz =>
    toInt_ofInt_small hz hK hW
  induction h with
  | skip A => intro _ B hB; exact ⟨B, HExec.skip B, hB⟩
  | setc x c A hc =>
    intro _ B hB
    refine ⟨_, HExec.setc x c B, fun y => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rfl
    · exact hB.1 y
  | mov x y A =>
    intro _ B hB
    refine ⟨_, HExec.mov x y B, fun z => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · exact hB.1 y
    · exact hB.1 z
  | add x y z A hc =>
    intro _ B hB
    refine ⟨_, HExec.add x y z B, fun w => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rw [hB.1 y, hB.1 z, BitVec.ofInt_add]
    · exact hB.1 w
  | sub x y z A hc =>
    intro _ B hB
    refine ⟨_, HExec.sub x y z B, fun w => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rw [hB.1 y, hB.1 z, sub_eq_add_neg, sub_eq_add_neg, ← BitVec.ofInt_neg, BitVec.ofInt_add]
    · exact hB.1 w
  | mul x y z A hc =>
    intro _ B hB
    refine ⟨_, HExec.mul x y z B, fun w => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rw [hB.1 y, hB.1 z, BitVec.ofInt_mul]
    · exact hB.1 w
  | aget x t i A hw =>
    intro hb B hB
    have hi : (B.v i).toInt = A.v i := by rw [hB.1 i]; exact toI _ (hb.1 i)
    have hn : B.nat i = (A.v i).toNat := by simp [St.nat, hi]
    have hwin : Win W (B.nat i) := by
      rw [hn]; unfold Win; unfold IWin at hw
      have : (100 + 32 * (A.v i).toNat + 32 : ℤ) ≤ K := by
        rw [Int.toNat_of_nonneg hw.1]; exact hw.2
      have : 100 + 32 * (A.v i).toNat + 32 ≤ K := by exact_mod_cast this
      omega
    refine ⟨_, HExec.aget x t i B (by rw [hi]; exact hw.1) hwin, fun w => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rw [hn]; exact hB.2.1 _ _
    · exact hB.1 w
  | aset t i y A hw =>
    intro hb B hB
    have hi : (B.v i).toInt = A.v i := by rw [hB.1 i]; exact toI _ (hb.1 i)
    have hn : B.nat i = (A.v i).toNat := by simp [St.nat, hi]
    have hwin : Win W (B.nat i) := by
      rw [hn]; unfold Win; unfold IWin at hw
      have : (100 + 32 * (A.v i).toNat + 32 : ℤ) ≤ K := by
        rw [Int.toNat_of_nonneg hw.1]; exact hw.2
      have : 100 + 32 * (A.v i).toNat + 32 ≤ K := by exact_mod_cast this
      omega
    refine ⟨_, HExec.aset t i y B (by rw [hi]; exact hw.1) hwin, hB.1, fun s l => ?_, hB.2.2⟩
    simp only [St.seta_a, ISt.seta_a, hn]; split_ifs
    · exact hB.1 y
    · exact hB.2.1 s l
  | eget x p A h0 =>
    intro hb B hB
    have hi : (B.v p).toInt = A.v p := by rw [hB.1 p]; exact toI _ (hb.1 p)
    have hn : B.nat p = (A.v p).toNat := by simp [St.nat, hi]
    refine ⟨_, HExec.eget x p B (by rw [hi]; exact h0), fun w => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rw [hn]; exact hB.2.2 _
    · exact hB.1 w
  | eset p y A h0 =>
    intro hb B hB
    have hi : (B.v p).toInt = A.v p := by rw [hB.1 p]; exact toI _ (hb.1 p)
    have hn : B.nat p = (A.v p).toNat := by simp [St.nat, hi]
    refine ⟨_, HExec.eset p y B (by rw [hi]; exact h0), hB.1, hB.2.1, fun n => ?_⟩
    simp only [St.sete_e, ISt.sete_e, hn]; split_ifs
    · exact hB.1 y
    · exact hB.2.2 n
  | seq a b A A1 A2 t1 t2 ha _ iha ihb =>
    intro hb B hB
    obtain ⟨B1, E1, r1⟩ := iha hb B hB
    obtain ⟨B2, E2, r2⟩ := ihb (ha.bnd hb) B1 r1
    exact ⟨B2, by simpa using HExec.seq _ _ _ _ _ _ _ _ _ E1 E2, r2⟩
  | iteT c a b A A' t hc _ ih =>
    intro hb B hB
    obtain ⟨B1, E1, r1⟩ := ih hb B hB
    have hci : (B.v c).toInt < 0 := by rw [hB.1 c, toI _ (hb.1 c)]; exact hc
    exact ⟨B1, HExec.iteT _ _ _ _ _ _ _ hci E1, r1⟩
  | iteF c a b A A' t hc _ ih =>
    intro hb B hB
    obtain ⟨B1, E1, r1⟩ := ih hb B hB
    have hci : ¬ (B.v c).toInt < 0 := by rw [hB.1 c, toI _ (hb.1 c)]; exact hc
    exact ⟨B1, HExec.iteF _ _ _ _ _ _ _ hci E1, r1⟩
  | loopF c body A hc =>
    intro hb B hB
    have hci : ¬ (B.v c).toInt < 0 := by rw [hB.1 c, toI _ (hb.1 c)]; exact hc
    exact ⟨B, HExec.loopF _ _ _ hci, hB⟩
  | loopT c body A A1 A2 t1 t2 hc hbody _ ihb ihr =>
    intro hb B hB
    have hci : (B.v c).toInt < 0 := by rw [hB.1 c, toI _ (hb.1 c)]; exact hc
    obtain ⟨B1, E1, r1⟩ := ihb hb B hB
    obtain ⟨B2, E2, r2⟩ := ihr (hbody.bnd hb) B1 r1
    exact ⟨B2, by simpa using HExec.loopT _ _ _ _ _ _ _ _ _ hci E1 E2, r2⟩

def IRuns (K : ℕ) (s : HS) (A : ISt) (c : ℕ) (Post : ISt → Prop) : Prop :=
  ∃ t A', IExec K s A t A' ∧ Post A' ∧ t ≤ c

variable {K : ℕ}

theorem IRuns.seq {s1 s2 : HS} {A : ISt} {c1 c2 : ℕ} {P1 P2 : ISt → Prop}
    (h1 : IRuns K s1 A c1 P1) (h2 : ∀ A1, P1 A1 → IRuns K s2 A1 c2 P2) :
    IRuns K (.seq s1 s2) A (c1 + c2) P2 := by
  obtain ⟨t1, A1, E1, p1, ht1⟩ := h1
  obtain ⟨t2, A2, E2, p2, ht2⟩ := h2 A1 p1
  exact ⟨t1 + t2, A2, IExec.seq _ _ _ _ _ _ _ E1 E2, p2, by omega⟩

theorem IRuns.mono {s : HS} {A : ISt} {c c' : ℕ} {P P' : ISt → Prop}
    (h : IRuns K s A c P) (hc : c ≤ c') (hP : ∀ A', P A' → P' A') : IRuns K s A c' P' := by
  obtain ⟨t, A', E, p, ht⟩ := h
  exact ⟨t, A', E, hP _ p, by omega⟩

theorem IRuns.seqs_cons {s : HS} {r : List HS} {A : ISt} {c1 c2 : ℕ} {P1 P2 : ISt → Prop}
    (h1 : IRuns K s A c1 P1) (h2 : ∀ A1, P1 A1 → IRuns K (seqs r) A1 c2 P2) :
    IRuns K (seqs (s :: r)) A (c1 + c2) P2 := IRuns.seq h1 h2

theorem IRuns.seqs_nil (A : ISt) : IRuns K (seqs []) A 0 (· = A) :=
  ⟨0, A, IExec.skip A, rfl, le_refl _⟩

theorem IRuns.ite {c : Fin NV} {a b : HS} {A : ISt} {ca cb : ℕ} {P : ISt → Prop}
    (ha : A.v c < 0 → IRuns K a A ca P) (hb : ¬ A.v c < 0 → IRuns K b A cb P) :
    IRuns K (.ite c a b) A (max ca cb + 5) P := by
  by_cases hc : A.v c < 0
  · obtain ⟨t, A', E, p, ht⟩ := ha hc
    exact ⟨t + 1, A', IExec.iteT _ _ _ _ _ _ hc E, p, by omega⟩
  · obtain ⟨t, A', E, p, ht⟩ := hb hc
    exact ⟨t + 5, A', IExec.iteF _ _ _ _ _ _ hc E, p, by omega⟩

theorem IRuns.skip (A : ISt) : IRuns K .skip A 0 (· = A) := ⟨0, A, IExec.skip A, rfl, le_refl _⟩

theorem IRuns.setc (x : Fin NV) (c : ℤ) (A : ISt) (h : |c| ≤ (K : ℤ)) :
    IRuns K (.setc x c) A (cC c) (· = A.setv x c) := ⟨_, _, IExec.setc x c A h, rfl, le_refl _⟩

theorem IRuns.mov (x y : Fin NV) (A : ISt) : IRuns K (.mov x y) A 2 (· = A.setv x (A.v y)) :=
  ⟨_, _, IExec.mov x y A, rfl, le_refl _⟩

theorem IRuns.add (x y z : Fin NV) (A : ISt) (h : |A.v y + A.v z| ≤ (K : ℤ)) :
    IRuns K (.add x y z) A 1 (· = A.setv x (A.v y + A.v z)) := ⟨_, _, IExec.add x y z A h, rfl, le_refl _⟩

theorem IRuns.sub (x y z : Fin NV) (A : ISt) (h : |A.v y - A.v z| ≤ (K : ℤ)) :
    IRuns K (.sub x y z) A 1 (· = A.setv x (A.v y - A.v z)) := ⟨_, _, IExec.sub x y z A h, rfl, le_refl _⟩

theorem IRuns.mul (x y z : Fin NV) (A : ISt) (h : |A.v y * A.v z| ≤ (K : ℤ)) :
    IRuns K (.mul x y z) A 1 (· = A.setv x (A.v y * A.v z)) := ⟨_, _, IExec.mul x y z A h, rfl, le_refl _⟩

theorem IRuns.aget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : ISt) (h : IWin K (A.v i)) :
    IRuns K (.aget x t i) A 30 (· = A.setv x (A.a t (A.v i).toNat)) :=
  ⟨_, _, IExec.aget x t i A h, rfl, cA_le t⟩

theorem IRuns.aset (t : Fin NA) (i y : Fin NV) (A : ISt) (h : IWin K (A.v i)) :
    IRuns K (.aset t i y) A 30 (· = A.seta t (A.v i).toNat (A.v y)) :=
  ⟨_, _, IExec.aset t i y A h, rfl, cA_le t⟩

theorem IRuns.eget (x p : Fin NV) (A : ISt) (h : 0 ≤ A.v p) :
    IRuns K (.eget x p) A 1 (· = A.setv x (A.e (A.v p).toNat)) := ⟨_, _, IExec.eget x p A h, rfl, le_refl _⟩

theorem IRuns.eset (p y : Fin NV) (A : ISt) (h : 0 ≤ A.v p) :
    IRuns K (.eset p y) A 1 (· = A.sete (A.v p).toNat (A.v y)) := ⟨_, _, IExec.eset p y A h, rfl, le_refl _⟩

theorem iloop_count (c : Fin NV) (body : HS) (N : ℕ) (cost : ℕ → ℕ)
    (Inv : ℕ → ISt → Prop)
    (hc : ∀ k A, k ≤ N → Inv k A → A.v c = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A, Inv k A → IRuns K body A (cost k) (Inv (k + 1))) :
    ∀ A, Inv 0 A → IRuns K (.loop c body) A ((∑ k ∈ Finset.range N, (cost k + 5)) + 5) (Inv N) := by
  suffices H : ∀ j k, k + j = N → ∀ A, Inv k A →
      IRuns K (.loop c body) A ((∑ i ∈ Finset.Ico k N, (cost i + 5)) + 5) (Inv N) by
    intro A h; simpa using H N 0 (by omega) A h
  intro j
  induction j with
  | zero =>
    intro k hk A h
    have hkN : k = N := by omega
    subst hkN
    refine ⟨5, A, IExec.loopF _ _ _ ?_, h, by simp⟩
    rw [hc k A le_rfl h]; simp
  | succ j ih =>
    intro k hk A h
    have hlt : k < N := by omega
    obtain ⟨t1, A1, E1, p1, ht1⟩ := hstep k hlt A h
    obtain ⟨t2, A2, E2, p2, ht2⟩ := ih (k + 1) (by omega) A1 p1
    refine ⟨t1 + 5 + t2, A2, IExec.loopT c body A A1 A2 t1 t2 (by rw [hc k A hlt.le h]; omega) E1 E2,
      p2, ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]; omega

theorem iloop_count' (c : Fin NV) (body : HS) (N cost : ℕ) (Inv : ℕ → ISt → Prop)
    (hc : ∀ k A, k ≤ N → Inv k A → A.v c = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A, Inv k A → IRuns K body A cost (Inv (k + 1))) :
    ∀ A, Inv 0 A → IRuns K (.loop c body) A (N * (cost + 5) + 5) (Inv N) := by
  intro A h
  have := iloop_count (K := K) c body N (fun _ => cost) Inv hc hstep A h
  simpa [Finset.sum_const, Finset.card_range] using this

theorem iloop_while (c : Fin NV) (body : HS) (Inv : ISt → Prop) (μ : ISt → ℕ) (cost : ℕ)
    (hstep : ∀ A, Inv A → A.v c < 0 → IRuns K body A cost (fun A' => Inv A' ∧ μ A' < μ A)) :
    ∀ A, Inv A → IRuns K (.loop c body) A (μ A * (cost + 5) + 5)
      (fun A' => Inv A' ∧ ¬ A'.v c < 0) := by
  intro A
  induction hm : μ A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro h
    by_cases hc : A.v c < 0
    · obtain ⟨t1, A1, E1, ⟨p1, hμ⟩, ht1⟩ := hstep A h hc
      obtain ⟨t2, A2, E2, p2, ht2⟩ := ih (μ A1) (by omega) A1 rfl p1
      refine ⟨t1 + 5 + t2, A2, IExec.loopT c body A A1 A2 t1 t2 hc E1 E2, p2, ?_⟩
      have : μ A1 * (cost + 5) + 5 ≤ (n - 1) * (cost + 5) + 5 := by
        have : μ A1 ≤ n - 1 := by omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
      have h2 : (n - 1) * (cost + 5) + (cost + 5) = n * (cost + 5) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · exact ⟨5, A, IExec.loopF _ _ _ hc, ⟨h, hc⟩, by omega⟩

theorem iloop_pot (c : Fin NV) (body : HS) (Inv : ISt → Prop) (μ : ISt → ℕ)
    (hstep : ∀ A, Inv A → A.v c < 0 →
      ∃ k, IRuns K body A k (fun A' => Inv A' ∧ μ A' + k + 5 ≤ μ A)) :
    ∀ A, Inv A → IRuns K (.loop c body) A (μ A + 5) (fun A' => Inv A' ∧ ¬ A'.v c < 0) := by
  intro A
  induction hm : μ A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro h
    by_cases hc : A.v c < 0
    · obtain ⟨k, t1, A1, E1, ⟨p1, hμ⟩, ht1⟩ := hstep A h hc
      obtain ⟨t2, A2, E2, p2, ht2⟩ := ih (μ A1) (by omega) A1 rfl p1
      exact ⟨t1 + 5 + t2, A2, IExec.loopT c body A A1 A2 t1 t2 hc E1 E2, p2, by omega⟩
    · exact ⟨5, A, IExec.loopF _ _ _ hc, ⟨h, hc⟩, by omega⟩

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV

def toBV (W : ℕ) (A : ISt) : St W :=
  ⟨fun x => BitVec.ofInt W (A.v x), fun t k => BitVec.ofInt W (A.a t k), fun n => BitVec.ofInt W (A.e n)⟩

def view {W : ℕ} (B : St W) : ISt :=
  ⟨fun x => (B.v x).toInt, fun t k => (B.a t k).toInt, fun n => (B.e n).toInt⟩

theorem toBV_view {W : ℕ} (B : St W) : toBV W (view B) = B := by
  cases B; simp [toBV, view]

def InR (W : ℕ) (z : ℤ) : Prop := -2 ^ (W - 1) ≤ z ∧ z < 2 ^ (W - 1)

def HExecI (W : ℕ) (O : IntegerQuery → IntegerAnswer) (s : HS) (A : ISt) (t : ℕ)
    (tr : List IntegerQuery) (A' : ISt) : Prop :=
  HExec O s (toBV W A) t tr (toBV W A')

def XR (W : ℕ) (O : IntegerQuery → IntegerAnswer) (s : HS) (A : ISt) (c : ℕ)
    (Post : List IntegerQuery → ISt → Prop) : Prop :=
  ∃ t tr A', HExecI W O s A t tr A' ∧ t ≤ c ∧ Post tr A'

def readEI (e : ℕ → ℤ) (base : ℕ) : IntegerQuery :=
  ⟨⟨(e base).toNat, (List.range (e (base + 1)).toNat).map fun i =>
    ⟨(e (base + 4 + 3 * i)).toNat, (e (base + 5 + 3 * i)).toNat, (e (base + 6 + 3 * i)).toNat⟩⟩,
    (e (base + 2)).toNat, (e (base + 3)).toNat⟩

def writeEI (e : ℕ → ℤ) (base : ℕ) (Q : IntegerQuery) (Ans : IntegerAnswer) : ℕ → ℤ :=
  fun a => if base ≤ a ∧ a < base + Q.graph.arcs.length then
      (Ans.flow.getD (a - base) 0 : ℤ)
    else if base + Q.graph.arcs.length ≤ a ∧ a < base + Q.graph.arcs.length + Q.graph.n then
      (if a - base - Q.graph.arcs.length ∈ Ans.shore then 1 else 0)
    else e a

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV

def bW0 : Fin NV := 16
def bLEN : Fin NV := 17
def bN : Fin NV := 18
def bQB : Fin NV := 19

def aTF : Fin NA := 16

def BBCallSpec (PT : List TrulySubcubicAPSP.Instr) (bb : HS) : Prop :=
  ∃ cB wB : ℕ, ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (A : ISt) (w0 len n QB T ticks : ℕ)
    (ws : List ℤ) (m : ℤ → BitVec W),
    A.v bW0 = w0 → A.v bLEN = len → A.v bN = n → A.v bQB = QB →
    ws.length = len → (∀ j < len, A.e (w0 + j) = ws.getD j 0) → w0 + len ≤ QB →
    (∀ j, QB ≤ j → A.e j = 0) → n ≤ len →
    TrulySubcubicAPSP.exec PT ticks 0 (TrulySubcubicAPSP.loadWords W ws) = some (true, m) →
    ticks ≤ T → wB ≤ W → (wB * (len + T + QB + 2)) ^ 4 < 2 ^ (W - 4) →
    XR W O bb A (cB * (T + len + 8) * (Nat.size (T + len + 8) + 2) ^ 2) (fun tr A' =>
      tr = [] ∧ A'.e = A.e ∧ (∀ x : Fin NV, 56 ≤ x.val → A'.v x = A.v x) ∧
      (∀ t : Fin NA, 17 ≤ t.val → A'.a t = A.a t) ∧
      ∀ v < n, A'.a aTF v = (m ((len + v : ℕ) : ℤ)).toInt)

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

def gFP : Fin NV := 56
def gN  : Fin NV := 57
def gR  : Fin NV := 58
def gL  : Fin NV := 59
def gD  : Fin NV := 60
def gBV : Fin NV := 61
def gBP : Fin NV := 62
def gBL : Fin NV := 63

def aPT : Fin NA := 17
def aPH : Fin NA := 18
def aPC : Fin NA := 19
def aMA : Fin NA := 20
def aA  : Fin NA := 21
def aJ  : Fin NA := 22
def aRK : Fin NA := 23
def aG  : Fin NA := 31

def sM' : ℕ := 0
def sMS : ℕ := 1
def sTC : ℕ := 2
def sNS : ℕ := 3
def sD0 : ℕ := 4
def sL0 : ℕ := 5

def inLen (G : IntegerInput) : ℕ := 3 + 3 * G.arcs.length

def ValB (W : ℕ) (G : IntegerInput) (FP : ℕ) : Prop :=
  2 ^ 20 * (FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6 < 2 ^ (W - 1)

def fpOf (A : ISt) : ℕ := (A.v gFP).toNat

def Fresh (A : ISt) : Prop := 0 ≤ A.v gFP ∧ ∀ j, fpOf A ≤ j → A.e j = 0

structure GpAt (A : ISt) (G : IntegerInput) (r : ℕ) : Prop where
  hn : A.v gN = G.n
  hr : A.v gR = r
  hm : A.a aG sM' = (prepG G r).arcs.length
  hM : A.a aG sMS = msz (prepG G r)
  htc : A.a aG sTC = tcap (prepG G r)
  hns : A.a aG sNS = nScales (prepG G r)
  hd0 : A.a aG sD0 = ceilSqrt G.n
  hL0 : A.a aG sL0 = inLen G
  harc : ∀ j < (prepG G r).arcs.length,
    A.a aPT j = ((prepG G r).arcs.getD j default).tail ∧
    A.a aPH j = ((prepG G r).arcs.getD j default).head ∧
    A.a aPC j = ((prepG G r).arcs.getD j default).capacity
  hmass : ∀ v < G.n, A.a aMA v = amass (prepG G r) r v

def OutZero (A : ISt) (G : IntegerInput) : Prop :=
  inLen G + G.n ≤ fpOf A ∧ ∀ v < G.n, A.e (inLen G + v) = 0

def IncAt (A : ISt) (c : ℕ × List ℕ) : Prop :=
  A.v gBV = c.1 ∧ A.v gBL = c.2.length ∧ 0 ≤ A.v gBP ∧
  (A.v gBP).toNat + c.2.length ≤ fpOf A ∧
  ∀ j < c.2.length, A.e ((A.v gBP).toNat + j) = c.2.getD j 0

def MemAt (A : ISt) (t : Fin NA) (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ v < n, (A.a t v = 1 ↔ v ∈ S)

def BitsAt (A : ISt) (t : Fin NA) (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ v < n, A.a t v = if v ∈ S then 1 else 0

def nodeSz (nd : INode) : ℕ := 5 + 3 * nd.arcs.length + nd.J.length + nd.k

structure NodeAtI (A : ISt) (p : ℕ) (nd : INode) : Prop where
  hk : A.e p = nd.k
  hm : A.e (p + 1) = nd.arcs.length
  hrt : A.e (p + 2) = nd.rt
  hnj : A.e (p + 4 + 3 * nd.arcs.length) = nd.J.length
  harc : ∀ i < nd.arcs.length,
    A.e (p + 4 + 3 * i) = (nd.arcs.getD i default).tail ∧
    A.e (p + 5 + 3 * i) = (nd.arcs.getD i default).head ∧
    A.e (p + 6 + 3 * i) = (nd.arcs.getD i default).capacity
  hJ : ∀ j < nd.J.length, A.e (p + 5 + 3 * nd.arcs.length + j) = nd.J.getD j 0
  hph : ∀ x < nd.k, A.e (p + 5 + 3 * nd.arcs.length + nd.J.length + x) = nd.ph x

def Keep (A A' : ISt) : Prop :=
  fpOf A ≤ fpOf A' ∧
  (∀ t : Fin NA, t = aPT ∨ t = aPH ∨ t = aPC ∨ t = aMA → A'.a t = A.a t) ∧
  (∀ s < 6, A'.a aG s = A.a aG s) ∧
  A'.v gN = A.v gN ∧ A'.v gR = A.v gR ∧ A'.v gL = A.v gL ∧ A'.v gD = A.v gD ∧
  A'.a 2 = A.a 2 ∧ A'.a 10 = A.a 10

def DZ (A : ISt) : Prop := (∀ i, A.a 2 i = 0) ∧ (∀ i, A.a 10 i = 0)

def PrepSpec (pre : HS) : Prop :=
  ∃ c : ℕ, ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ),
    G.Valid → r < G.n → ValB W G (c * (G.n + G.arcs.length + 1)) →
    XR W O pre ⟨fun _ => 0, fun _ _ => 0, fun j => (inputWords G (some r)).getD j 0⟩
      (c * (G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length + tcap G) + 2))
      (fun tr A => tr = [] ∧ fpOf A ≤ c * (G.n + G.arcs.length + 1) ∧
        if reachSet G r = Finset.range G.n then
          A.v gL = 0 ∧ GpAt A G r ∧ Fresh A ∧ OutZero A G ∧ DZ A
        else
          A.v gL = 1 ∧ ∀ v < G.n, A.e (inLen G + v) = if v ∈ reachSet G r then 0 else 1)

def BBPhaseSpec (PT : List TrulySubcubicAPSP.Instr) (bbp : HS) : Prop :=
  ∃ c wB : ℕ, ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L d T ticks : ℕ)
    (m : ℤ → BitVec W) (A : ISt),
    G.Valid → r < G.n → GpAt A G r → Fresh A → DZ A → A.v gL = L → A.v gD = d → 1 ≤ d → d ≤ G.n →
    BBRun PT W (prepG G r) r L d ticks m → ticks ≤ T → wB ≤ W →
    (wB * (fpOf A + G.n + G.arcs.length + T + 2)) ^ 4 < 2 ^ (W - 4) →
    ValB W G (fpOf A + c * (msz (prepG G r) + 8)) →
    XR W O bbp A (c * bbCost T (msz (prepG G r))) (fun tr A' =>
      tr = [] ∧ ChenCapacityTerminals.Exact.SPI.Keep A A' ∧ Fresh A' ∧ fpOf A' ≤ fpOf A + c * (msz (prepG G r) + 8) ∧
      (∀ j < fpOf A, A'.e j = A.e j) ∧ A'.a aA = A.a aA ∧
      A'.v gBV = A.v gBV ∧ A'.v gBP = A.v gBP ∧ A'.v gBL = A.v gBL ∧
      ∀ v < G.n, A'.a aTF v = (m (((twords (prepG G r) r d L).length + v : ℕ) : ℤ)).toInt)

def ProbeSpec (probe : HS) : Prop :=
  ∃ c : ℕ, ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ)
    (Tset : Finset ℕ) (c0 : ℕ × List ℕ) (A : ISt),
    G.Valid → r < G.n → LawfulWordOracle O → reachSet G r = Finset.range G.n →
    GpAt A G r → Fresh A → IncAt A c0 → c0.1 ≤ tcap G → Tset ⊆ Finset.range G.n \ {r} →
    MemAt A aTF G.n Tset → (∀ v < G.n, ChenCapacityTerminals.Exact.SPI.InR W (A.a aTF v)) →
    ValB W G (fpOf A + c * ((listOf G.n Tset).length + 1) * (msz (prepG G r) + 1)) →
    XR W O probe A (c * ((listOf G.n Tset).length + 1) * (msz (prepG G r) + 1)) (fun tr A' =>
      tr = (listOf G.n Tset).map (probeQ (prepG G r) r) ∧ ChenCapacityTerminals.Exact.SPI.Keep A A' ∧ Fresh A' ∧
      fpOf A' ≤ fpOf A + c * ((listOf G.n Tset).length + 1) * (msz (prepG G r) + 1) ∧
      (∀ j < fpOf A, A'.e j = A.e j) ∧ A'.a aA = A.a aA ∧
      IncAt A' (bestOf c0 ((listOf G.n Tset).map (probeCand O (prepG G r) r))))

def sP0 : ℕ := 6

def RootSpec (rootb : HS) : Prop :=
  ∃ c : ℕ, ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ)
    (S J : Finset ℕ) (A : ISt),
    G.Valid → r < G.n → reachSet G r = Finset.range G.n → GpAt A G r → Fresh A →
    BitsAt A aA G.n S → BitsAt A aJ G.n J → J ⊆ regionS G.n r S →
    ValB W G (fpOf A + c * (msz (prepG G r) + 1)) →
    XR W O rootb A (c * (msz (prepG G r) + 1)) (fun tr A' =>
      tr = [] ∧ ChenCapacityTerminals.Exact.SPI.Keep A A' ∧ Fresh A' ∧ A'.a aG sP0 = fpOf A ∧
      NodeAtI A' (fpOf A) (bRoot (prepG G r) r S (listOf G.n J)) ∧
      fpOf A' = fpOf A + nodeSz (bRoot (prepG G r) r S (listOf G.n J)) ∧
      (∀ j < fpOf A, A'.e j = A.e j) ∧ A'.a aA = A.a aA ∧ A'.a aJ = A.a aJ ∧
      A'.v gBV = A.v gBV ∧ A'.v gBP = A.v gBP ∧ A'.v gBL = A.v gBL)

def sTP : ℕ := 7

def TestSpec (test : HS) : Prop :=
  ∃ c : ℕ, ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L d : ℕ)
    (S : Finset ℕ) (A : ISt),
    G.Valid → r < G.n → LawfulWordOracle O → reachSet G r = Finset.range G.n →
    GpAt A G r → Fresh A → A.v gL = L → A.v gD = d → 1 ≤ L → 1 ≤ d → d ≤ G.n →
    regionS G.n r S ≠ ∅ → (A.a aG sP0).toNat + nodeSz (bRoot (prepG G r) r S []) ≤ fpOf A →
    0 ≤ A.a aG sP0 → NodeAtI A (A.a aG sP0).toNat (bRoot (prepG G r) r S []) →
    L ≤ 2 ^ (nScales (prepG G r)) →
    ValB W G (fpOf A + c * (msz (prepG G r) + 1)) →
    XR W O test A (c * (msz (prepG G r) + 1)) (fun tr A' =>
      tr = [testQ (prepG G r) r S d L] ∧ ChenCapacityTerminals.Exact.SPI.Keep A A' ∧ Fresh A' ∧
      fpOf A' ≤ fpOf A + c * (msz (prepG G r) + 1) ∧
      (∀ j < fpOf A, A'.e j = A.e j) ∧ A'.a aA = A.a aA ∧
      A'.v gBV = A.v gBV ∧ A'.v gBP = A.v gBP ∧ A'.v gBL = A.v gBL ∧
      (∀ s : ℕ, s ≠ sTP → A'.a aG s = A.a aG s) ∧
      A'.a aG sTP = if testPass O (prepG G r) r S d L then 1 else 0)

def BatchSpec (batch : HS) : Prop :=
  ∃ c : ℕ, ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L D : ℕ)
    (S : Finset ℕ) (Jl : List ℕ) (c0 : ℕ × List ℕ) (A : ISt),
    G.Valid → r < G.n → reachSet G r = Finset.range G.n →
    BatchHyp O (prepG G r) r S Jl L D →
    GpAt A G r → Fresh A → A.v gL = L → IncAt A c0 → c0.1 ≤ tcap G →
    0 ≤ A.a aG sP0 → (A.a aG sP0).toNat + nodeSz (bRoot (prepG G r) r S Jl) ≤ fpOf A →
    NodeAtI A (A.a aG sP0).toNat (bRoot (prepG G r) r S Jl) →
    L ≤ 2 ^ (nScales (prepG G r)) →
    ValB W G (fpOf A + c * (flowVolume (batchRes O (prepG G r) r S Jl L).1 +
      (batchRes O (prepG G r) r S Jl L).1.length + msz (prepG G r) + 1)) →
    XR W O batch A (c * (flowVolume (batchRes O (prepG G r) r S Jl L).1 +
        (batchRes O (prepG G r) r S Jl L).1.length + msz (prepG G r) + 1)) (fun tr A' =>
      tr = (batchRes O (prepG G r) r S Jl L).1 ∧ ChenCapacityTerminals.Exact.SPI.Keep A A' ∧ Fresh A' ∧
      fpOf A' ≤ fpOf A + c * (flowVolume (batchRes O (prepG G r) r S Jl L).1 +
        (batchRes O (prepG G r) r S Jl L).1.length + msz (prepG G r) + 1) ∧
      (∀ j < fpOf A, A'.e j = A.e j) ∧ A'.a aA = A.a aA ∧
      IncAt A' (bestOf c0 (batchRes O (prepG G r) r S Jl L).2))

def FinalSpec (fin : HS) : Prop :=
  ∃ c : ℕ, ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ)
    (c0 : ℕ × List ℕ) (A : ISt),
    G.Valid → r < G.n → GpAt A G r → Fresh A → OutZero A G → IncAt A c0 →
    (∀ v ∈ c0.2, v < G.n) → ValB W G (fpOf A) →
    XR W O fin A (c * (G.n + c0.2.length + 1)) (fun tr A' =>
      tr = [] ∧ ∀ j, A'.e j = if inLen G ≤ j ∧ j < inLen G + G.n then
        (if j - inLen G ∈ c0.2.toFinset then 1 else 0) else A.e j)

end ChenCapacityTerminals.Exact.SPI

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

def aL0 : Fin NA := 24
def aL1 : Fin NA := 25
def aCN : Fin NA := 26
def aCI : Fin NA := 27

def vCC : Fin NV := 50
def vNX : Fin NV := 51

def compOf (nd : INode) (i : ℕ) : Comp :=
  if i = 0 then .leaf nd (nd.J.headD 0) else if i = 1 then .enc nd (halfL nd.J) else .enc nd (halfR nd.J)

def NodesAt (A : ISt) (t : Fin NA) (nds : List INode) : Prop :=
  ∀ i < nds.length, 0 ≤ A.a t i ∧ (A.a t i).toNat + nodeSz (nds.getD i ⟨0, 0, [], [], []⟩) ≤ fpOf A ∧
    NodeAtI A (A.a t i).toNat (nds.getD i ⟨0, 0, [], [], []⟩)

def CompsAt (A : ISt) (cs : List (INode × ℕ)) : Prop :=
  ∀ i < cs.length, 0 ≤ A.a aCN i ∧
    (A.a aCN i).toNat + nodeSz (cs.getD i (⟨0, 0, [], [], []⟩, 0)).1 ≤ fpOf A ∧
    NodeAtI A (A.a aCN i).toNat (cs.getD i (⟨0, 0, [], [], []⟩, 0)).1 ∧
    A.a aCI i = (cs.getD i (⟨0, 0, [], [], []⟩, 0)).2

def CompWF (G : IntegerInput) (p : INode × ℕ) : Prop :=
  (p.2 = 0 ∧ p.1.J.length = 1 ∨ (p.2 = 1 ∨ p.2 = 2) ∧ 2 ≤ p.1.J.length) ∧
  p.1.rt < p.1.k ∧ p.1.k ≤ G.n ∧ p.1.arcs.length ≤ msz G ∧ p.1.phi.length = p.1.k ∧
  (∀ e ∈ p.1.arcs, e.tail < p.1.k ∧ e.head < p.1.k) ∧ (∀ t ∈ p.1.J, t < p.1.k ∧ t ≠ p.1.rt) ∧
  p.1.J.Nodup ∧ ∀ x ∈ p.1.phi, x < G.n

def BlockSpec (blk : HS) : Prop :=
  ∃ c : ℕ, ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r L : ℕ)
    (cs : List (INode × ℕ)) (nxt : List INode) (c0 : ℕ × List ℕ) (A : ISt),
    G.Valid → r < G.n → LawfulWordOracle O → GpAt A G r → Fresh A → A.v gL = L → 1 ≤ L →
    IncAt A c0 → cs ≠ [] → (∀ p ∈ cs, CompWF G p) → CompsAt A cs →
    (∀ p ∈ cs, ∀ e ∈ p.1.arcs, e.capacity ≤ tcap G) → L ≤ 2 * tcap G + 1 → c0.1 ≤ tcap G →
    nxt.length ≤ fpOf A →
    A.v vCC = cs.length → A.v vNX = nxt.length → NodesAt A aL1 nxt →
    (∀ Q ∈ cs.map (fun p => (compOf p.1 p.2).query (2 * L)), Q.Valid) →
    ValB W G (fpOf A + c * (flowVolume [joinQ (cs.map fun p => (compOf p.1 p.2).query (2 * L))] +
      cs.length + 1)) →
    XR W O blk A (c * (flowVolume [joinQ (cs.map fun p => (compOf p.1 p.2).query (2 * L))] +
        cs.length + 1)) (fun tr A' =>
      tr = (blockOut O (2 * L) (cs.map fun p => compOf p.1 p.2)).trace ∧ ChenCapacityTerminals.Exact.SPI.Keep A A' ∧ Fresh A' ∧
      fpOf A' ≤ fpOf A + c * (flowVolume [joinQ (cs.map fun p => (compOf p.1 p.2).query (2 * L))] +
        cs.length + 1) ∧
      (∀ j < fpOf A, A'.e j = A.e j) ∧ A'.a aA = A.a aA ∧ A'.a aL0 = A.a aL0 ∧
      A'.v gL = A.v gL ∧
      IncAt A' (bestOf c0 (blockOut O (2 * L) (cs.map fun p => compOf p.1 p.2)).cands) ∧
      A'.v vNX = (nxt ++ (blockOut O (2 * L) (cs.map fun p => compOf p.1 p.2)).next).length ∧
      NodesAt A' aL1 (nxt ++ (blockOut O (2 * L) (cs.map fun p => compOf p.1 p.2)).next))

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

noncomputable def scaleCost (so : SOut) (T : ℕ → ℕ) (Mz : ℕ) : ℕ :=
  flowVolume so.trace + so.trace.length + (Mz + 1) * so.stg +
    (so.bb.map fun p => bbCost (T p.2) Mz).sum + 1

def ScaleSpec (PT : List TrulySubcubicAPSP.Instr) (sc : HS) : Prop :=
  ∃ c wB : ℕ, ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r i : ℕ)
    (T : ℕ → ℕ) (c0 : ℕ × List ℕ) (A : ISt),
    G.Valid → r < G.n → LawfulWordOracle O → reachSet G r = Finset.range G.n →
    GpAt A G r → Fresh A → DZ A → IncAt A c0 → c0.1 ≤ tcap G → A.v gL = 2 ^ i → i ≤ nScales (prepG G r) →
    Monotone T → wB ≤ W →
    (∀ d, 1 ≤ d → d ≤ G.n → ∃ ticks m, ticks ≤ T d ∧ BBRun PT W (prepG G r) r (2 ^ i) d ticks m) →
    (∀ d, 1 ≤ d → d ≤ G.n → r ∉ tfOf PT W (prepG G r) r (2 ^ i) d) →
    (wB * (fpOf A + c * scaleCost (scaleOut O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i))
        T (msz (prepG G r)) + G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4) →
    ValB W G (fpOf A + c * scaleCost (scaleOut O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i))
        T (msz (prepG G r))) →
    XR W O sc A (c * scaleCost (scaleOut O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i))
        T (msz (prepG G r))) (fun tr A' =>
      tr = (scaleOut O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i)).trace ∧
      ChenCapacityTerminals.Exact.SPI.Keep A A' ∧ Fresh A' ∧
      fpOf A' ≤ fpOf A + c * scaleCost (scaleOut O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i))
        T (msz (prepG G r)) ∧
      (∀ j < fpOf A, A'.e j = A.e j) ∧
      IncAt A' (bestOf c0 (scaleOut O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i)).cands))

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPM

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SPI

theorem spm_foldr_trace (xs : List SOut) :
    (xs.foldr SOut.app SOut.nil).trace = (xs.map SOut.trace).flatten := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [SOut.app, ih]

theorem spm_foldr_cands (xs : List SOut) :
    (xs.foldr SOut.app SOut.nil).cands = (xs.map SOut.cands).flatten := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [SOut.app, ih]

theorem spm_foldr_stg (xs : List SOut) :
    (xs.foldr SOut.app SOut.nil).stg = (xs.map SOut.stg).sum := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [SOut.app, ih]

theorem spm_foldr_bb (xs : List SOut) :
    (xs.foldr SOut.app SOut.nil).bb = (xs.map SOut.bb).flatten := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [SOut.app, ih]

theorem spm_flowVolume_append (a b : List IntegerQuery) :
    flowVolume (a ++ b) = flowVolume a + flowVolume b := by
  simp [flowVolume]

theorem spm_bestOf_append (c0 : ℕ × List ℕ) (xs ys : List (ℕ × List ℕ)) :
    bestOf c0 (xs ++ ys) = bestOf (bestOf c0 xs) ys := by
  simp [bestOf, List.foldl_append]

theorem spm_bestOf_le (cs : List (ℕ × List ℕ)) : ∀ c0 : ℕ × List ℕ, (bestOf c0 cs).1 ≤ c0.1 := by
  induction cs with
  | nil => intro c0; exact le_rfl
  | cons a l ih =>
    intro c0
    show (bestOf (if a.1 < c0.1 then a else c0) l).1 ≤ c0.1
    refine le_trans (ih _) ?_
    split_ifs with h
    · exact le_of_lt h
    · exact le_rfl

theorem spm_bestOf_mem (cs : List (ℕ × List ℕ)) :
    ∀ c0 : ℕ × List ℕ, bestOf c0 cs = c0 ∨ bestOf c0 cs ∈ cs := by
  induction cs with
  | nil => intro c0; exact Or.inl rfl
  | cons a l ih =>
    intro c0
    show bestOf (if a.1 < c0.1 then a else c0) l = c0 ∨ bestOf (if a.1 < c0.1 then a else c0) l ∈ a :: l
    rcases ih (if a.1 < c0.1 then a else c0) with h | h
    · rw [h]; split_ifs
      · exact Or.inr (by simp)
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem spm_icut_le (arcs : List IntegerArc) (X : Finset ℕ) :
    icut arcs X ≤ (arcs.map IntegerArc.capacity).sum := by
  unfold icut
  induction arcs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have : (if a.tail ∉ X ∧ a.head ∈ X then a.capacity else 0) ≤ a.capacity := by split_ifs <;> omega
    omega

theorem spm_scale_stg (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L : ℕ) : 1 ≤ (scaleOut O Tf Gp r L).stg := by
  simp [scaleOut, SOut.app]

theorem spm_cost_sum (xs : List SOut) (T : ℕ → ℕ) (Mz : ℕ) :
    (xs.map fun so => scaleCost so T Mz).sum =
      flowVolume (xs.foldr SOut.app SOut.nil).trace + (xs.foldr SOut.app SOut.nil).trace.length +
      (Mz + 1) * (xs.foldr SOut.app SOut.nil).stg +
      (((xs.foldr SOut.app SOut.nil).bb.map fun p => bbCost (T p.2) Mz).sum) + xs.length := by
  induction xs with
  | nil => simp [SOut.nil, flowVolume]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.foldr_cons, SOut.app, scaleCost,
      spm_flowVolume_append, List.length_append, List.map_append, List.sum_append, List.length_cons]
    ring

theorem spm_stg_ge (xs : List SOut) (h : ∀ so ∈ xs, 1 ≤ so.stg) :
    xs.length ≤ (xs.foldr SOut.app SOut.nil).stg := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, SOut.app, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun so hs => h so (List.mem_cons_of_mem _ hs))
    omega

theorem spm_schedAll_eq (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → ℕ → Finset ℕ)
    (Gp : IntegerInput) (r : ℕ) :
    schedAll O Tf Gp r = ((List.range (nScales Gp + 1)).map fun i =>
      scaleOut O (Tf (2 ^ i)) Gp r (2 ^ i)).foldr SOut.app SOut.nil := rfl

theorem spm_firstTails_len (l : List IntegerArc) : ∀ acc : List ℕ,
    (l.foldl (fun acc e => if e.tail ∈ acc then acc else acc ++ [e.tail]) acc).length ≤
      acc.length + l.length := by
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    refine le_trans (ih _) ?_
    split_ifs <;> simp <;> omega

theorem spm_countP_sum (l : List IntegerArc) (n : ℕ) :
    ∑ v ∈ Finset.range n, l.countP (fun e => e.head = v) ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, List.length_cons]
    have : ∑ v ∈ Finset.range n, (if decide (a.head = v) = true then 1 else 0) ≤ 1 := by
      simp only [decide_eq_true_eq]
      rw [Finset.sum_ite_eq]; split_ifs <;> omega
    omega

theorem spm_prep_len (G : IntegerInput) (r : ℕ) : (prepG G r).arcs.length ≤ G.arcs.length := by
  show (prepArcs G r).length ≤ _
  unfold prepArcs
  rw [List.length_flatMap]
  have h1 : ∀ v, ((firstTails (inArcs G r v)).map fun u => (⟨u, v,
      (((inArcs G r v).filter (fun e => e.tail = u)).map IntegerArc.capacity).sum⟩ : IntegerArc)).length
      ≤ G.arcs.countP (fun e => e.head = v) := by
    intro v
    rw [List.length_map]
    refine le_trans (by simpa [firstTails] using spm_firstTails_len (inArcs G r v) []) ?_
    unfold inArcs
    split_ifs
    · simp
    · rw [← List.countP_eq_length_filter]; apply List.countP_mono_left
      intro x _ hx; simp only [decide_eq_true_eq] at hx ⊢; exact hx.1
  calc ((List.range G.n).map fun v => _).sum
      ≤ ((List.range G.n).map fun v => G.arcs.countP (fun e => e.head = v)).sum :=
        List.sum_le_sum (fun v _ => h1 v)
    _ = ∑ v ∈ Finset.range G.n, G.arcs.countP (fun e => e.head = v) := rfl
    _ ≤ G.arcs.length := spm_countP_sum G.arcs G.n

theorem spm_clog_le (x : ℕ) : Nat.clog 2 x ≤ x :=
  Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_two_pow_self))

end ChenCapacityTerminals.Exact.SP.SPM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

@[simp] theorem spi_toBV_v (A : ISt) (x : Fin NV) : (toBV W A).v x = BitVec.ofInt W (A.v x) := rfl
@[simp] theorem spi_toBV_a (A : ISt) (t : Fin NA) (k : ℕ) :
    (toBV W A).a t k = BitVec.ofInt W (A.a t k) := rfl
@[simp] theorem spi_toBV_e (A : ISt) (n : ℕ) : (toBV W A).e n = BitVec.ofInt W (A.e n) := rfl

theorem spi_toBV_setv (A : ISt) (x : Fin NV) (z : ℤ) :
    toBV W (A.setv x z) = (toBV W A).setv x (BitVec.ofInt W z) := by
  simp only [toBV, ISt.setv, St.setv, St.mk.injEq, and_true]
  funext y; by_cases h : y = x
  · subst h; simp
  · simp [h]

theorem spi_toBV_seta (A : ISt) (t : Fin NA) (k : ℕ) (z : ℤ) :
    toBV W (A.seta t k z) = (toBV W A).seta t k (BitVec.ofInt W z) := by
  simp only [toBV, ISt.seta, St.seta, St.mk.injEq, true_and, and_true]
  funext s l; by_cases h : s = t
  · subst h; by_cases hl : l = k
    · subst hl; simp
    · simp [hl]
  · simp [h]

theorem spi_toBV_sete (A : ISt) (n : ℕ) (z : ℤ) :
    toBV W (A.sete n z) = (toBV W A).sete n (BitVec.ofInt W z) := by
  simp only [toBV, ISt.sete, St.sete, St.mk.injEq, true_and]
  funext p; by_cases h : p = n
  · subst h; simp
  · simp [h]

theorem spi_toInt_nn {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ (W - 1)) :
    (BitVec.ofInt W z).toInt = z := by
  rcases Nat.eq_zero_or_pos W with hW | hW
  · subst hW; simp at h1; have : z = 0 := by omega
    subst this; simp
  · rw [BitVec.toInt_ofInt]
    have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
      push_cast; rw [← pow_succ']; congr 1; omega
    apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem spi_toInt {z : ℤ} (hW : 1 ≤ W) (h : ChenCapacityTerminals.Exact.SPI.InR W z) : (BitVec.ofInt W z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  obtain ⟨h1, h2⟩ := h
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem spi_InR_toInt (b : BitVec W) : ChenCapacityTerminals.Exact.SPI.InR W b.toInt :=
  ⟨BitVec.le_toInt (x := b), BitVec.toInt_lt (x := b)⟩

theorem spi_ofInt_inj {a b : ℤ} (hW : 1 ≤ W) (ha : ChenCapacityTerminals.Exact.SPI.InR W a) (hb : ChenCapacityTerminals.Exact.SPI.InR W b)
    (h : BitVec.ofInt W a = BitVec.ofInt W b) : a = b := by
  rw [← spi_toInt hW ha, ← spi_toInt hW hb, h]

theorem spi_toNat_nn {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ W) :
    (BitVec.ofInt W z).toNat = z.toNat := by
  rw [BitVec.toNat_ofInt]; congr 1
  apply Int.emod_eq_of_lt h0; push_cast; exact h1

theorem spi_InR_neg_one : ChenCapacityTerminals.Exact.SPI.InR W (-1) := by
  have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
  constructor <;> omega

theorem spi_InR_zero : ChenCapacityTerminals.Exact.SPI.InR W 0 := by
  have : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  constructor <;> omega

theorem spi_InR_of_nn {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ (W - 1)) : ChenCapacityTerminals.Exact.SPI.InR W z := by
  have : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  constructor <;> omega

theorem spi_pow_half_le : (2 : ℤ) ^ (W - 1) ≤ 2 ^ W :=
  pow_le_pow_right₀ (by norm_num) (by omega)

theorem spi_win_lt {z : ℤ} (h0 : 0 ≤ z) (hw : Win W z.toNat) : z < 2 ^ (W - 1) := by
  unfold Win at hw
  have : ((100 + 32 * z.toNat + 32 : ℕ) : ℤ) ≤ ((2 ^ (W - 1) : ℕ) : ℤ) := by exact_mod_cast hw
  push_cast at this; omega

def ReqOK (W : ℕ) (e : ℕ → ℤ) (b : ℕ) : Prop :=
  ∀ j, b ≤ j → j < b + 4 + 3 * (e (b + 1)).toNat → 0 ≤ e j ∧ e j < 2 ^ (W - 1)

theorem spi_readE {e : ℕ → ℤ} {b : ℕ} (h : ReqOK W e b) :
    readE (fun n => BitVec.ofInt W (e n)) b = readEI e b := by
  have key : ∀ j, b ≤ j → j < b + 4 + 3 * (e (b + 1)).toNat →
      (BitVec.ofInt W (e j)).toNat = (e j).toNat := by
    intro j h1 h2
    obtain ⟨a, c⟩ := h j h1 h2
    exact spi_toNat_nn a (lt_of_lt_of_le c spi_pow_half_le)
  simp only [readE, readEI]
  rw [key b le_rfl (by omega), key (b + 1) (by omega) (by omega),
    key (b + 2) (by omega) (by omega), key (b + 3) (by omega) (by omega)]
  congr 2
  apply List.map_congr_left
  intro i hi; rw [List.mem_range] at hi
  rw [key (b + 4 + 3 * i) (by omega) (by omega), key (b + 5 + 3 * i) (by omega) (by omega),
    key (b + 6 + 3 * i) (by omega) (by omega)]

theorem spi_writeE (e : ℕ → ℤ) (b : ℕ) (Q : IntegerQuery) (Ans : IntegerAnswer) :
    (fun n => BitVec.ofInt W (writeEI e b Q Ans n)) =
      writeE (fun n => BitVec.ofInt W (e n)) b Q Ans := by
  funext a; simp only [writeEI, writeE]
  split_ifs <;> simp [BitVec.ofInt_natCast]

theorem spi_hskip (A : ISt) : HExecI W O .skip A 0 [] A := HExec.skip _

theorem spi_hsetc (x : Fin NV) (c : ℤ) (A : ISt) :
    HExecI W O (.setc x c) A (cC c) [] (A.setv x c) := by
  unfold HExecI; rw [spi_toBV_setv]; exact HExec.setc x c _

theorem spi_hmov (x y : Fin NV) (A : ISt) : HExecI W O (.mov x y) A 2 [] (A.setv x (A.v y)) := by
  unfold HExecI; rw [spi_toBV_setv]; exact HExec.mov x y _

theorem spi_hadd (x y z : Fin NV) (A : ISt) :
    HExecI W O (.add x y z) A 1 [] (A.setv x (A.v y + A.v z)) := by
  unfold HExecI; rw [spi_toBV_setv, BitVec.ofInt_add]; exact HExec.add x y z _

theorem spi_hsub (x y z : Fin NV) (A : ISt) :
    HExecI W O (.sub x y z) A 1 [] (A.setv x (A.v y - A.v z)) := by
  unfold HExecI
  rw [spi_toBV_setv, sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← sub_eq_add_neg]
  exact HExec.sub x y z _

theorem spi_hmul (x y z : Fin NV) (A : ISt) :
    HExecI W O (.mul x y z) A 1 [] (A.setv x (A.v y * A.v z)) := by
  unfold HExecI; rw [spi_toBV_setv, BitVec.ofInt_mul]; exact HExec.mul x y z _

theorem spi_nat_toBV (A : ISt) (x : Fin NV) (h0 : 0 ≤ A.v x) (h1 : A.v x < 2 ^ (W - 1)) :
    (toBV W A).nat x = (A.v x).toNat := by
  simp only [St.nat, spi_toBV_v, spi_toInt_nn h0 h1]

theorem spi_haget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : ISt) (h0 : 0 ≤ A.v i)
    (hw : Win W (A.v i).toNat) :
    HExecI W O (.aget x t i) A (cA t) [] (A.setv x (A.a t (A.v i).toNat)) := by
  have hn := spi_nat_toBV (W := W) A i h0 (spi_win_lt h0 hw)
  have E := HExec.aget (O := O) x t i (toBV W A) (by rw [spi_toBV_v, spi_toInt_nn h0 (spi_win_lt h0 hw)]; exact h0)
    (by rw [hn]; exact hw)
  rw [hn] at E
  unfold HExecI; rw [spi_toBV_setv]; exact E

theorem spi_haset (t : Fin NA) (i y : Fin NV) (A : ISt) (h0 : 0 ≤ A.v i)
    (hw : Win W (A.v i).toNat) :
    HExecI W O (.aset t i y) A (cA t) [] (A.seta t (A.v i).toNat (A.v y)) := by
  have hn := spi_nat_toBV (W := W) A i h0 (spi_win_lt h0 hw)
  have E := HExec.aset (O := O) t i y (toBV W A) (by rw [spi_toBV_v, spi_toInt_nn h0 (spi_win_lt h0 hw)]; exact h0)
    (by rw [hn]; exact hw)
  rw [hn] at E
  unfold HExecI; rw [spi_toBV_seta]; exact E

theorem spi_heget (x p : Fin NV) (A : ISt) (h0 : 0 ≤ A.v p) (h1 : A.v p < 2 ^ (W - 1)) :
    HExecI W O (.eget x p) A 1 [] (A.setv x (A.e (A.v p).toNat)) := by
  have hn := spi_nat_toBV (W := W) A p h0 h1
  have E := HExec.eget (O := O) x p (toBV W A) (by rw [spi_toBV_v, spi_toInt_nn h0 h1]; exact h0)
  rw [hn] at E
  unfold HExecI; rw [spi_toBV_setv]; exact E

theorem spi_heset (p y : Fin NV) (A : ISt) (h0 : 0 ≤ A.v p) (h1 : A.v p < 2 ^ (W - 1)) :
    HExecI W O (.eset p y) A 1 [] (A.sete (A.v p).toNat (A.v y)) := by
  have hn := spi_nat_toBV (W := W) A p h0 h1
  have E := HExec.eset (O := O) p y (toBV W A) (by rw [spi_toBV_v, spi_toInt_nn h0 h1]; exact h0)
  rw [hn] at E
  unfold HExecI; rw [spi_toBV_sete]; exact E

def flowSt (O : IntegerQuery → IntegerAnswer) (A : ISt) (q r : Fin NV) : ISt :=
  ⟨A.v, A.a, writeEI A.e (A.v r).toNat (readEI A.e (A.v q).toNat) (O (readEI A.e (A.v q).toNat))⟩

def flowCost (Q : IntegerQuery) : ℕ := 4 + 4 * Q.graph.arcs.length + 2 * Q.graph.n

theorem spi_hflow (q r : Fin NV) (A : ISt) (hq0 : 0 ≤ A.v q) (hq1 : A.v q < 2 ^ (W - 1))
    (hr0 : 0 ≤ A.v r) (hr1 : A.v r < 2 ^ (W - 1)) (hreq : ReqOK W A.e (A.v q).toNat)
    (hval : (readEI A.e (A.v q).toNat).Valid) :
    HExecI W O (.flow q r) A (flowCost (readEI A.e (A.v q).toNat)) [readEI A.e (A.v q).toNat]
      (flowSt O A q r) := by
  have hnq := spi_nat_toBV (W := W) A q hq0 hq1
  have hnr := spi_nat_toBV (W := W) A r hr0 hr1
  have hR : readE (toBV W A).e ((toBV W A).nat q) = readEI A.e (A.v q).toNat := by
    rw [hnq]; exact spi_readE hreq
  have E := HExec.flow (O := O) q r (toBV W A)
    (by rw [spi_toBV_v, spi_toInt_nn hq0 hq1]; exact hq0)
    (by rw [spi_toBV_v, spi_toInt_nn hr0 hr1]; exact hr0) (by rw [hR]; exact hval)
  rw [hR, hnr] at E
  unfold HExecI flowCost
  have hst : toBV W (flowSt O A q r) = ⟨(toBV W A).v, (toBV W A).a,
      writeE (toBV W A).e (A.v r).toNat (readEI A.e (A.v q).toNat)
        (O (readEI A.e (A.v q).toNat))⟩ := by
    simp only [toBV, flowSt]; rw [spi_writeE]
  rw [hst]; exact E

theorem spi_hseq {a b : HS} {A A1 A2 : ISt} {t1 t2 : ℕ} {tr1 tr2 : List IntegerQuery}
    (h1 : HExecI W O a A t1 tr1 A1) (h2 : HExecI W O b A1 t2 tr2 A2) :
    HExecI W O (.seq a b) A (t1 + t2) (tr1 ++ tr2) A2 := HExec.seq _ _ _ _ _ _ _ _ _ h1 h2

theorem spi_hiteT (hW : 1 ≤ W) {c : Fin NV} {a b : HS} {A A' : ISt} {t : ℕ}
    {tr : List IntegerQuery} (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c)) (hlt : A.v c < 0) (h : HExecI W O a A t tr A') :
    HExecI W O (.ite c a b) A (t + 1) tr A' :=
  HExec.iteT _ _ _ _ _ _ _ (by rw [spi_toBV_v, spi_toInt hW hc]; exact hlt) h

theorem spi_hiteF {c : Fin NV} {a b : HS} {A A' : ISt} {t : ℕ}
    {tr : List IntegerQuery} (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c)) (hge : ¬ A.v c < 0) (h : HExecI W O b A t tr A') :
    HExecI W O (.ite c a b) A (t + 5) tr A' :=
  HExec.iteF _ _ _ _ _ _ _ (by rw [spi_toBV_v, spi_toInt_nn (by omega) hc.2]; exact hge) h

theorem spi_hloopF {c : Fin NV} {body : HS} {A : ISt} (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c)) (hge : ¬ A.v c < 0) :
    HExecI W O (.loop c body) A 5 [] A :=
  HExec.loopF _ _ _ (by rw [spi_toBV_v, spi_toInt_nn (by omega) hc.2]; exact hge)

theorem spi_hloopT (hW : 1 ≤ W) {c : Fin NV} {body : HS} {A A1 A2 : ISt} {t1 t2 : ℕ}
    {tr1 tr2 : List IntegerQuery} (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c)) (hlt : A.v c < 0)
    (hb : HExecI W O body A t1 tr1 A1) (hr : HExecI W O (.loop c body) A1 t2 tr2 A2) :
    HExecI W O (.loop c body) A (t1 + 5 + t2) (tr1 ++ tr2) A2 :=
  HExec.loopT _ _ _ _ _ _ _ _ _ (by rw [spi_toBV_v, spi_toInt hW hc]; exact hlt) hb hr

theorem spi_bridge {s : HS} {A : ISt} {t : ℕ} {tr : List IntegerQuery} {B : St W}
    (h : HExec O s (toBV W A) t tr B) : HExecI W O s A t tr (view B) := by
  unfold HExecI; rw [toBV_view]; exact h

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem XR.of_exec {s : HS} {A A' : ISt} {t c : ℕ} {tr : List IntegerQuery}
    {P : List IntegerQuery → ISt → Prop} (h : HExecI W O s A t tr A') (hc : t ≤ c) (hP : P tr A') :
    XR W O s A c P := ⟨t, tr, A', h, hc, hP⟩

theorem XR.seq {s1 s2 : HS} {A : ISt} {c1 c2 : ℕ} {P1 P2 : List IntegerQuery → ISt → Prop}
    (h1 : XR W O s1 A c1 P1)
    (h2 : ∀ tr1 A1, P1 tr1 A1 → XR W O s2 A1 c2 (fun tr2 A2 => P2 (tr1 ++ tr2) A2)) :
    XR W O (.seq s1 s2) A (c1 + c2) P2 := by
  obtain ⟨t1, tr1, A1, E1, ht1, p1⟩ := h1
  obtain ⟨t2, tr2, A2, E2, ht2, p2⟩ := h2 tr1 A1 p1
  exact ⟨t1 + t2, tr1 ++ tr2, A2, spi_hseq E1 E2, by omega, p2⟩

theorem XR.seq0 {s1 s2 : HS} {A : ISt} {c1 c2 : ℕ} {P1 : ISt → Prop}
    {P2 : List IntegerQuery → ISt → Prop}
    (h1 : XR W O s1 A c1 (fun tr A1 => tr = [] ∧ P1 A1))
    (h2 : ∀ A1, P1 A1 → XR W O s2 A1 c2 P2) :
    XR W O (.seq s1 s2) A (c1 + c2) P2 := by
  refine XR.seq h1 (fun tr1 A1 p1 => ?_)
  obtain ⟨rfl, p⟩ := p1
  simpa using h2 A1 p

theorem XR.mono {s : HS} {A : ISt} {c c' : ℕ} {P P' : List IntegerQuery → ISt → Prop}
    (h : XR W O s A c P) (hc : c ≤ c') (hP : ∀ tr A', P tr A' → P' tr A') : XR W O s A c' P' := by
  obtain ⟨t, tr, A', E, ht, p⟩ := h
  exact ⟨t, tr, A', E, by omega, hP _ _ p⟩

theorem XR.seqs_cons {s : HS} {r : List HS} {A : ISt} {c1 c2 : ℕ}
    {P1 P2 : List IntegerQuery → ISt → Prop} (h1 : XR W O s A c1 P1)
    (h2 : ∀ tr1 A1, P1 tr1 A1 → XR W O (seqs r) A1 c2 (fun tr2 A2 => P2 (tr1 ++ tr2) A2)) :
    XR W O (seqs (s :: r)) A (c1 + c2) P2 := XR.seq h1 h2

theorem XR.seqs_cons0 {s : HS} {r : List HS} {A : ISt} {c1 c2 : ℕ} {P1 : ISt → Prop}
    {P2 : List IntegerQuery → ISt → Prop} (h1 : XR W O s A c1 (fun tr A1 => tr = [] ∧ P1 A1))
    (h2 : ∀ A1, P1 A1 → XR W O (seqs r) A1 c2 P2) :
    XR W O (seqs (s :: r)) A (c1 + c2) P2 := XR.seq0 h1 h2

theorem XR.skip (A : ISt) : XR W O .skip A 0 (fun tr A' => tr = [] ∧ A' = A) :=
  XR.of_exec (spi_hskip A) le_rfl ⟨rfl, rfl⟩

theorem XR.seqs_nil (A : ISt) : XR W O (seqs []) A 0 (fun tr A' => tr = [] ∧ A' = A) := XR.skip A

theorem XR.skip' {A : ISt} {P : List IntegerQuery → ISt → Prop} (h : P [] A) : XR W O .skip A 0 P :=
  XR.of_exec (spi_hskip A) le_rfl h

theorem XR.ite (hW : 1 ≤ W) {c : Fin NV} {a b : HS} {A : ISt} {ca cb : ℕ}
    {P : List IntegerQuery → ISt → Prop} (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c))
    (ha : A.v c < 0 → XR W O a A ca P) (hb : ¬ A.v c < 0 → XR W O b A cb P) :
    XR W O (.ite c a b) A (max ca cb + 5) P := by
  by_cases h : A.v c < 0
  · obtain ⟨t, tr, A', E, ht, p⟩ := ha h
    exact ⟨t + 1, tr, A', spi_hiteT hW hc h E, by omega, p⟩
  · obtain ⟨t, tr, A', E, ht, p⟩ := hb h
    exact ⟨t + 5, tr, A', spi_hiteF hc h E, by omega, p⟩

theorem spi_setc (x : Fin NV) (c : ℤ) (A : ISt) :
    XR W O (.setc x c) A (cC c) (fun tr A' => tr = [] ∧ A' = A.setv x c) :=
  XR.of_exec (spi_hsetc x c A) le_rfl ⟨rfl, rfl⟩

theorem spi_mov (x y : Fin NV) (A : ISt) :
    XR W O (.mov x y) A 2 (fun tr A' => tr = [] ∧ A' = A.setv x (A.v y)) :=
  XR.of_exec (spi_hmov x y A) le_rfl ⟨rfl, rfl⟩

theorem spi_add (x y z : Fin NV) (A : ISt) :
    XR W O (.add x y z) A 1 (fun tr A' => tr = [] ∧ A' = A.setv x (A.v y + A.v z)) :=
  XR.of_exec (spi_hadd x y z A) le_rfl ⟨rfl, rfl⟩

theorem spi_sub (x y z : Fin NV) (A : ISt) :
    XR W O (.sub x y z) A 1 (fun tr A' => tr = [] ∧ A' = A.setv x (A.v y - A.v z)) :=
  XR.of_exec (spi_hsub x y z A) le_rfl ⟨rfl, rfl⟩

theorem spi_mul (x y z : Fin NV) (A : ISt) :
    XR W O (.mul x y z) A 1 (fun tr A' => tr = [] ∧ A' = A.setv x (A.v y * A.v z)) :=
  XR.of_exec (spi_hmul x y z A) le_rfl ⟨rfl, rfl⟩

theorem spi_aget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : ISt) (h0 : 0 ≤ A.v i)
    (hw : Win W (A.v i).toNat) :
    XR W O (.aget x t i) A 30 (fun tr A' => tr = [] ∧ A' = A.setv x (A.a t (A.v i).toNat)) :=
  XR.of_exec (spi_haget x t i A h0 hw) (cA_le t) ⟨rfl, rfl⟩

theorem spi_aset (t : Fin NA) (i y : Fin NV) (A : ISt) (h0 : 0 ≤ A.v i)
    (hw : Win W (A.v i).toNat) :
    XR W O (.aset t i y) A 30 (fun tr A' => tr = [] ∧ A' = A.seta t (A.v i).toNat (A.v y)) :=
  XR.of_exec (spi_haset t i y A h0 hw) (cA_le t) ⟨rfl, rfl⟩

theorem spi_eget (x p : Fin NV) (A : ISt) (h0 : 0 ≤ A.v p) (h1 : A.v p < 2 ^ (W - 1)) :
    XR W O (.eget x p) A 1 (fun tr A' => tr = [] ∧ A' = A.setv x (A.e (A.v p).toNat)) :=
  XR.of_exec (spi_heget x p A h0 h1) le_rfl ⟨rfl, rfl⟩

theorem spi_eset (p y : Fin NV) (A : ISt) (h0 : 0 ≤ A.v p) (h1 : A.v p < 2 ^ (W - 1)) :
    XR W O (.eset p y) A 1 (fun tr A' => tr = [] ∧ A' = A.sete (A.v p).toNat (A.v y)) :=
  XR.of_exec (spi_heset p y A h0 h1) le_rfl ⟨rfl, rfl⟩

theorem spi_flow (q r : Fin NV) (A : ISt) (hq0 : 0 ≤ A.v q) (hq1 : A.v q < 2 ^ (W - 1))
    (hr0 : 0 ≤ A.v r) (hr1 : A.v r < 2 ^ (W - 1)) (hreq : ReqOK W A.e (A.v q).toNat)
    (hval : (readEI A.e (A.v q).toNat).Valid) :
    XR W O (.flow q r) A (flowCost (readEI A.e (A.v q).toNat))
      (fun tr A' => tr = [readEI A.e (A.v q).toNat] ∧ A' = flowSt O A q r) :=
  XR.of_exec (spi_hflow q r A hq0 hq1 hr0 hr1 hreq hval) le_rfl ⟨rfl, rfl⟩

theorem spi_loop_count (hW : 1 ≤ W) (c : Fin NV) (body : HS) (N : ℕ) (hN : (N : ℤ) ≤ 2 ^ (W - 1))
    (cost : ℕ → ℕ) (Inv : ℕ → List IntegerQuery → ISt → Prop)
    (hc : ∀ k tr A, k ≤ N → Inv k tr A → A.v c = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ tr A, Inv k tr A →
      XR W O body A (cost k) (fun tr' A' => Inv (k + 1) (tr ++ tr') A')) :
    ∀ tr A, Inv 0 tr A → XR W O (.loop c body) A ((∑ k ∈ Finset.range N, (cost k + 5)) + 5)
      (fun tr' A' => Inv N (tr ++ tr') A') := by
  suffices H : ∀ j k, k + j = N → ∀ tr A, Inv k tr A →
      XR W O (.loop c body) A ((∑ i ∈ Finset.Ico k N, (cost i + 5)) + 5)
        (fun tr' A' => Inv N (tr ++ tr') A') by
    intro tr A h; simpa using H N 0 (by omega) tr A h
  intro j
  induction j with
  | zero =>
    intro k hk tr A h
    have hkN : k = N := by omega
    subst hkN
    have hv : A.v c = 0 := by rw [hc k tr A le_rfl h]; simp
    refine XR.of_exec (spi_hloopF (by rw [hv]; exact spi_InR_zero) (by omega)) (by simp) ?_
    simpa using h
  | succ j ih =>
    intro k hk tr A h
    have hlt : k < N := by omega
    have hv := hc k tr A hlt.le h
    obtain ⟨t1, tr1, A1, E1, ht1, p1⟩ := hstep k hlt tr A h
    obtain ⟨t2, tr2, A2, E2, ht2, p2⟩ := ih (k + 1) (by omega) (tr ++ tr1) A1 p1
    have hR : ChenCapacityTerminals.Exact.SPI.InR W (A.v c) := by
      rw [hv]; have : (0 : ℤ) < 2 ^ (W - 1) := by positivity
      constructor <;> omega
    refine ⟨t1 + 5 + t2, tr1 ++ tr2, A2, spi_hloopT hW hR (by omega) E1 E2, ?_, by simpa using p2⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]; omega

theorem spi_loop_count' (hW : 1 ≤ W) (c : Fin NV) (body : HS) (N : ℕ) (hN : (N : ℤ) ≤ 2 ^ (W - 1))
    (cost : ℕ) (Inv : ℕ → List IntegerQuery → ISt → Prop)
    (hc : ∀ k tr A, k ≤ N → Inv k tr A → A.v c = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ tr A, Inv k tr A →
      XR W O body A cost (fun tr' A' => Inv (k + 1) (tr ++ tr') A')) :
    ∀ tr A, Inv 0 tr A → XR W O (.loop c body) A (N * (cost + 5) + 5)
      (fun tr' A' => Inv N (tr ++ tr') A') := by
  intro tr A h
  have := spi_loop_count (O := O) hW c body N hN (fun _ => cost) Inv hc hstep tr A h
  simpa [Finset.sum_const, Finset.card_range] using this

theorem spi_loop_while (hW : 1 ≤ W) (c : Fin NV) (body : HS)
    (Inv : List IntegerQuery → ISt → Prop) (μ : ISt → ℕ) (cost : ℕ)
    (hc : ∀ tr A, Inv tr A → ChenCapacityTerminals.Exact.SPI.InR W (A.v c))
    (hstep : ∀ tr A, Inv tr A → A.v c < 0 →
      XR W O body A cost (fun tr' A' => Inv (tr ++ tr') A' ∧ μ A' < μ A)) :
    ∀ tr A, Inv tr A → XR W O (.loop c body) A (μ A * (cost + 5) + 5)
      (fun tr' A' => Inv (tr ++ tr') A' ∧ ¬ A'.v c < 0) := by
  intro tr A
  induction hm : μ A using Nat.strong_induction_on generalizing tr A with
  | _ n ih =>
    intro h
    by_cases hlt : A.v c < 0
    · obtain ⟨t1, tr1, A1, E1, ht1, p1, hμ⟩ := hstep tr A h hlt
      obtain ⟨t2, tr2, A2, E2, ht2, p2⟩ := ih (μ A1) (by omega) (tr ++ tr1) A1 rfl p1
      refine ⟨t1 + 5 + t2, tr1 ++ tr2, A2, spi_hloopT hW (hc tr A h) hlt E1 E2, ?_,
        by simpa using p2⟩
      have : μ A1 * (cost + 5) + 5 ≤ (n - 1) * (cost + 5) + 5 := by
        have : μ A1 ≤ n - 1 := by omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
      have h2 : (n - 1) * (cost + 5) + (cost + 5) = n * (cost + 5) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · exact XR.of_exec (spi_hloopF (hc tr A h) hlt) (by omega) (by simp only [List.append_nil]; exact ⟨h, hlt⟩)

theorem spi_loop_pot (hW : 1 ≤ W) (c : Fin NV) (body : HS)
    (Inv : List IntegerQuery → ISt → Prop) (μ : List IntegerQuery → ISt → ℕ)
    (hc : ∀ tr A, Inv tr A → ChenCapacityTerminals.Exact.SPI.InR W (A.v c))
    (hstep : ∀ tr A, Inv tr A → A.v c < 0 → ∃ k,
      XR W O body A k (fun tr' A' => Inv (tr ++ tr') A' ∧ μ (tr ++ tr') A' + k + 5 ≤ μ tr A)) :
    ∀ tr A, Inv tr A → XR W O (.loop c body) A (μ tr A + 5)
      (fun tr' A' => Inv (tr ++ tr') A' ∧ ¬ A'.v c < 0) := by
  intro tr A
  induction hm : μ tr A using Nat.strong_induction_on generalizing tr A with
  | _ n ih =>
    intro h
    by_cases hlt : A.v c < 0
    · obtain ⟨k, t1, tr1, A1, E1, ht1, p1, hμ⟩ := hstep tr A h hlt
      obtain ⟨t2, tr2, A2, E2, ht2, p2⟩ := ih (μ (tr ++ tr1) A1) (by omega) (tr ++ tr1) A1 rfl p1
      exact ⟨t1 + 5 + t2, tr1 ++ tr2, A2, spi_hloopT hW (hc tr A h) hlt E1 E2, by omega,
        by simpa using p2⟩
    · exact XR.of_exec (spi_hloopF (hc tr A h) hlt) (by omega) (by simp only [List.append_nil]; exact ⟨h, hlt⟩)

def hfor (i c lim one : Fin NV) (body : HS) : HS :=
  seqs [.setc i 0, .setc c 0, .sub c c lim, .loop c (seqs [body, .add i i one, .add c c one])]

theorem spi_hfor (hW : 1 ≤ W) (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i)
    (hlc : lim ≠ c) (hoi : one ≠ i) (hoc : one ≠ c)
    (body : HS) (N : ℕ) (hN : (N : ℤ) ≤ 2 ^ (W - 1)) (cost : ℕ → ℕ)
    (Inv : ℕ → List IntegerQuery → ISt → Prop) (A : ISt)
    (hNv : A.v lim = N) (hone : A.v one = 1)
    (hInv : ∀ k tr B w, Inv k tr B → Inv k tr (B.setv i w) ∧ Inv k tr (B.setv c w))
    (h0 : Inv 0 [] A)
    (hstep : ∀ k, k < N → ∀ tr B, Inv k tr B → B.v i = k → B.v c = (k : ℤ) - N → B.v one = 1 →
      XR W O body B (cost k) (fun tr' B' => Inv (k + 1) (tr ++ tr') B' ∧ B'.v i = k ∧
        B'.v c = (k : ℤ) - N ∧ B'.v one = 1)) :
    XR W O (hfor i c lim one body) A ((∑ k ∈ Finset.range N, (cost k + 7)) + 10) (Inv N) := by
  unfold hfor
  let Inv' : ℕ → List IntegerQuery → ISt → Prop := fun k tr B =>
    Inv k tr B ∧ B.v i = k ∧ B.v c = (k : ℤ) - N ∧ B.v one = 1
  have hbody : ∀ k, k < N → ∀ tr B, Inv' k tr B →
      XR W O (seqs [body, .add i i one, .add c c one]) B (cost k + 2)
        (fun tr' B' => Inv' (k + 1) (tr ++ tr') B') := by
    intro k hk tr B hB
    obtain ⟨hI, hi, hcv, ho⟩ := hB
    have e : cost k + 2 = cost k + (1 + (1 + 0)) := by omega
    rw [e]
    refine XR.seqs_cons (hstep k hk tr B hI hi hcv ho) (fun tr1 B1 p1 => ?_)
    obtain ⟨q1, q2, q3, q4⟩ := p1
    refine XR.seqs_cons0 (spi_add i i one B1) (fun B2 hB2 => ?_)
    refine XR.seqs_cons0 (spi_add c c one B2) (fun B3 hB3 => ?_)
    refine XR.skip' ?_
    subst hB2 hB3
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using (hInv _ _ _ _ (hInv _ _ _ (B1.v i + B1.v one) q1).1).2
    · simp [hic, q2, q4]
    · simp [q3, q4, hic.symm, hoi]; ring
    · simp [hoi, hoc, q4]
  have hloop := spi_loop_count (O := O) hW c (seqs [body, .add i i one, .add c c one]) N hN
    (fun k => cost k + 2) Inv' (fun k tr B _ hB => hB.2.2.1) hbody
  have e : (∑ k ∈ Finset.range N, (cost k + 7)) + 10 =
      cC 0 + (cC 0 + (1 + ((∑ k ∈ Finset.range N, (cost k + 2 + 5)) + 5 + 0))) := by
    rw [cC_0]; simp only [show ∀ k, cost k + 2 + 5 = cost k + 7 from fun k => by omega]; omega
  rw [e]
  refine XR.seqs_cons0 (spi_setc i 0 A) (fun A1 hA1 => ?_)
  refine XR.seqs_cons0 (spi_setc c 0 A1) (fun A2 hA2 => ?_)
  refine XR.seqs_cons0 (spi_sub c c lim A2) (fun A3 hA3 => ?_)
  have hI3 : Inv' 0 [] A3 := by
    subst hA1 hA2 hA3
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hInv _ _ _ _ (hInv _ _ _ _ (hInv _ _ _ 0 h0).1).2).2
    · simp [hic]
    · simp [hlc, hli, hNv]
    · simp [hoi, hoc, hone]
  refine XR.seqs_cons (hloop [] A3 hI3) (fun tr1 A4 p4 => ?_)
  refine XR.skip' ?_
  simpa using p4.1

theorem spi_hfor' (hW : 1 ≤ W) (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i)
    (hlc : lim ≠ c) (hoi : one ≠ i) (hoc : one ≠ c)
    (body : HS) (N : ℕ) (hN : (N : ℤ) ≤ 2 ^ (W - 1)) (cost : ℕ)
    (Inv : ℕ → List IntegerQuery → ISt → Prop) (A : ISt)
    (hNv : A.v lim = N) (hone : A.v one = 1)
    (hInv : ∀ k tr B w, Inv k tr B → Inv k tr (B.setv i w) ∧ Inv k tr (B.setv c w))
    (h0 : Inv 0 [] A)
    (hstep : ∀ k, k < N → ∀ tr B, Inv k tr B → B.v i = k → B.v c = (k : ℤ) - N → B.v one = 1 →
      XR W O body B cost (fun tr' B' => Inv (k + 1) (tr ++ tr') B' ∧ B'.v i = k ∧
        B'.v c = (k : ℤ) - N ∧ B'.v one = 1)) :
    XR W O (hfor i c lim one body) A (N * (cost + 7) + 10) (Inv N) := by
  have := spi_hfor (O := O) hW i c lim one hic hli hlc hoi hoc body N hN (fun _ => cost) Inv A
    hNv hone hInv h0 hstep
  simpa [Finset.sum_const, Finset.card_range] using this

def wpI (W : ℕ) : HS → (ISt → Prop) → ISt → Prop
  | .skip, Q, A => Q A
  | .setc x c, Q, A => Q (A.setv x c)
  | .mov x y, Q, A => Q (A.setv x (A.v y))
  | .add x y z, Q, A => Q (A.setv x (A.v y + A.v z))
  | .sub x y z, Q, A => Q (A.setv x (A.v y - A.v z))
  | .mul x y z, Q, A => Q (A.setv x (A.v y * A.v z))
  | .aget x t i, Q, A => 0 ≤ A.v i ∧ Win W (A.v i).toNat ∧ Q (A.setv x (A.a t (A.v i).toNat))
  | .aset t i y, Q, A => 0 ≤ A.v i ∧ Win W (A.v i).toNat ∧ Q (A.seta t (A.v i).toNat (A.v y))
  | .eget x p, Q, A => 0 ≤ A.v p ∧ A.v p < 2 ^ (W - 1) ∧ Q (A.setv x (A.e (A.v p).toNat))
  | .eset p y, Q, A => 0 ≤ A.v p ∧ A.v p < 2 ^ (W - 1) ∧ Q (A.sete (A.v p).toNat (A.v y))
  | .flow _ _, _, _ => False
  | .seq a b, Q, A => wpI W a (wpI W b Q) A
  | .ite c a b, Q, A => ChenCapacityTerminals.Exact.SPI.InR W (A.v c) ∧ (A.v c < 0 → wpI W a Q A) ∧ (¬ A.v c < 0 → wpI W b Q A)
  | .loop _ _, _, _ => False

def wcostI : HS → ℕ
  | .skip => 0
  | .setc _ c => cC c
  | .mov _ _ => 2
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .aget _ _ _ => 30
  | .aset _ _ _ => 30
  | .eget _ _ => 1
  | .eset _ _ => 1
  | .flow _ _ => 0
  | .seq a b => wcostI a + wcostI b
  | .ite _ a b => max (wcostI a) (wcostI b) + 5
  | .loop _ _ => 0

theorem spi_wp_ok (hW : 1 ≤ W) : ∀ (s : HS) (Q : ISt → Prop) (A : ISt), wpI W s Q A →
    XR W O s A (wcostI s) (fun tr A' => tr = [] ∧ Q A') := by
  intro s
  induction s with
  | skip => intro Q A h; exact XR.skip' ⟨rfl, h⟩
  | setc x c => intro Q A h; exact XR.mono (spi_setc x c A) le_rfl (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, h⟩)
  | mov x y => intro Q A h; exact XR.mono (spi_mov x y A) le_rfl (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, h⟩)
  | add x y z => intro Q A h; exact XR.mono (spi_add x y z A) le_rfl (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, h⟩)
  | sub x y z => intro Q A h; exact XR.mono (spi_sub x y z A) le_rfl (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, h⟩)
  | mul x y z => intro Q A h; exact XR.mono (spi_mul x y z A) le_rfl (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, h⟩)
  | aget x t i =>
    intro Q A h
    exact XR.mono (spi_aget x t i A h.1 h.2.1) le_rfl (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, h.2.2⟩)
  | aset t i y =>
    intro Q A h
    exact XR.mono (spi_aset t i y A h.1 h.2.1) le_rfl (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, h.2.2⟩)
  | eget x p =>
    intro Q A h
    exact XR.mono (spi_eget x p A h.1 h.2.1) le_rfl (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, h.2.2⟩)
  | eset p y =>
    intro Q A h
    exact XR.mono (spi_eset p y A h.1 h.2.1) le_rfl (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, h.2.2⟩)
  | flow q r => intro Q A h; exact h.elim
  | seq a b iha ihb =>
    intro Q A h
    exact XR.seq0 (iha _ A h) (fun A1 h1 => ihb Q A1 h1)
  | ite c a b iha ihb =>
    intro Q A h
    exact XR.ite hW h.1 (fun hc => iha Q A (h.2.1 hc)) (fun hc => ihb Q A (h.2.2 hc))
  | loop c body ih => intro Q A h; exact h.elim

theorem spi_wp_mono : ∀ (s : HS) (Q Q' : ISt → Prop) (A : ISt), (∀ B, Q B → Q' B) →
    wpI W s Q A → wpI W s Q' A := by
  intro s
  induction s with
  | seq a b iha ihb =>
    intro Q Q' A hQ h
    exact iha _ _ A (fun B hB => ihb Q Q' B hQ hB) h
  | ite c a b iha ihb =>
    intro Q Q' A hQ h
    exact ⟨h.1, fun hc => iha Q Q' A hQ (h.2.1 hc), fun hc => ihb Q Q' A hQ (h.2.2 hc)⟩
  | flow q r => intro Q Q' A _ h; exact h
  | loop c body _ => intro Q Q' A _ h; exact h
  | aget x t i => intro Q Q' A hQ h; exact ⟨h.1, h.2.1, hQ _ h.2.2⟩
  | aset t i y => intro Q Q' A hQ h; exact ⟨h.1, h.2.1, hQ _ h.2.2⟩
  | eget x p => intro Q Q' A hQ h; exact ⟨h.1, h.2.1, hQ _ h.2.2⟩
  | eset p y => intro Q Q' A hQ h; exact ⟨h.1, h.2.1, hQ _ h.2.2⟩
  | skip => intro Q Q' A hQ h; exact hQ _ h
  | setc x c => intro Q Q' A hQ h; exact hQ _ h
  | mov x y => intro Q Q' A hQ h; exact hQ _ h
  | add x y z => intro Q Q' A hQ h; exact hQ _ h
  | sub x y z => intro Q Q' A hQ h; exact hQ _ h
  | mul x y z => intro Q Q' A hQ h; exact hQ _ h

theorem spi_wp_seq (hW : 1 ≤ W) (a b : HS) (A : ISt) (c : ℕ) (P : List IntegerQuery → ISt → Prop)
    (h : wpI W a (fun A1 => XR W O b A1 c P) A) :
    XR W O (.seq a b) A (wcostI a + c) P :=
  XR.seq0 (spi_wp_ok hW a _ A h) (fun _ h1 => h1)

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.HL
  TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def patchV (A : ISt) (ws : List (Fin NV)) (B : St W) : ISt :=
  ⟨fun z => if z ∈ ws then (B.v z).toInt else A.v z, A.a, A.e⟩

theorem spi_toBV_patchV (A : ISt) (ws : List (Fin NV)) (B : St W)
    (ha : B.a = (toBV W A).a) (he : B.e = (toBV W A).e)
    (hv : ∀ z, z ∉ ws → B.v z = (toBV W A).v z) : toBV W (patchV A ws B) = B := by
  obtain ⟨Bv, Ba, Be⟩ := B
  simp only at ha he hv
  subst ha he
  simp only [toBV, patchV, St.mk.injEq, and_true]
  funext z
  by_cases h : z ∈ ws
  · simp [h]
  · simp only [h, if_false]; exact (hv z h).symm

theorem spi_hexec_patch {s : HS} {A : ISt} {t : ℕ} {tr : List IntegerQuery} {B : St W}
    (ws : List (Fin NV)) (h : HExec O s (toBV W A) t tr B)
    (ha : B.a = (toBV W A).a) (he : B.e = (toBV W A).e)
    (hv : ∀ z, z ∉ ws → B.v z = (toBV W A).v z) : HExecI W O s A t tr (patchV A ws B) := by
  unfold HExecI; rw [spi_toBV_patchV A ws B ha he hv]; exact h

theorem XR.of_runs {s : HS} {A : ISt} {c : ℕ} {P : St W → Prop} (ws : List (Fin NV))
    (h : Runs O s (toBV W A) c P)
    (hf : ∀ B, P B → B.a = (toBV W A).a ∧ B.e = (toBV W A).e ∧
      ∀ z, z ∉ ws → B.v z = (toBV W A).v z) :
    XR W O s A c (fun tr A' => tr = [] ∧ P (toBV W A') ∧ A'.a = A.a ∧ A'.e = A.e ∧
      (∀ z, z ∉ ws → A'.v z = A.v z) ∧ ∀ z, z ∈ ws → ChenCapacityTerminals.Exact.SPI.InR W (A'.v z)) := by
  obtain ⟨t, B, E, p, ht⟩ := h
  obtain ⟨ha, he, hv⟩ := hf B p
  have hB := spi_toBV_patchV A ws B ha he hv
  refine ⟨t, [], patchV A ws B, spi_hexec_patch ws E ha he hv, ht, rfl, by rw [hB]; exact p,
    rfl, rfl, fun z hz => by simp [patchV, hz], fun z hz => ?_⟩
  simp only [patchV, hz, if_true]; exact spi_InR_toInt _

theorem spi_ltS (hW : 1 ≤ W) (x y r d : Fin NV) (hrd : r ≠ d) (hdx : d ≠ x) (hdy : d ≠ y)
    (A : ISt) (hx : ChenCapacityTerminals.Exact.SPI.InR W (A.v x)) (hy : ChenCapacityTerminals.Exact.SPI.InR W (A.v y)) :
    XR W O (ltS x y r d) A 40 (fun tr A' => tr = [] ∧
      A'.v r = (if A.v x < A.v y then -1 else 0) ∧
      (∀ z, z ≠ r → z ≠ d → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e) := by
  refine XR.mono (XR.of_runs [r, d] (ltS_runs (O := O) x y r d hrd hdx hdy (toBV W A))
    (fun B hB => ⟨hB.2.2.1, hB.2.2.2, fun z hz => ?_⟩)) le_rfl ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    exact hB.2.1 z hz.1 hz.2
  · rintro tr A' ⟨rfl, ⟨hr, -⟩, ha, he, hv, hin⟩
    refine ⟨rfl, ?_, fun z h1 h2 => hv z (by simp [h1, h2]), ha, he⟩
    have hrR : ChenCapacityTerminals.Exact.SPI.InR W (A'.v r) := hin r (by simp)
    simp only [spi_toBV_v, spi_toInt hW hx, spi_toInt hW hy, bTrue, bFalse] at hr
    split_ifs at hr ⊢
    · exact spi_ofInt_inj hW hrR spi_InR_neg_one hr
    · exact spi_ofInt_inj hW hrR spi_InR_zero hr

theorem spi_eqS (hW : 1 ≤ W) (x y r d u : Fin NV) (hrd : r ≠ d) (hru : r ≠ u) (hdu : d ≠ u)
    (A : ISt) (hx : ChenCapacityTerminals.Exact.SPI.InR W (A.v x)) (hy : ChenCapacityTerminals.Exact.SPI.InR W (A.v y)) :
    XR W O (eqS x y r d u) A 40 (fun tr A' => tr = [] ∧
      A'.v r = (if A.v x = A.v y then -1 else 0) ∧
      (∀ z, z ≠ r → z ≠ d → z ≠ u → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e) := by
  refine XR.mono (XR.of_runs [r, d, u] (eqS_runs (O := O) x y r d u hrd hru hdu (toBV W A))
    (fun B hB => ⟨hB.2.2.1, hB.2.2.2, fun z hz => ?_⟩)) le_rfl ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    exact hB.2.1 z hz.1 hz.2.1 hz.2.2
  · rintro tr A' ⟨rfl, ⟨hr, -⟩, ha, he, hv, hin⟩
    refine ⟨rfl, ?_, fun z h1 h2 h3 => hv z (by simp [h1, h2, h3]), ha, he⟩
    have hrR : ChenCapacityTerminals.Exact.SPI.InR W (A'.v r) := hin r (by simp)
    have hiff : (BitVec.ofInt W (A.v x) = BitVec.ofInt W (A.v y)) ↔ A.v x = A.v y :=
      ⟨spi_ofInt_inj hW hx hy, fun h => by rw [h]⟩
    simp only [spi_toBV_v, hiff, bTrue, bFalse] at hr
    split_ifs at hr ⊢
    · exact spi_ofInt_inj hW hrR spi_InR_neg_one hr
    · exact spi_ofInt_inj hW hrR spi_InR_zero hr

def initI (words : List ℤ) : ISt := ⟨fun _ => 0, fun _ _ => 0, fun n => words.getD n 0⟩

theorem spi_rep_init (words : List ℤ) : Rep (loadWords W words) (toBV W (initI words)) := by
  refine ⟨fun x => ?_, fun t k => ?_, fun n => ?_⟩
  · simp only [loadWords, toBV, initI]; rw [if_pos (by unfold vaddr; omega)]; simp
  · simp only [loadWords, toBV, initI]; rw [if_pos (by unfold aaddr; omega)]; simp
  · simp only [loadWords, toBV, initI]; rw [if_neg (by omega)]; simp

theorem spi_wordrun (hW : 1 ≤ W) {s : HS} {words : List ℤ} {t : ℕ} {tr : List IntegerQuery}
    {A' : ISt} (h : HExecI W O s (initI words) t tr A') :
    ∃ out : ℤ → BitVec W, WordRun (Stmt.prog hcfg s.compile) O 0 (loadWords W words) (t + 1) tr out ∧
      ∀ n : ℕ, out n = BitVec.ofInt W (A'.e n) := by
  obtain ⟨m', hex, hrep⟩ := HExec.sim h _ (spi_rep_init (W := W) words)
  exact ⟨m', Stmt.prog_run hcfg (by omega) hex, fun n => hrep.2.2 n⟩

theorem spi_wordrun_XR (hW : 1 ≤ W) {s : HS} {words : List ℤ} {c : ℕ}
    {P : List IntegerQuery → ISt → Prop} (h : XR W O s (initI words) c P) :
    ∃ t tr A' out, WordRun (Stmt.prog hcfg s.compile) O 0 (loadWords W words) t tr out ∧
      t ≤ c + 1 ∧ P tr A' ∧ ∀ n : ℕ, out n = BitVec.ofInt W (A'.e n) := by
  obtain ⟨t, tr, A', E, ht, p⟩ := h
  obtain ⟨out, hr, ho⟩ := spi_wordrun hW E
  exact ⟨t + 1, tr, A', out, hr, by omega, p, ho⟩

end ChenCapacityTerminals.Exact.SPI


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPM

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SPI
  ChenCapacityTerminals.Exact.HV

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spm_gpat_of {A A' : ISt} {G : IntegerInput} {r : ℕ} (h : GpAt A G r)
    (ha : ∀ t : Fin NA, t = aPT ∨ t = aPH ∨ t = aPC ∨ t = aMA → A'.a t = A.a t)
    (hg : ∀ s < 6, A'.a aG s = A.a aG s) (hn : A'.v gN = A.v gN) (hr : A'.v gR = A.v gR) :
    GpAt A' G r where
  hn := by rw [hn]; exact h.hn
  hr := by rw [hr]; exact h.hr
  hm := by rw [hg sM' (by decide)]; exact h.hm
  hM := by rw [hg sMS (by decide)]; exact h.hM
  htc := by rw [hg sTC (by decide)]; exact h.htc
  hns := by rw [hg sNS (by decide)]; exact h.hns
  hd0 := by rw [hg sD0 (by decide)]; exact h.hd0
  hL0 := by rw [hg sL0 (by decide)]; exact h.hL0
  harc j hj := by
    rw [ha aPT (by simp), ha aPH (by simp), ha aPC (by simp)]; exact h.harc j hj
  hmass v hv := by rw [ha aMA (by simp)]; exact h.hmass v hv

theorem spm_gpat_keep {A A' : ISt} {G : IntegerInput} {r : ℕ} (h : GpAt A G r) (hk : ChenCapacityTerminals.Exact.SPI.Keep A A') :
    GpAt A' G r :=
  spm_gpat_of h hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2.1

theorem spm_firstTails_mem (l : List IntegerArc) : ∀ (acc : List ℕ) (x : ℕ),
    x ∈ l.foldl (fun acc e => if e.tail ∈ acc then acc else acc ++ [e.tail]) acc →
      x ∈ acc ∨ ∃ a ∈ l, a.tail = x := by
  induction l with
  | nil => intro acc x h; exact Or.inl h
  | cons a l ih =>
    intro acc x h
    simp only [List.foldl_cons] at h
    rcases ih _ x h with h1 | ⟨b, hb, hb2⟩
    · split_ifs at h1
      · exact Or.inl h1
      · rw [List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨a, by simp, h1.symm⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb2⟩

theorem spm_prep_mem {G : IntegerInput} (r : ℕ) (hG : G.Valid) :
    ∀ e ∈ (prepG G r).arcs, e.tail < G.n ∧ e.head < G.n := by
  intro e he
  simp only [prepG, prepArcs, List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨v, hv, u, hu, rfl⟩ := he
  refine ⟨?_, hv⟩
  rcases spm_firstTails_mem _ [] u hu with h | ⟨a, ha, rfl⟩
  · simp at h
  · unfold inArcs at ha
    split_ifs at ha
    · simp at ha
    · exact (hG.2 a (List.mem_filter.mp ha).1).1

theorem spm_cap_le_tcap {Gp : IntegerInput} {e : IntegerArc} (he : e ∈ Gp.arcs) :
    e.capacity ≤ tcap Gp :=
  List.le_sum_of_mem (List.mem_map_of_mem he)

theorem spm_sum_getD {α : Type} (d : α) (g : α → ℕ) (l : List α) :
    (l.map g).sum = ∑ j ∈ Finset.range l.length, g (l.getD j d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

def mI : Fin NV := 0
def mC : Fin NV := 1
def mLim : Fin NV := 2
def mOne : Fin NV := 3
def mAcc : Fin NV := 4
def mV0 : Fin NV := 5
def mT : Fin NV := 6
def mH : Fin NV := 7
def mCp : Fin NV := 8
def mF1 : Fin NV := 9
def mF2 : Fin NV := 10
def mD : Fin NV := 11
def mU : Fin NV := 12
def mZ : Fin NV := 13
def mK : Fin NV := 14

def initBody : HS :=
  seqs [ seqs [.aget mT aPT mI, .aget mH aPH mI, .aget mCp aPC mI],
    eqS mH mV0 mF1 mD mU, eqS mT mV0 mF2 mD mU,
    .ite mF1 (.ite mF2 .skip (.add mAcc mAcc mCp)) .skip ]

def initB : HS := seqs [.sub mV0 mZ mV0, .setc mAcc 0, .setc mK 0, .aget mLim aG mK, .setc mOne 1]

def initC : HS := seqs [.mov gBV mAcc, .eset gFP mV0, .mov gBP gFP, .setc gBL 1, .setc mOne 1,
  .add gFP gFP mOne]

def initProg : HS :=
  seqs [.setc mZ 0, eqS gR mZ mV0 mD mU, initB, hfor mI mC mLim mOne initBody, initC]

def fI (G : IntegerInput) (r j : ℕ) : ℕ :=
  if ((prepG G r).arcs.getD j default).tail ∉ ({v0 r} : Finset ℕ) ∧
      ((prepG G r).arcs.getD j default).head ∈ ({v0 r} : Finset ℕ) then
    ((prepG G r).arcs.getD j default).capacity else 0

theorem spm_icut_eq (G : IntegerInput) (r : ℕ) :
    icut (prepG G r).arcs {v0 r} = ∑ j ∈ Finset.range (prepG G r).arcs.length, fI G r j := by
  unfold icut fI; exact spm_sum_getD default _ _

def InitInv (A0 : ISt) (G : IntegerInput) (r k : ℕ) (tr : List IntegerQuery) (B : ISt) : Prop :=
  tr = [] ∧ B.v mAcc = ((∑ j ∈ Finset.range k, fI G r j : ℕ) : ℤ) ∧ B.v mV0 = (v0 r : ℤ) ∧
    B.v mLim = (prepG G r).arcs.length ∧ (∀ x : Fin NV, 16 ≤ x.val → B.v x = A0.v x) ∧
    B.a = A0.a ∧ B.e = A0.e

end ChenCapacityTerminals.Exact.SP.SPM


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPM

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SPI
  ChenCapacityTerminals.Exact.HV

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spm_body_step (hW : 1 ≤ W) (A0 : ISt) (G : IntegerInput) (r : ℕ) (hG : G.Valid)
    (hgp : GpAt A0 G r)
    (hb : ((G.n + (prepG G r).arcs.length + tcap (prepG G r) + 2 : ℕ) : ℤ) * 200 < 2 ^ (W - 1))
    (k : ℕ) (hk : k < (prepG G r).arcs.length) (tr : List IntegerQuery) (B : ISt)
    (hI : InitInv A0 G r k tr B) (hi : B.v mI = k)
    (hc : B.v mC = (k : ℤ) - (prepG G r).arcs.length) (ho : B.v mOne = 1) :
    XR W O initBody B 300 (fun tr' B' => InitInv A0 G r (k + 1) (tr ++ tr') B' ∧ B'.v mI = k ∧
      B'.v mC = (k : ℤ) - (prepG G r).arcs.length ∧ B'.v mOne = 1) := by
  obtain ⟨htr, hacc, hv0, hlim, hhi, ha, he⟩ := hI
  set e := (prepG G r).arcs.getD k default with he_def
  have hmem : e ∈ (prepG G r).arcs := by
    rw [he_def, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have hte := spm_prep_mem r hG e hmem
  have hce := spm_cap_le_tcap hmem
  obtain ⟨hT, hH, hC⟩ := hgp.harc k hk
  rw [← ha] at hT hH hC
  rw [← he_def] at hT hH hC
  clear_value e
  have hv0n : v0 r ≤ 1 := by unfold v0; split_ifs <;> omega
  have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  have hWk : Win W k := by
    unfold Win
    have h2 : ((100 + 32 * k + 32 : ℕ) : ℤ) ≤ 2 ^ (W - 1) := by push_cast at hb ⊢; omega
    exact_mod_cast h2

  let Q1 : ISt → Prop := fun B1 => B1.v mT = e.tail ∧ B1.v mH = e.head ∧ B1.v mCp = e.capacity ∧
    (∀ z, z ≠ mT → z ≠ mH → z ≠ mCp → B1.v z = B.v z) ∧ B1.a = B.a ∧ B1.e = B.e
  have h1 : XR W O (seqs [.aget mT aPT mI, .aget mH aPH mI, .aget mCp aPC mI]) B 90
      (fun tr A1 => tr = [] ∧ Q1 A1) := by
    refine XR.mono (spi_wp_ok hW _ Q1 B ?_) (by simp [seqs, wcostI]) (fun _ _ h => h)
    simp only [seqs, wpI, ISt.setv_v, hi, Q1]
    refine ⟨by omega, by simpa using hWk, by simp [mT, mI], by simpa [mT, mI] using hWk, ?_⟩
    refine ⟨by simp [mT, mI, mH], by simpa [mT, mI, mH] using hWk, ?_⟩
    simp only [mT, mH, mCp, mI, ISt.setv, Int.toNat_natCast] at hT hH hC ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, hT]
    · simp [Function.update_apply, hH]
    · simp [Function.update_apply, hC]
    · intro z h1 h2 h3; simp [Function.update_apply, h1, h2, h3]
    all_goals trivial
  have hInR : ∀ z : ℕ, (z : ℤ) * 200 < 2 ^ (W - 1) → ChenCapacityTerminals.Exact.SPI.InR W (z : ℤ) := fun z hz =>
    spi_InR_of_nn (by positivity) (by omega)
  have hbn : ((G.n : ℕ) : ℤ) * 200 < 2 ^ (W - 1) := by push_cast at hb ⊢; omega
  have hbt : ((tcap (prepG G r) : ℕ) : ℤ) * 200 < 2 ^ (W - 1) := by push_cast at hb ⊢; omega
  refine XR.mono (c := 90 + (40 + (40 + (wcostI (.ite mF1 (.ite mF2 .skip (.add mAcc mAcc mCp)) .skip)
    + 0)))) ?_ (by simp [wcostI]) (fun _ _ h => h)
  unfold initBody
  refine XR.seqs_cons0 h1 (fun B1 hB1 => ?_)
  obtain ⟨b1T, b1H, b1C, b1o, b1a, b1e⟩ := hB1
  have b1V : B1.v mV0 = (v0 r : ℤ) := by rw [b1o mV0 (by decide) (by decide) (by decide), hv0]
  refine XR.seqs_cons0 (spi_eqS hW mH mV0 mF1 mD mU (by decide) (by decide) (by decide) B1
    (by rw [b1H]; exact hInR _ (by have := hte.2; push_cast at hbn ⊢; omega))
    (by rw [b1V]; exact hInR _ (by have := hv0n; push_cast at hbn ⊢; omega))) (fun B2 hB2 => ?_)
  obtain ⟨b2F, b2o, b2a, b2e⟩ := hB2
  have b2T : B2.v mT = e.tail := by rw [b2o mT (by decide) (by decide) (by decide), b1T]
  have b2V : B2.v mV0 = (v0 r : ℤ) := by rw [b2o mV0 (by decide) (by decide) (by decide), b1V]
  refine XR.seqs_cons0 (spi_eqS hW mT mV0 mF2 mD mU (by decide) (by decide) (by decide) B2
    (by rw [b2T]; exact hInR _ (by have := hte.1; push_cast at hbn ⊢; omega))
    (by rw [b2V]; exact hInR _ (by have := hv0n; push_cast at hbn ⊢; omega))) (fun B3 hB3 => ?_)
  obtain ⟨b3F, b3o, b3a, b3e⟩ := hB3
  have v3 : ∀ z, z ≠ mF2 → z ≠ mD → z ≠ mU → z ≠ mF1 → z ≠ mT → z ≠ mH → z ≠ mCp →
      B3.v z = B.v z := fun z h1 h2 h3 h4 h5 h6 h7 => by
    rw [b3o z h1 h2 h3, b2o z h4 h2 h3, b1o z h5 h6 h7]
  have b3F1 : B3.v mF1 = if (e.head : ℤ) = v0 r then -1 else 0 := by
    rw [b3o mF1 (by decide) (by decide) (by decide), b2F, b1H, b1V]
  have b3F2 : B3.v mF2 = if (e.tail : ℤ) = v0 r then -1 else 0 := by
    rw [b3F, b2T, b2V]
  have b3C : B3.v mCp = e.capacity := by
    rw [b3o mCp (by decide) (by decide) (by decide), b2o mCp (by decide) (by decide) (by decide), b1C]
  have b3acc : B3.v mAcc = B.v mAcc := v3 mAcc (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have b3v0 : B3.v mV0 = B.v mV0 := v3 mV0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have b3lim : B3.v mLim = B.v mLim := v3 mLim (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have b3i : B3.v mI = B.v mI := v3 mI (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have b3c : B3.v mC = B.v mC := v3 mC (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have b3one : B3.v mOne = B.v mOne := v3 mOne (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have b3hi : ∀ x : Fin NV, 16 ≤ x.val → B3.v x = A0.v x := fun x hx => by
    rw [v3 x, hhi x hx] <;> (rintro rfl; revert hx; decide)
  have b3A : B3.a = A0.a := by rw [b3a, b2a, b1a, ha]
  have b3E : B3.e = A0.e := by rw [b3e, b2e, b1e, he]
  have hfk : fI G r k = if e.tail ≠ v0 r ∧ e.head = v0 r then e.capacity else 0 := by
    unfold fI; rw [← he_def]; simp
  refine XR.seqs_cons0 (spi_wp_ok hW _ (fun B4 => InitInv A0 G r (k + 1) (tr ++ []) B4 ∧
    B4.v mI = k ∧ B4.v mC = (k : ℤ) - (prepG G r).arcs.length ∧ B4.v mOne = 1) B3 ?_)
    (fun B4 hB4 => XR.skip' hB4)
  simp only [wpI]
  have hInR1 : ChenCapacityTerminals.Exact.SPI.InR W (B3.v mF1) := by rw [b3F1]; split_ifs; exacts [spi_InR_neg_one, spi_InR_zero]
  have hInR2 : ChenCapacityTerminals.Exact.SPI.InR W (B3.v mF2) := by rw [b3F2]; split_ifs; exacts [spi_InR_neg_one, spi_InR_zero]
  subst htr
  refine ⟨hInR1, fun hF1 => ⟨hInR2, fun hF2 => ?_, fun hF2 => ?_⟩, fun hF1 => ?_⟩
  · have hh : e.head = v0 r := by rw [b3F1] at hF1; split_ifs at hF1 with h <;> omega
    have ht : e.tail = v0 r := by rw [b3F2] at hF2; split_ifs at hF2 with h <;> omega
    exact ⟨⟨rfl, by rw [b3acc, hacc, Finset.sum_range_succ, hfk, if_neg (show ¬ (e.tail ≠ v0 r ∧ e.head = v0 r) by omega)]; simp,
      by rw [b3v0, hv0], by rw [b3lim, hlim], b3hi, b3A, b3E⟩,
      by rw [b3i, hi], by rw [b3c, hc], by rw [b3one, ho]⟩
  · have hh : e.head = v0 r := by rw [b3F1] at hF1; split_ifs at hF1 with h <;> omega
    have ht : e.tail ≠ v0 r := by rw [b3F2] at hF2; split_ifs at hF2 with h <;> omega
    refine ⟨⟨rfl, ?_, ?_, ?_, fun x hx => ?_, b3A, b3E⟩, ?_, ?_, ?_⟩ <;>
      simp only [ISt.setv_v, if_neg (show ¬ (mI = mAcc) by decide), if_neg (show ¬ (mC = mAcc) by decide),
        if_neg (show ¬ (mOne = mAcc) by decide), if_neg (show ¬ (mV0 = mAcc) by decide),
        if_neg (show ¬ (mLim = mAcc) by decide), if_pos rfl]
    · rw [b3acc, hacc, b3C, Finset.sum_range_succ, hfk, if_pos (show e.tail ≠ v0 r ∧ e.head = v0 r from ⟨ht, hh⟩)]; push_cast; ring
    · rw [b3v0, hv0]
    · rw [b3lim, hlim]
    · rw [if_neg (by rintro rfl; revert hx; decide)]; exact b3hi x hx
    · rw [b3i, hi]
    · rw [b3c, hc]
    · rw [b3one, ho]
  · have hh : e.head ≠ v0 r := by rw [b3F1] at hF1; split_ifs at hF1 with h <;> omega
    exact ⟨⟨rfl, by rw [b3acc, hacc, Finset.sum_range_succ, hfk, if_neg (show ¬ (e.tail ≠ v0 r ∧ e.head = v0 r) by omega)]; simp,
      by rw [b3v0, hv0], by rw [b3lim, hlim], b3hi, b3A, b3E⟩,
      by rw [b3i, hi], by rw [b3c, hc], by rw [b3one, ho]⟩

theorem spm_init (hW : 1 ≤ W) (G : IntegerInput) (r : ℕ) (hG : G.Valid) (hrn : r < G.n) (A : ISt)
    (hgp : GpAt A G r) (hfp0 : 0 ≤ A.v gFP)
    (hb : ((fpOf A + G.n + (prepG G r).arcs.length + tcap (prepG G r) + 2 : ℕ) : ℤ) * 200 <
      2 ^ (W - 1)) :
    XR W O initProg A (400 * ((prepG G r).arcs.length + 1)) (fun tr A' => tr = [] ∧ A'.a = A.a ∧
      A'.e = Function.update A.e (fpOf A) (v0 r : ℤ) ∧ A'.v gFP = A.v gFP + 1 ∧
      A'.v gBV = (icut (prepG G r).arcs {v0 r} : ℤ) ∧ A'.v gBP = A.v gFP ∧ A'.v gBL = 1 ∧
      ∀ x : Fin NV, 56 ≤ x.val → x ≠ gFP → x ≠ gBV → x ≠ gBP → x ≠ gBL → A'.v x = A.v x) := by
  set N := (prepG G r).arcs.length with hN_def
  have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  have hfpA : ((fpOf A : ℕ) : ℤ) = A.v gFP := by unfold fpOf; omega
  have hb' : ((G.n + N + tcap (prepG G r) + 2 : ℕ) : ℤ) * 200 < 2 ^ (W - 1) := by
    push_cast at hb ⊢; omega
  have hr : (r : ℤ) * 200 < 2 ^ (W - 1) := by
    have : (r : ℤ) < G.n := by exact_mod_cast hrn
    push_cast at hb' ⊢; omega
  refine XR.mono (c := cC 0 + (40 + (wcostI initB + ((N * (300 + 7) + 10) + (wcostI initC + 0)))))
    ?_ ?_ (fun _ _ h => h)
  rotate_left
  · have h1 : wcostI initB ≤ 100 := by simp [initB, seqs, wcostI]; decide
    have h2 : wcostI initC ≤ 100 := by simp [initC, seqs, wcostI]; decide
    rw [cC_0]; omega
  unfold initProg
  refine XR.seqs_cons0 (spi_setc mZ 0 A) (fun A1 hA1 => ?_)
  subst hA1
  refine XR.seqs_cons0 (spi_eqS hW gR mZ mV0 mD mU (by decide) (by decide) (by decide) _
    (by simp only [ISt.setv_v, if_neg (show ¬ gR = mZ by decide), hgp.hr]
        exact spi_InR_of_nn (by positivity) (by omega))
    (by simp only [ISt.setv_v, if_pos rfl]; exact spi_InR_zero)) (fun A2 hA2 => ?_)
  obtain ⟨a2V, a2o, a2a, a2e⟩ := hA2
  simp only [ISt.setv_v, if_neg (show ¬ gR = mZ by decide), if_pos rfl, hgp.hr] at a2V
  have a2Z : A2.v mZ = 0 := by rw [a2o mZ (by decide) (by decide) (by decide)]; simp
  have a2hi : ∀ x : Fin NV, 16 ≤ x.val → A2.v x = A.v x := fun x hx => by
    rw [a2o x (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide)
      (by rintro rfl; revert hx; decide)]
    simp only [ISt.setv_v]; rw [if_neg (by rintro rfl; revert hx; decide)]
  have a2a' : A2.a = A.a := by rw [a2a]; rfl
  have a2e' : A2.e = A.e := by rw [a2e]; rfl
  have hmA : A.a aG 0 = (N : ℤ) := hgp.hm
  have hW0 : Win W 0 := by
    unfold Win; have h2 : ((100 + 32 * 0 + 32 : ℕ) : ℤ) ≤ 2 ^ (W - 1) := by push_cast at hb' ⊢; omega
    exact_mod_cast h2
  let Q3 : ISt → Prop := fun A3 => A3.v mV0 = (v0 r : ℤ) ∧ A3.v mAcc = 0 ∧ A3.v mLim = N ∧
    A3.v mOne = 1 ∧ (∀ x : Fin NV, 16 ≤ x.val → A3.v x = A.v x) ∧ A3.a = A.a ∧ A3.e = A.e
  refine XR.seqs_cons0 (spi_wp_ok hW initB Q3 A2 ?_) (fun A3 hA3 => ?_)
  · simp only [initB, seqs, wpI, ISt.setv_v, Q3]
    refine ⟨by simp [mK], by simpa [mK] using hW0, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, fun x hx => ?_, ?_, ?_⟩
    · simp only [show ¬ mV0 = mOne by decide, show ¬ mV0 = mLim by decide, show ¬ mV0 = mK by decide,
        show ¬ mV0 = mAcc by decide, if_false, if_pos rfl, show ¬ mZ = mV0 by decide, a2Z, a2V]
      unfold v0; split_ifs <;> simp_all
    · simp [mAcc, mOne, mLim, mK]
    · simp only [show ¬ mLim = mOne by decide, if_false, if_pos rfl, ISt.setv, mK]
      simp [a2a', ← hmA, sM']
    · simp
    · simp only [ISt.setv, Function.update_apply]
      rw [if_neg (by rintro rfl; revert hx; decide), if_neg (by rintro rfl; revert hx; decide),
        if_neg (by rintro rfl; revert hx; decide), if_neg (by rintro rfl; revert hx; decide),
        if_neg (by rintro rfl; revert hx; decide), a2hi x hx]
    · simp [ISt.setv, a2a']
    · simp [ISt.setv, a2e']
  obtain ⟨a3V, a3acc, a3lim, a3one, a3hi, a3a, a3e⟩ := hA3
  have hgp3 : GpAt A3 G r := spm_gpat_of hgp (fun t _ => by rw [a3a]) (fun s _ => by rw [a3a])
    (a3hi gN (by decide)) (a3hi gR (by decide))
  have hNle : (N : ℤ) ≤ 2 ^ (W - 1) := by push_cast at hb' ⊢; omega
  refine XR.seqs_cons (spi_hfor' (O := O) hW mI mC mLim mOne (by decide) (by decide) (by decide)
    (by decide) (by decide) initBody N hNle 300 (InitInv A3 G r) A3 a3lim a3one ?_ ?_
    (fun k hk tr B hI hi hc ho => spm_body_step hW A3 G r hG hgp3 hb' k hk tr B hI hi hc ho))
    (fun tr4 A4 hA4 => ?_)
  · intro k tr B w hI
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
    refine ⟨⟨h1, ?_, ?_, ?_, fun x hx => ?_, h6, h7⟩, ⟨h1, ?_, ?_, ?_, fun x hx => ?_, h6, h7⟩⟩ <;>
      simp only [ISt.setv_v]
    all_goals first
      | (rw [if_neg (by decide)]; assumption)
      | (rw [if_neg (by rintro rfl; revert hx; decide)]; exact h5 x hx)
  · exact ⟨rfl, by rw [a3acc]; simp, a3V, a3lim, fun x _ => rfl, rfl, rfl⟩
  obtain ⟨rfl, a4acc, a4V, a4lim, a4hi, a4a, a4e⟩ := hA4
  have a4fp : A4.v gFP = A.v gFP := by rw [a4hi gFP (by decide), a3hi gFP (by decide)]
  refine XR.seqs_cons0 (spi_wp_ok hW initC _ A4 ?_) (fun A5 h5 => XR.skip' h5)
  simp only [initC, seqs, wpI]
  refine ⟨by rw [ISt.setv_v, if_neg (by decide), a4fp]; exact hfp0,
    by rw [ISt.setv_v, if_neg (by decide), a4fp, ← hfpA]; push_cast at hb ⊢; omega, ?_⟩
  have a4fp' : A4.v 56 = A.v 56 := a4fp
  have a4acc' : A4.v 4 = ((∑ j ∈ Finset.range N, fI G r j : ℕ) : ℤ) := a4acc
  have a4V' : A4.v 5 = (v0 r : ℤ) := a4V
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ISt.setv, ISt.sete, a4a, a3a]
  · simp only [ISt.setv, ISt.sete, a4e, a3e, gFP, gBV, gBP, gBL, mOne, mV0, mAcc]
    simp [a4fp', a4V', fpOf]; rfl
  · simp only [ISt.setv, ISt.sete, gFP, gBV, gBP, gBL, mOne, mV0, mAcc]
    simp [Function.update_apply, a4fp']
  · simp only [ISt.setv, ISt.sete, gFP, gBV, gBP, gBL, mOne, mV0, mAcc]
    simp [Function.update_apply, a4acc', spm_icut_eq, hN_def]
  · simp only [ISt.setv, ISt.sete, gFP, gBV, gBP, gBL, mOne, mV0, mAcc]
    simp [Function.update_apply, a4fp']
  · simp only [ISt.setv, ISt.sete, gFP, gBV, gBP, gBL, mOne, mV0, mAcc]
    simp [Function.update_apply]
  · intro x hx h1 h2 h3 h4
    simp only [ISt.setv, ISt.sete, Function.update_apply]
    rw [if_neg h1, if_neg (by rintro rfl; revert hx; decide), if_neg h4, if_neg h3,
      if_neg h2, a4hi x (by omega), a3hi x (by omega)]

end ChenCapacityTerminals.Exact.SP.SPM


end


