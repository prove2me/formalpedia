-- Prove2me | Definitions.hex_9f.hex_fd.Def_CCT_SP_U2
-- name    : CCT_SP_U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:39:35.113044+00:00
-- url     : https://prove2.me/theorems/9ffd8ef4-c149-5a26-873c-56058657b345
-- title:
--   Schedule-and-packing word program, support unit 2
-- statement:
--   Support unit 2 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `Wrap3`, `RevLemmas`, `Wrap4`, `Wrap5`, `Wrap6`, `Wrap7` and others: abstract schedule definitions, interface propositions, the integer-view Hoare logic, phase programs (preprocessing, black-box terminal call, probes, conditioning test, batch levels, joint-query blocks, final output) and their correctness, resource and word-size proofs.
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


