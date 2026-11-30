-- Prove2me | Definitions.hex_bf.hex_f2.Def_CCT_TM_MAINB
-- name    : CCT_TM_MAINB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:54.510346+00:00
-- url     : https://prove2.me/theorems/bff2a70b-713a-4ebc-8468-919d22688f3c
-- title:
--   Terminal machine: numeric room and output loop
-- statement:
--   Numeric side conditions of the terminal machine derived from a polynomial value bound, and verification of the output loop writing the terminal indicator after the input words.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_12.hex_a9.Def_CCT_TM_MAINA

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem tm_capsum (xs : List IntegerArc) :
    ∑ j ∈ Finset.range xs.length, (xs[j]!).capacity = (xs.map (fun e => e.capacity)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.map_cons, List.sum_cons, ← ih]
    simp [add_comm]

theorem tm_capSum_eq (G : IntegerInput) :
    ∑ j ∈ Finset.range G.arcs.length, aCp G j = (G.arcs.map (fun e => e.capacity)).sum := by
  unfold aCp; exact tm_capsum G.arcs

open Classical in

def FinalSpecX (fin : HS) : Prop :=
  ∀ (K n m d LN LD r : ℕ) (T H Cp : ℕ → ℕ) (A : ISt) (p p' : ℕ → ℕ) (NR : ℕ),
    ArcsIn A n m d LN LD T H Cp → RoundRoom K n m d LN LD Cp →
    Room K (2 * m + n * (∑ j ∈ Finset.range m, Cp j + 1) + 4) → d ≤ n → 1 ≤ d → 2 ≤ n →
    A.v vR = r → r < n →
    RepMap n p → RepMap n p' → MergeMap n m T H Cp (thrOf LN LD d) p p' →
    (∀ v < n, A.a aPO v = p v) → (∀ v < n, A.a aPart v = p' v) →
    A.v vNR = NR → NR ≤ m →
    RecordsOK n m T H Cp p NR (fun i => (A.a aRU i).toNat) (fun i => (A.a aRC i).toNat)
      (fun i => (A.a aRW i).toNat) → (∀ i < NR, 0 ≤ A.a aRU i ∧ 0 ≤ A.a aRC i ∧ 0 ≤ A.a aRW i) →
    (∀ x < n, p' x = x → (A.a aFlag x = 0 ∨ A.a aFlag x = 1) ∧
      (A.a aFlag x = 0 ↔ SourceAt n m T H Cp (thrOf LN LD d) p x)) →
    IRuns K fin A (10000 * (n + m + 1) * (Nat.size (n + m) + 1))
      (fun B => Fr (scratchV 40) (roundArrs.filter (fun t => t ≠ aPart ∧ t ≠ aPO)) A B ∧
        (∀ v < n, ¬ (p' v = v) → B.a aGP v = A.a aGP v) ∧
        ∃ (tl : ℕ → List ℕ) (gl : List ℕ),
          let thr := thrOf LN LD d
          let U : List ℕ := (List.range n).filter (fun x => UnchSrc n m T H Cp thr p p' r x)
          (∀ x ∈ U, SortedTl n m T H Cp p x (tl x)) ∧
          Greedy (Finset.range n) (U.flatMap (fun x => fullGroups d (tl x))) gl ∧
          (∀ q < n, p' q = q →
            (SourceAt n m T H Cp thr p q → B.a aGP q = n) ∧
            (¬ SourceAt n m T H Cp thr p q → ∃ u < n, B.a aGP q = u ∧ ∃ a c, IsRep n p a ∧
              IsRep n p c ∧ p u = a ∧ p' a ≠ q ∧ p' c = q ∧ thr (wsum m T H Cp p u c))) ∧
          ∀ v < n, B.a aPr v =
            if (v ∈ newSrc n m T H Cp thr p ∧ p' r ≠ v) ∨ (v ∈ gl ∧ v ≠ r) then 1 else 0)

structure RoomFacts (K n m r d t LN LD S Bm : ℕ) : Prop where
  round1 : Room K (8 * (n + m) + 16)
  round2 : LN + 4 * d * LD * S + (n + 1) * (S + 1) + 8 * (n + m) + 16 ≤ K
  loop : d + 1 + n * d + n + 10 ≤ K
  tree1 : Room K (4 * n + 8)
  tree2 : 4 * Bm + 8 ≤ K
  tree3 : 4 * t + 8 ≤ K
  out : 7 + 3 * m + n + n + r + 300 + 32 * n ≤ K
  sort : Room K (2 * m + n * (S + 1) + 4)

set_option maxHeartbeats 4000000 in
theorem tm_room_facts (K : ℕ) (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ)
    (h : MainRoom K G r d L b t) :
    RoomFacts K G.n G.arcs.length r d t L.num.toNat L.den
      (∑ j ∈ Finset.range G.arcs.length, aCp G j) (∑ v ∈ Finset.range G.n, b v) := by
  unfold MainRoom at h
  rw [tm_capSum_eq]
  set Q := mainQ G r d L b t with hQ
  set S := (G.arcs.map (fun e => e.capacity)).sum
  set Bm := ∑ v ∈ Finset.range G.n, b v
  have hLN : L.num.toNat ≤ L.num.natAbs := by omega
  have hq : G.n + G.arcs.length + r + d + t + L.num.natAbs + L.den + S + Bm + 1 = Q := by
    rw [hQ]; rfl
  have q1 : 1 ≤ Q := by omega
  have q2 : Q ≤ Q ^ 2 := by nlinarith
  have q3 : Q ^ 2 ≤ Q ^ 3 := by nlinarith
  have hd : d ≤ Q := by omega
  have hLD : L.den ≤ Q := by omega
  have hS : S ≤ Q := by omega
  have hn : G.n ≤ Q := by omega
  have hdLD : d * L.den ≤ Q ^ 2 := by nlinarith
  have hdLDS : d * L.den * S ≤ Q ^ 3 := by nlinarith
  have hnS : (G.n + 1) * (S + 1) ≤ 4 * Q ^ 2 := by nlinarith
  have hnd : G.n * d ≤ Q ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Room at * <;> nlinarith

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem pre_small_vars : ∀ y ∈ ([2, 3, 4, 5, 6] : List (Fin NV)), y.val < 8 := by decide

theorem pre_small_vars' : ∀ y ∈ ([2, 3, 6] : List (Fin NV)), y.val < 8 := by decide

theorem pre_scratch8 (y : Fin NV) (h : y ∈ scratchV 8) : y.val < 8 := by
  simp only [scratchV, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

theorem pre_arc_lt (G : IntegerInput) (hV : G.Valid) (j : ℕ) (hj : j < G.arcs.length) :
    aTl G j < G.n ∧ aHd G j < G.n := by
  have hm : G.arcs[j]! ∈ G.arcs := by rw [getElem!_pos G.arcs j hj]; exact List.getElem_mem hj
  exact hV.2 _ hm

set_option maxHeartbeats 4000000 in
theorem pre_ok (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS) (hcsr : CSRSpec csr) :
    PreOK csr := by
  intro K G r d L b t hP hR
  obtain ⟨hV, _, hd1, hdn, hL, _, _⟩ := hP
  have hnum : 0 < L.num := Rat.num_pos.mpr hL
  set n := G.n with hn_def
  set m := G.arcs.length with hm_def
  set LN := L.num.toNat with hLN_def
  set LD := L.den with hLD_def
  set A0 := I0 (terminalWords G r d L b t) with hA0
  set Q := mainQ G r d L b t with hQ_def
  have hQn : n ≤ Q := by simp only [hQ_def, mainQ]; omega
  have hQm : m ≤ Q := by simp only [hQ_def, mainQ]; omega
  have hQr : r ≤ Q := by simp only [hQ_def, mainQ]; omega
  have hQd : d ≤ Q := by simp only [hQ_def, mainQ]; omega
  have hQt : t ≤ Q := by simp only [hQ_def, mainQ]; omega
  have hQLN : LN ≤ Q := by simp only [hQ_def, mainQ, hLN_def]; omega
  have hQLD : LD ≤ Q := by simp only [hQ_def, mainQ, hLD_def]; omega
  have hQ1 : 1 ≤ Q := by simp only [hQ_def, mainQ]; omega
  have hQK : 1000 * Q ^ 3 ≤ K := hR
  have hQ2 : Q ≤ Q * Q := Nat.le_mul_self Q
  have hQ3 : Q * Q ≤ Q ^ 3 := by
    rw [pow_succ, pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hdl : d * LD ≤ Q * Q := Nat.mul_le_mul hQd hQLD
  have hK1 : n + m + r + 4 * d + t + LN + LD + 4 * d * LD + 3 * m + n + 16 ≤ K := by nlinarith
  have hK2 : 3 * m + 300 + 32 * m ≤ K := by nlinarith
  have hK3 : 3 * m + n + 300 + 32 * n ≤ K := by nlinarith
  have hK4 : Room K (m + n + 2) := by unfold Room; nlinarith
  have hK5 : 300 + 32 * n ≤ K := by nlinarith
  have hK6 : (1 : ℤ) ≤ K := by exact_mod_cast (show 1 ≤ K by nlinarith)

  have hw := terminalWords_hdr G r d L b t
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := hw
  have hA0e : ∀ k, A0.e k = (terminalWords G r d L b t).getD k 0 := fun _ => rfl
  have hIn : HdrIn A0 n m r d t LN LD := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hA0e, w0]
    · rw [hA0e, w1]
    · rw [hA0e, w2]
    · rw [hA0e, w3]
    · rw [hA0e, w4]
    · rw [hA0e, w5, hLN_def, Int.toNat_of_nonneg hnum.le]
    · rw [hA0e, w6]
  have hcC : cC 0 + (cC (-1) + 0) ≤ 100 := by rw [cC_0, cC_m1]; norm_num
  refine IRuns.mono (c := 200 + ((m * (150 + 7) + 10) + ((n * (100 + 7) + 10) + (500 * (m + n + 1) +
    ((n * (100 + 7) + 10) + (cC 0 + (cC (-1) + 0))))))) ?_ (by unfold preCost; omega) (fun B h => h)
  unfold tmPre
  refine IRuns.seqs_cons (tm_header_runs A0 n m r d t LN LD hIn hK1) ?_
  rintro B1 ⟨ho, ha1, he1, hv1⟩
  refine IRuns.seqs_cons (tm_copy_arcs_runs B1 m ho.vm ho.vone hK2) ?_
  rintro B2 ⟨he2, hv2, ha2, hj2⟩
  have k21 : ∀ x : Fin NV, 8 ≤ x.val → B2.v x = B1.v x := fun x hx =>
    hv2 x (fun h => absurd (pre_small_vars x h) (by omega))
  have hB2n : B2.v vN = n := by rw [k21 vN (by decide)]; exact ho.vn
  have hB2m : B2.v vM = m := by rw [k21 vM (by decide)]; exact ho.vm
  have hB2o : B2.v vONE = 1 := by rw [k21 vONE (by decide)]; exact ho.vone
  refine IRuns.seqs_cons (tm_copy_mass_runs B2 n m hB2n hB2m hB2o hK3) ?_
  rintro B3 ⟨he3, hv3, ha3, hj3⟩
  have k32 : ∀ x : Fin NV, 8 ≤ x.val → B3.v x = B2.v x := fun x hx =>
    hv3 x (fun h => absurd (pre_small_vars x h) (by omega))
  have hB3aT : B3.a aT = B2.a aT ∧ B3.a aH = B2.a aH ∧ B3.a aC = B2.a aC := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [ha3 _ (by decide)]
  have hkey : ∀ i < m, B3.a aT i = (aTl G i : ℤ) ∧ aTl G i < n := by
    intro i hi
    refine ⟨?_, (pre_arc_lt G hV i hi).1⟩
    rw [hB3aT.1, (hj2 i hi).1, he1, hA0e]
    exact (terminalWords_arc G r d L b t i hi).1
  have hB3n : B3.v vN = n := by rw [k32 vN (by decide)]; exact hB2n
  have hB3m : B3.v vM = m := by rw [k32 vM (by decide)]; exact hB2m
  have hB3o : B3.v vONE = 1 := by rw [k32 vONE (by decide)]; exact hB2o
  refine IRuns.seqs_cons (hcsr K aT aOS aOA aTmp vM vN (by decide) (by decide) (by decide) B3 m n (aTl G)
    hB3m hB3n hB3o hkey hK4) ?_
  rintro B4 ⟨⟨hv4, ha4, he4⟩, hst4, hord4⟩
  have k43 : ∀ x : Fin NV, 8 ≤ x.val → B4.v x = B3.v x := fun x hx =>
    hv4 x (fun h => absurd (pre_scratch8 x h) (by omega))
  have hB4n : B4.v vN = n := by rw [k43 vN (by decide)]; exact hB3n
  have hB4o : B4.v vONE = 1 := by rw [k43 vONE (by decide)]; exact hB3o
  refine IRuns.seqs_cons (tm_init_parts_runs B4 n hB4n hB4o hK5) ?_
  rintro B5 ⟨he5, hv5, ha5, hj5⟩
  have k54 : ∀ x : Fin NV, 8 ≤ x.val → B5.v x = B4.v x := fun x hx =>
    hv5 x (fun h => absurd (pre_small_vars' x h) (by omega))
  refine IRuns.seqs_cons (IRuns.setc vRC 0 B5 (by simp)) ?_
  rintro B6 rfl
  refine IRuns.seqs_cons (IRuns.setc vGO (-1) _ (by simpa using hK6)) ?_
  rintro B7 rfl
  refine (IRuns.seqs_nil _).mono (le_refl _) ?_
  rintro B rfl

  have kv : ∀ x : Fin NV, 8 ≤ x.val → x ≠ vRC → x ≠ vGO →
      ((B5.setv vRC 0).setv vGO (-1)).v x = B1.v x := by
    intro x hx h1 h2
    simp only [ISt.setv_v, if_neg h1, if_neg h2]
    rw [k54 x hx, k43 x hx, k32 x hx, k21 x hx]

  have ka : ∀ s : Fin NA, s ∉ [aPart, aCard, aGP] → s ∉ [aOS, aOA, aTmp] →
      ((B5.setv vRC 0).setv vGO (-1)).a s = B3.a s := by
    intro s h1 h2
    simp only [ISt.setv_a]
    rw [ha5 s h1, ha4 s h2]
  have hBe : ((B5.setv vRC 0).setv vGO (-1)).e = A0.e := by
    simp only [ISt.setv_e]; rw [he5, he4, he3, he2, he1]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, hBe, ?_, ?_, ?_⟩
  · rw [kv vN (by decide) (by decide) (by decide)]; exact ho.vn
  · rw [kv vM (by decide) (by decide) (by decide)]; exact ho.vm
  · rw [kv vD (by decide) (by decide) (by decide)]; exact ho.vd
  · rw [kv vTH (by decide) (by decide) (by decide)]; exact ho.vth
  · rw [kv vLN (by decide) (by decide) (by decide)]; exact ho.vln
  · rw [kv vONE (by decide) (by decide) (by decide)]; exact ho.vone
  · rw [kv vNP1 (by decide) (by decide) (by decide)]; exact ho.vnp1
  · intro j hj
    obtain ⟨a1, a2, a3⟩ := terminalWords_arc G r d L b t j hj
    obtain ⟨c1, c2, c3⟩ := hj2 j hj
    obtain ⟨l1, l2⟩ := pre_arc_lt G hV j hj
    refine ⟨?_, ?_, ?_, l1, l2⟩
    · rw [ka aT (by decide) (by decide), hB3aT.1, c1, he1, hA0e]; exact a1
    · rw [ka aH (by decide) (by decide), hB3aT.2.1, c2, he1, hA0e]; exact a2
    · rw [ka aC (by decide) (by decide), hB3aT.2.2, c3, he1, hA0e]; exact a3
  · have hOS : ((B5.setv vRC 0).setv vGO (-1)).a aOS = B4.a aOS := by
      simp only [ISt.setv_a]; rw [ha5 aOS (by decide)]
    have hOA : ((B5.setv vRC 0).setv vGO (-1)).a aOA = B4.a aOA := by
      simp only [ISt.setv_a]; rw [ha5 aOA (by decide)]
    rw [hOS, hOA]
    exact ⟨hst4, hord4⟩
  · rw [kv vR (by decide) (by decide) (by decide)]; exact ho.vr
  · rw [kv vT (by decide) (by decide) (by decide)]; exact ho.vt
  · rw [kv vL (by decide) (by decide) (by decide)]; exact ho.vl
  · intro v hv
    rw [ka aB (by decide) (by decide), hj3 v hv, he2, he1, hA0e]
    exact terminalWords_mass G r d L b t v hv
  · simp [ISt.setv_v]; decide
  · simp [ISt.setv_v]
  · intro v hv
    simp only [ISt.setv_a]
    exact_mod_cast hj5 v hv

end ChenCapacityTerminals.Exact.HV

end


