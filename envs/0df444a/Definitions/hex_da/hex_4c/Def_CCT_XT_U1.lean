-- Prove2me | Definitions.hex_da.hex_4c.Def_CCT_XT_U1
-- name    : CCT_XT_U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:20:26.824709+00:00
-- url     : https://prove2.me/theorems/da4c3afb-7e88-4207-8220-45a6943dd5d3
-- title:
--   Batching program: leaf calls and initialisation
-- statement:
--   Verified subprograms of the bisection recursion: the leaf fixed-pair call with computation of the cut value of the returned shore, output of the terminal value when it is below $U$ and update of the best shore, and the initialisation copying the input network into the root node.
--
--   **Formalization Note** Support unit for the verified batching program (`conditioned_batching`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, Theorem 3.2 (conditioned terminal batching) and its proof; verified exact-program implementation.

import Definitions.hex_80.hex_d5.Def_CCT_XT_U0

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

structure LeafMid (p rb : ℕ) (nd : Node) (S : Finset ℕ) (W : XSt) : Prop where
  vp : W.v 4 = p
  vrb : W.v 2 = rb
  vone : W.v 0 = 1
  vm : W.v 45 = nd.arcs.length
  arc : ∀ i, i < nd.arcs.length →
    W.e (p + 4 + 3 * i) = ((nd.arcs.getD i default).tail : ℤ) ∧
    W.e (p + 5 + 3 * i) = ((nd.arcs.getD i default).head : ℤ) ∧
    W.f (p + 6 + 3 * i) = (nd.arcs.getD i default).capacity
  ind : ∀ x, x < nd.k → W.e (rb + x) = if x ∈ S then 1 else 0
  wf : ∀ e ∈ nd.arcs, e.tail < nd.k ∧ e.head < nd.k

def LeafInv (nd : Node) (S : Finset ℕ) (W : XSt) (k : ℕ) (B : XSt) : Prop :=
  B.e = W.e ∧ B.f = W.f ∧ B.a = W.a ∧ (∀ z : Fin NV, z.val < 50 → B.v z = W.v z) ∧
  (∀ z : Fin NC, z.val ≠ 10 → z.val ≠ 11 → B.c z = W.c z) ∧ B.c 10 = cutL (nd.arcs.take k) S

theorem leafInv_step {nd : Node} {S : Finset ℕ} {W B B' : XSt} {k : ℕ} (hI : LeafInv nd S W k B)
    (he : B'.e = B.e) (hf : B'.f = B.f) (ha : B'.a = B.a)
    (hv : ∀ z : Fin NV, z.val < 50 → B'.v z = B.v z)
    (hc : ∀ z : Fin NC, z.val ≠ 10 → z.val ≠ 11 → B'.c z = B.c z)
    (h10 : B'.c 10 = cutL (nd.arcs.take (k + 1)) S) : LeafInv nd S W (k + 1) B' := by
  obtain ⟨e1, e2, e3, e4, e5, _⟩ := hI
  exact ⟨he.trans e1, hf.trans e2, ha.trans e3, fun z hz => (hv z hz).trans (e4 z hz),
    fun z h1 h2 => (hc z h1 h2).trans (e5 z h1 h2), h10⟩

theorem wcost_leafBody : wcost leafBody ≤ 60 := by decide

set_option maxHeartbeats 8000000 in
theorem leafBody_runs {K : ℕ} {O : ExactQuery → ExactAnswer} (p rb : ℕ) (nd : Node)
    (S : Finset ℕ) (W : XSt) (hW : LeafMid p rb nd S W)
    (hK : p + rb + 4 * nd.arcs.length + nd.k + 100 ≤ K)
    (k : ℕ) (hk : k < nd.arcs.length) (B : XSt) (hI : LeafInv nd S W k B)
    (hi : B.v 50 = k) (hc : B.v 51 = (k : ℤ) - nd.arcs.length) (ho : B.v 0 = 1) :
    XRuns K O leafBody B 60 0 (fun B' => LeafInv nd S W (k + 1) B' ∧ B'.v 50 = k ∧
      B'.v 51 = (k : ℤ) - nd.arcs.length ∧ B'.v 0 = 1) := by
  refine (wp_ok (K := K) (O := O) leafBody _ B ?_).mono wcost_leafBody le_rfl (fun _ h => h)
  have hI' := hI
  obtain ⟨hBe, hBf, hBa, hBv, hBc, h10⟩ := hI
  have hp : B.v 4 = p := by rw [hBv 4 (by decide)]; exact hW.vp
  have hrb : B.v 2 = rb := by rw [hBv 2 (by decide)]; exact hW.vrb
  obtain ⟨e1, e2, e3⟩ := hW.arc k hk
  have hmem : nd.arcs.getD k default ∈ nd.arcs := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  obtain ⟨htk, hhk⟩ := hW.wf _ hmem
  set tl := (nd.arcs.getD k default).tail with htl
  set hd := (nd.arcs.getD k default).head with hhd
  set cp := (nd.arcs.getD k default).capacity with hcp
  have b1 : ((p : ℤ) + 3 * (k : ℤ) + 4).toNat = p + 4 + 3 * k := by omega
  have b2 : ((p : ℤ) + 3 * (k : ℤ) + 4 + 1).toNat = p + 5 + 3 * k := by omega
  have b3 : ((p : ℤ) + 3 * (k : ℤ) + 4 + 1 + 1).toNat = p + 6 + 3 * k := by omega
  have b4 : ((rb : ℤ) + (tl : ℤ)).toNat = rb + tl := by omega
  have b5 : ((rb : ℤ) + (hd : ℤ)).toNat = rb + hd := by omega
  have it := hW.ind tl htk
  have ih := hW.ind hd hhk
  have hs : cutL (nd.arcs.take (k + 1)) S = cutL (nd.arcs.take k) S +
      (if hd ∈ S ∧ tl ∉ S then cp else 0) := cutL_take_succ _ _ _ hk
  simp (config := {decide := true}) only [leafBody, seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
    XSt.setv_f, XSt.setv_c, XSt.setc_v, XSt.setc_a, XSt.setc_e, XSt.setc_f, XSt.setc_c,
    if_true, if_false, hp, hrb, hi, ho, hBe, hBf, b1, b2, b3, b4, b5, e1, e2, e3]
  rw [it, ih]
  have fin : ∀ B' : XSt, B'.e = B.e → B'.f = B.f → B'.a = B.a →
      (∀ z : Fin NV, z ≠ 52 → z ≠ 53 → z ≠ 54 → z ≠ 55 → B'.v z = B.v z) →
      (∀ z : Fin NC, z ≠ 10 → z ≠ 11 → B'.c z = B.c z) →
      B'.c 10 = cutL (nd.arcs.take (k + 1)) S →
      LeafInv nd S W (k + 1) B' ∧ True ∧ B'.v 51 = ↑k - ↑nd.arcs.length ∧ True := by
    intro B' h1 h2 h3 h4 h5 h6
    refine ⟨leafInv_step hI' h1 h2 h3 (fun z hz => h4 z ?_ ?_ ?_ ?_)
      (fun z hz1 hz2 => h5 z ?_ ?_) h6, trivial, ?_, trivial⟩
    all_goals try (intro h; subst h; revert hz; decide)
    · intro h; subst h; exact hz1 rfl
    · intro h; subst h; exact hz2 rfl
    · rw [h4 51 (by decide) (by decide) (by decide) (by decide)]; exact hc
  by_cases hT : tl ∈ S <;> by_cases hH : hd ∈ S <;> simp only [hT, hH, if_true, if_false] at hs ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try (first | omega | (rw [abs_le]; constructor <;> omega))) <;>
    intro hneg <;>
    (apply fin <;> [rfl; rfl; rfl; skip; skip; skip]) <;>
    (try (intro z h1 h2 h3 h4; simp [h1, h2, h3, h4])) <;>
    (try (intro z h1 h2; simp [h1, h2])) <;>
    simp [hs, h10]

theorem leafLoop_runs {K : ℕ} {O : ExactQuery → ExactAnswer} (p rb : ℕ) (nd : Node)
    (S : Finset ℕ) (W : XSt) (hW : LeafMid p rb nd S W)
    (hK : p + rb + 4 * nd.arcs.length + nd.k + 100 ≤ K) (B : XSt) (hI : LeafInv nd S W 0 B) :
    XRuns K O (xfor 50 51 45 0 leafBody) B (nd.arcs.length * 67 + 10) 0
      (LeafInv nd S W nd.arcs.length) := by
  have hm : B.v 45 = nd.arcs.length := by rw [hI.2.2.2.1 45 (by decide)]; exact hW.vm
  have ho : B.v 0 = 1 := by rw [hI.2.2.2.1 0 (by decide)]; exact hW.vone
  have := xfor_runs_le (K := K) (O := O) 50 51 45 0 (by decide) (by decide) (by decide) leafBody
    nd.arcs.length 60 0 (LeafInv nd S W) B hm ho (by decide) (by decide) (by omega) ?_ hI
    (fun k hk B' hI' hi hc ho' => leafBody_runs p rb nd S W hW hK k hk B' hI' hi hc ho')
  · simpa using this
  · intro k B' w ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨h1, h2, h3, fun z hz => ?_, h5, h6⟩, ⟨h1, h2, h3, fun z hz => ?_, h5, h6⟩⟩
    · have : z ≠ 50 := by intro h; subst h; revert hz; decide
      simp only [XSt.setv_v, if_neg this]; exact h4 z hz
    · have : z ≠ 51 := by intro h; subst h; revert hz; decide
      simp only [XSt.setv_v, if_neg this]; exact h4 z hz

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def LeafDPost (B : XSt) (rb k m j ph : ℕ) (L : ℝ) (B' : XSt) : Prop :=
  B'.v 2 = (rb + k + m + 1 : ℕ) ∧
  (∀ n, n ≠ ph → B'.e n = B.e n) ∧ (∀ n, n ≠ ph → B'.f n = B.f n) ∧
  (if L < B.c 0 then B'.e ph = 1 ∧ B'.f ph = L else B'.e ph = B.e ph ∧ B'.f ph = B.f ph) ∧
  (if L < B.c 0 ∧ (B.v 5 = 0 ∨ L < B.c 1) then
      B'.v 5 = 1 ∧ B'.c 1 = L ∧ B'.v 6 = rb ∧ B'.v 7 = k ∧ B'.v 8 = (j + 1 : ℕ)
    else B'.v 5 = B.v 5 ∧ B'.c 1 = B.c 1 ∧ B'.v 6 = B.v 6 ∧ B'.v 7 = B.v 7 ∧ B'.v 8 = B.v 8) ∧
  B'.a = B.a ∧
  (∀ z : Fin NV, z.val < 16 → z ≠ 2 → z ≠ 5 → z ≠ 6 → z ≠ 7 → z ≠ 8 → B'.v z = B.v z) ∧
  B'.c 0 = B.c 0

set_option maxHeartbeats 8000000 in
theorem leafD_runs {K : ℕ} {O : ExactQuery → ExactAnswer} (B : XSt) (p rb k m j t ph : ℕ) (L : ℝ)
    (h48 : B.v 48 = j) (h49 : B.v 49 = t) (h0 : B.v 0 = 1) (h4 : B.v 4 = p) (h2 : B.v 2 = rb)
    (h45 : B.v 45 = m) (h5 : B.v 5 = 0 ∨ B.v 5 = 1) (hph : B.e (j + 1 + t) = ph)
    (hk : B.e p = k) (hL : B.c 10 = L) (hpne : p ≠ ph) (hK : rb + k + m + j + t + ph + 100 ≤ K) :
    XRuns K O leafD B (wcost leafD) 0 (LeafDPost B rb k m j ph L) := by
  apply wp_ok
  have a1 : ((j : ℤ) + 1 + (t : ℤ)).toNat = j + 1 + t := by omega
  have a2 : ((ph : ℤ)).toNat = ph := by omega
  have a3 : ((p : ℤ)).toNat = p := by omega
  simp (config := {decide := true}) only [leafD, leafUpd, seqs, wp, XSt.setv_v, XSt.setv_a,
    XSt.setv_e, XSt.setv_f, XSt.setv_c, XSt.setc_v, XSt.setc_a, XSt.setc_e, XSt.setc_f, XSt.setc_c,
    XSt.sete_v, XSt.sete_a, XSt.sete_f, XSt.sete_c, XSt.setf_v, XSt.setf_a, XSt.setf_e, XSt.setf_c,
    if_true, if_false, h48, h49, h0, h4, h2, h45, a1, hph, a2, a3, hk, hL, sub_neg, XSt.sete_e,
    XSt.setf_f, hpne, sub_self, add_zero]
  rcases h5 with h5 | h5 <;> by_cases hLU : L < B.c 0 <;> by_cases hLB : L < B.c 1 <;>
    simp only [h5, hLU, hLB, true_implies, false_implies, not_true, not_false_eq_true, and_true,
      true_and, Int.reduceSub, Int.reduceLT, IsEmpty.forall_iff] <;>
    repeat' (first | (apply And.intro) | intro _)
  all_goals try (first | omega | (rw [abs_le]; constructor <;> omega))
  all_goals try simp (config := {decide := true}) only [XSt.setv_v, XSt.setv_a,
    XSt.setv_e, XSt.setv_f, XSt.setv_c, XSt.setc_v, XSt.setc_a, XSt.setc_e, XSt.setc_f, XSt.setc_c,
    XSt.sete_v, XSt.sete_a, XSt.sete_f, XSt.sete_c, XSt.setf_v, XSt.setf_a, XSt.setf_e, XSt.setf_c,
    XSt.sete_e, XSt.setf_f, if_true, if_false, hLU, hLB, h5, true_and, and_true, true_or, or_true,
    false_or, or_false, and_false, false_and, hpne]
  all_goals try (push_cast; ring_nf; done)
  all_goals try (split_ifs <;> (try subst_vars) <;> first | rfl | (simp_all; done) | omega)
  all_goals (rename_i z hz h2 h5 h6 h7 h8
             have : z ≠ 46 ∧ z ≠ 47 ∧ z ≠ 52 := by
               refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; revert hz; decide)
             simp [h2, h5, h6, h7, h8, this.1, this.2.1, this.2.2])

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

theorem wcost_leafA : wcost leafA = 31 := by decide
theorem wcost_leafD : wcost leafD = 36 := by decide

set_option maxHeartbeats 4000000 in
theorem leaf_ok : LeafSpec leafProg := by
  intro K O A p nd N M NJ t rb hnd hwf hJ hval hp hfp hrb hone hN h2N hBF hroom
  obtain ⟨hrtk, harcs, hnodup, hJk, hphl, hphN, hkN, hmM, hJN⟩ := hwf
  have htJ : t ∈ nd.J := by rw [hJ]; simp
  obtain ⟨htk, htrt⟩ := hJk t htJ
  have hpht : nd.ph t < N := hphN _ (by
    unfold Node.ph; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  have hJl : nd.J.length = 1 := by rw [hJ]; rfl
  have hns : nodeSize nd = 5 + 3 * nd.arcs.length + 1 + nd.k := by unfold nodeSize; rw [hJl]
  unfold Room at hroom
  have hphp : nd.ph t < p := by omega
  have hKA : p + 5 + 3 * nd.arcs.length + 100 ≤ K := by omega
  unfold leafProg
  refine (XRuns.seqs_cons (c2 := (4 + 4 * nd.arcs.length + 2 * nd.k) +
      (1 + ((nd.arcs.length * 67 + 10) + (wcost leafD + 0))))
    (V2 := (nd.k + nd.arcs.length) + (0 + (0 + (0 + 0))))
    (leafA_runs (K := K) (O := O) A p nd t hnd hJ hp hKA) (fun A1 hA1 => ?_)).mono
    (by rw [wcost_leafA, wcost_leafD]; omega) (by omega) (fun _ h => h)

  have hA1p : A1.v 4 = p := by rw [hA1.hv 4 (by decide)]; exact hp
  have hA1rb : A1.v 2 = rb := by rw [hA1.hv 2 (by decide)]; exact hfp
  have hnd1 : NodeAt A1 p nd := hnd.frame (fun n _ _ hn => hA1.he n hn) (fun n _ _ => by rw [hA1.hf])
  have hq : readX A1 (A1.v 4).toNat = leafQ nd t := by
    rw [hA1p, Int.toNat_natCast]; exact readX_leaf hnd1 hA1.ht
  have valid : (readX A1 (A1.v 4).toNat).Valid := by rw [hq]; exact hval
  have hfl := XRuns.flow (K := K) (O := O) 4 2 A1 (by rw [hA1p]; positivity)
    (by rw [hA1rb]; positivity) valid
  rw [hq, hA1rb, Int.toNat_natCast] at hfl
  set S := (O (leafQ nd t)).shore with hS
  set W := writeX A1 rb (leafQ nd t) (O (leafQ nd t)) with hWdef
  have hlq1 : (leafQ nd t).graph.arcs.length = nd.arcs.length := rfl
  have hlq2 : (leafQ nd t).graph.vertices.card = nd.k := by simp [leafQ, Node.net]
  have hlq3 : (leafQ nd t).graph.size = nd.k + nd.arcs.length := by
    unfold Network.size; rw [hlq1, hlq2]
  rw [hlq1, hlq2, hlq3] at hfl
  refine XRuns.seqs_cons hfl (fun W' hW' => ?_)
  subst hW'

  have hWe : ∀ n, n < rb → W.e n = A1.e n := by
    intro n hn; simp only [hWdef, writeX]; rw [if_neg (by omega)]
  have hWf : ∀ n, n < rb → W.f n = A1.f n := by
    intro n hn; simp only [hWdef, writeX]; rw [if_neg (by omega)]
  have hndW : NodeAt W p nd := hnd.frame
    (fun n _ h2 hn => by rw [hWe n (by omega)]; exact hA1.he n hn)
    (fun n _ h2 => by rw [hWf n (by omega), hA1.hf])
  have hWv : W.v = A1.v := rfl
  have hWc : W.c = A1.c := rfl
  have hWa : W.a = A1.a := rfl
  have hmid : LeafMid p rb nd S W := by
    refine ⟨?_, ?_, ?_, ?_, hndW.harc, ?_, fun e he => ⟨(harcs e he).1, (harcs e he).2.1⟩⟩
    · rw [hWv]; exact hA1p
    · rw [hWv]; exact hA1rb
    · rw [hWv, hA1.hv 0 (by decide)]; exact hone
    · rw [hWv]; exact hA1.v45
    · intro x hx
      simp only [hWdef, writeX, hlq2]
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
  have hK2 : p + rb + 4 * nd.arcs.length + nd.k + 100 ≤ K := by omega

  refine XRuns.seqs_cons (c1 := 1) (V1 := 0) (P1 := LeafInv nd S W 0)
    ((wp_ok (K := K) (O := O) (.rsub 10 10 10) _ W ?_)) (fun B0 hB0 => ?_)
  · simp only [wp]
    refine ⟨rfl, rfl, rfl, fun z _ => rfl, fun z h1 _ => ?_, ?_⟩
    · simp only [XSt.setc_c]; rw [if_neg (fun h => h1 (by rw [h]; rfl))]
    · simp [cutL]
  refine XRuns.seqs_cons (leafLoop_runs (K := K) (O := O) p rb nd S W hmid hK2 B0 hB0)
    (fun B hB => ?_)
  obtain ⟨hBe, hBf, hBa, hBv, hBc, hB10⟩ := hB
  rw [← leafCut_eq_cutL] at hB10
  have hph' : B.e (p + 5 + 3 * nd.arcs.length + 1 + t) = (nd.ph t : ℤ) := by
    rw [hBe]; have := hndW.hph t htk; unfold phBase jBase at this; rw [hJl] at this; exact this
  have hBv' : ∀ z : Fin NV, z.val < 44 → B.v z = A.v z := by
    intro z hz; rw [hBv z (by omega), hWv, hA1.hv z hz]
  refine (XRuns.seqs_cons (leafD_runs (K := K) (O := O) B p rb nd.k nd.arcs.length
    (p + 5 + 3 * nd.arcs.length) t (nd.ph t) (leafCut nd S)
    (by rw [hBv 48 (by decide), hWv]; exact hA1.v48) (by rw [hBv 49 (by decide), hWv]; exact hA1.v49)
    (by rw [hBv' 0 (by decide)]; exact hone) (by rw [hBv' 4 (by decide)]; exact hp)
    (by rw [hBv' 2 (by decide)]; exact hfp) (by rw [hBv 45 (by decide), hWv]; exact hA1.v45)
    (by rw [hBv' 5 (by decide)]; exact hBF) hph' (by rw [hBe]; exact hndW.hk) hB10 (by omega)
    (by omega)) (fun B' hB' => (XRuns.seqs_nil B').mono le_rfl le_rfl (fun _ h => h ▸ hB'))).mono
    le_rfl le_rfl (fun B' hB' => ?_)

  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hB'
  have hBc0 : B.c 0 = A.c 0 := by rw [hBc 0 (by decide) (by decide), hWc, hA1.hc]
  have hBc1 : B.c 1 = A.c 1 := by rw [hBc 1 (by decide) (by decide), hWc, hA1.hc]
  have hBeA : ∀ n, n < rb → n ≠ p + 3 → B.e n = A.e n := by
    intro n h1 h2; rw [hBe, hWe n h1, hA1.he n h2]
  have hBfA : ∀ n, n < rb → B.f n = A.f n := by
    intro n h1; rw [hBf, hWf n h1, hA1.hf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show B'.v 2 = _; rw [d1]; push_cast; ring
  · intro x hx
    rw [d2 _ (by omega), hBe]; exact hmid.ind x hx
  · intro n h1 h2 h3; rw [d2 n h3]; exact hBeA n h1 h2
  · intro n h1 h2; rw [d3 n h2]; exact hBfA n h1
  · show if leafCut nd S < A.c 0 then _ else _
    rw [hBc0] at d4
    rw [← hBeA _ (by omega) (by omega), ← hBfA _ (by omega)]
    exact d4
  · show if leafCut nd S < A.c 0 ∧ (A.v 5 = 0 ∨ leafCut nd S < A.c 1) then _ else _
    rw [hBc0, hBc1, hBv' 5 (by decide), hBv' 6 (by decide), hBv' 7 (by decide),
      hBv' 8 (by decide)] at d5
    have hph : (phBase p nd : ℤ) = ((p + 5 + 3 * nd.arcs.length + 1 : ℕ) : ℤ) := by
      unfold phBase jBase; rw [hJl]
    split_ifs at d5 ⊢ with hc
    · obtain ⟨e1, e2, e3, e4, e5⟩ := d5
      exact ⟨e1, e2, e3, e4, e5.trans hph.symm⟩
    · exact d5
  · rw [d6, hBa, hWa, hA1.ha]
  · intro z hz hzn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzn
    obtain ⟨n2, n5, n6, n7, n8⟩ := hzn
    rw [d7 z hz n2 n5 n6 n7 n8, hBv' z (by omega)]
  · show B'.c 0 = A.c 0; rw [d8, hBc0]

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

theorem xi_flat_len (l : List Arc) :
    (l.flatMap fun e => [(e.tail : ℤ), (e.head : ℤ), 0]).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]; ring

theorem xi_flat_getD (l : List Arc) (i d : ℕ) (hi : i < l.length) (hd : d < 3) :
    (l.flatMap fun e => [(e.tail : ℤ), (e.head : ℤ), 0]).getD (3 * i + d) 0 =
      [((l.getD i default).tail : ℤ), ((l.getD i default).head : ℤ), 0].getD d 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getD_append _ _ _ _ (by simp; omega)]
      simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      have : 3 * (i + 1) + d - [(a.tail : ℤ), (a.head : ℤ), 0].length = 3 * i + d := by simp; omega
      rw [this, ih i (by simp at hi; omega)]
      simp

theorem xi_flat1 (l : List ℕ) (j : ℕ) :
    (l.flatMap fun a => [((a : ℕ) : ℤ)]).getD j 0 = ((l.getD j 0 : ℕ) : ℤ) := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, ih, List.getD_cons_succ]

noncomputable def xiWords (G : Network) (J : Finset ℕ) (r : ℕ) : List ℤ :=
  let words : List ℤ :=
  [(G.vertices.card : ℤ), (G.arcs.length : ℤ), (r : ℤ), (J.card : ℤ)] ++
    (G.arcs.flatMap fun e => [(e.tail : ℤ), (e.head : ℤ), 0]) ++
    J.toList.map (fun v => (v : ℤ))
  words

theorem xi_e (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) (n : ℕ) :
    (X0 (batchingInput G r J U)).e n = (xiWords G J r).getD n 0 := by
  simp [X0, batchingInput, xiWords]

theorem xi_e0 (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) :
    (X0 (batchingInput G r J U)).e 0 = G.vertices.card := by
  rw [xi_e]; simp [xiWords]

theorem xi_e1 (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) :
    (X0 (batchingInput G r J U)).e 1 = G.arcs.length := by
  rw [xi_e]; simp [xiWords]

theorem xi_e2 (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) :
    (X0 (batchingInput G r J U)).e 2 = r := by
  rw [xi_e]; simp [xiWords]

theorem xi_e3 (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) :
    (X0 (batchingInput G r J U)).e 3 = J.card := by
  rw [xi_e]; simp [xiWords]

theorem xi_f0 (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) :
    (X0 (batchingInput G r J U)).f 0 = U := by
  simp [X0, batchingInput]

theorem xi_arc (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) (i : ℕ) (hi : i < G.arcs.length) :
    (X0 (batchingInput G r J U)).e (4 + 3 * i) = ((G.arcs.getD i default).tail : ℤ) ∧
    (X0 (batchingInput G r J U)).e (5 + 3 * i) = ((G.arcs.getD i default).head : ℤ) ∧
    (X0 (batchingInput G r J U)).f (6 + 3 * i) = (G.arcs.getD i default).capacity := by
  have hl := xi_flat_len G.arcs
  have key : ∀ d, d < 3 → (xiWords G J r).getD (4 + (3 * i + d)) 0 =
      [((G.arcs.getD i default).tail : ℤ), ((G.arcs.getD i default).head : ℤ), 0].getD d 0 := by
    intro d hd
    unfold xiWords
    rw [List.getD_append _ _ _ _ (by simp [hl]; omega)]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_cons, List.length_nil]
    rw [show 4 + (3 * i + d) - (0 + 1 + 1 + 1 + 1) = 3 * i + d by omega]
    exact xi_flat_getD G.arcs i d hi hd
  refine ⟨?_, ?_, ?_⟩
  · rw [xi_e, show 4 + 3 * i = 4 + (3 * i + 0) by omega, key 0 (by omega)]; simp
  · rw [xi_e, show 5 + 3 * i = 4 + (3 * i + 1) by omega, key 1 (by omega)]; simp
  · simp only [X0, batchingInput]
    have h1 : ((6 + 3 * i : ℕ) : ℤ) ≠ 0 := by omega
    have h2 : (((6 + 3 * i : ℕ) : ℤ) - 4).toNat / 3 = i := by omega
    rw [if_neg h1, if_pos (by omega), h2]
    simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]

theorem xi_J (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ) (j : ℕ) :
    (X0 (batchingInput G r J U)).e (4 + 3 * G.arcs.length + j) = (J.toList.getD j 0 : ℤ) := by
  have hl := xi_flat_len G.arcs
  rw [xi_e]; unfold xiWords
  rw [List.getD_append_right _ _ _ _ (by simp [hl]; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil, hl]
  rw [show 4 + 3 * G.arcs.length + j - (0 + 1 + 1 + 1 + 1 + 3 * G.arcs.length) = j by omega]
  first | exact xi_flat1 J.toList j | (rw [List.map_id']; exact xi_flat1 J.toList j)

theorem xi_range_getD (N x : ℕ) (hx : x < N) : (List.range N).getD x 0 = x := by
  simp [List.getD_eq_getElem?_getD, hx]

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def initHdr : XS :=
  seqs [.setc vONE 1,
    .setc 62 0, .eget vN 62, .setc 62 1, .eget 56 62, .setc 62 2, .eget 57 62, .setc 62 3, .eget 58 62,
    .setc 62 0, .fget cU 62,
    .setc 62 3, .mul 19 62 56, .setc 62 4, .add 19 19 62,
    .add 59 19 58, .add 59 59 vN, .add 59 59 vN,
    .add 20 59 19, .add 20 20 vONE,
    .add 21 20 58,
    .eset 59 vN, .add 63 59 vONE, .eset 63 56, .add 63 63 vONE, .eset 63 57,
    .sub 63 20 vONE, .eset 63 58]

def initArcs : XS :=
  xfor 60 61 56 vONE (seqs [.setc 62 3, .mul 16 62 60, .setc 62 4, .add 16 16 62, .eget 18 16,
    .add 16 16 vONE, .eget 63 16, .add 16 16 vONE, .fget 2 16, .sub 16 16 vONE, .sub 16 16 vONE,
    .add 17 16 59, .eset 17 18, .add 17 17 vONE, .eset 17 63, .add 17 17 vONE, .fset 17 2])

def initJ : XS := xfor 60 61 58 vONE (seqs [.add 16 19 60, .add 17 20 60, .eget 18 16, .eset 17 18])

def initPh : XS := xfor 60 61 vN vONE (seqs [.add 17 21 60, .eset 17 60])

def initTail : XS :=
  seqs [.setc 62 0, .aset aStk 62 59, .setc vSP 1, .add vFP 21 vN, .setc 62 2, .mul 22 62 vN,
    .setc vBF 0]

def initZero : XS := xfor 60 61 22 vONE (seqs [.setc 18 0, .eset 60 18])

def initProg : XS := seqs [initHdr, initArcs, initJ, initPh, initTail, initZero]

def xp0 (N M NJ : ℕ) : ℕ := 4 + 3 * M + NJ + 2 * N

structure ICtx (B : XSt) (N M NJ : ℕ) (U : ℝ) : Prop where
  one : B.v 0 = 1
  n : B.v 1 = N
  m : B.v 56 = M
  nj : B.v 58 = NJ
  p : B.v 59 = (xp0 N M NJ : ℤ)
  s19 : B.v 19 = ((4 + 3 * M : ℕ) : ℤ)
  s20 : B.v 20 = ((xp0 N M NJ + 5 + 3 * M : ℕ) : ℤ)
  s21 : B.v 21 = ((xp0 N M NJ + 5 + 3 * M + NJ : ℕ) : ℤ)
  cu : B.c 0 = U

theorem ICtx.frame {A B : XSt} {N M NJ : ℕ} {U : ℝ} (h : ICtx A N M NJ U)
    (hv : ∀ x : Fin NV, x ∉ [16, 17, 18, 22, 60, 61, 62, 63, 2, 3, 5] → B.v x = A.v x)
    (hc : B.c 0 = A.c 0) : ICtx B N M NJ U :=
  ⟨(hv 0 (by decide)).trans h.one, (hv 1 (by decide)).trans h.n, (hv 56 (by decide)).trans h.m,
    (hv 58 (by decide)).trans h.nj, (hv 59 (by decide)).trans h.p, (hv 19 (by decide)).trans h.s19,
    (hv 20 (by decide)).trans h.s20, (hv 21 (by decide)).trans h.s21, hc.trans h.cu⟩

theorem xi_abs {K : ℕ} {z : ℤ} (h0 : 0 ≤ z) (h1 : z ≤ K) : |z| ≤ (K : ℤ) := by
  rw [abs_le]; constructor <;> omega

set_option maxHeartbeats 4000000 in
theorem xi_hdr_runs {K : ℕ} {O : ExactQuery → ExactAnswer} (A : XSt) (N M r NJ : ℕ) (U : ℝ)
    (e0 : A.e 0 = N) (e1 : A.e 1 = M) (e2 : A.e 2 = r) (e3 : A.e 3 = NJ) (f0 : A.f 0 = U)
    (hr : r < N) (hK : xp0 N M NJ + 5 + 3 * M + NJ + N + 200 ≤ K) :
    XRuns K O initHdr A (wcost initHdr) 0 (fun B => ICtx B N M NJ U ∧ B.a = A.a ∧ B.f = A.f ∧
      (∀ n, n ≠ xp0 N M NJ → n ≠ xp0 N M NJ + 1 → n ≠ xp0 N M NJ + 2 →
        n ≠ xp0 N M NJ + 4 + 3 * M → B.e n = A.e n) ∧
      B.e (xp0 N M NJ) = N ∧ B.e (xp0 N M NJ + 1) = M ∧ B.e (xp0 N M NJ + 2) = r ∧
      B.e (xp0 N M NJ + 4 + 3 * M) = NJ) := by
  refine wp_ok initHdr _ A ?_
  unfold xp0 at hK ⊢
  have hK' : ((4 + 3 * M + NJ + 2 * N + 5 + 3 * M + NJ + N + 200 : ℕ) : ℤ) ≤ (K : ℤ) := by
    exact_mod_cast hK
  push_cast at hK'
  simp (config := {decide := true}) only [initHdr, seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
    XSt.setv_f, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_f, XSt.sete_c, XSt.setc_v, XSt.setc_a,
    XSt.setc_e, XSt.setc_f, XSt.setc_c, vONE, vN, cU, if_true, if_false, Int.reduceToNat, e0, e1, e2,
    e3, f0]
  repeat' (first | exact True.intro | exact xi_abs (by omega) (by omega) | omega | apply And.intro)
  · constructor <;> simp (config := {decide := true}) only [XSt.setv_v, XSt.sete_v, XSt.setc_v,
      XSt.setc_c, XSt.sete_c, XSt.setv_c, if_true, if_false, xp0] <;> push_cast <;> ring
  · intro n h1 h2 h3 h4
    simp only [XSt.sete_e, XSt.setv_e, XSt.setc_e]
    split_ifs <;> omega
  all_goals (simp only [XSt.sete_e, XSt.setv_e, XSt.setc_e]; split_ifs <;> first | rfl | omega)

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

abbrev xiWS : List (Fin NV) := [16, 17, 18, 22, 60, 61, 62, 63, 2, 3, 5]

theorem xi_frame_setv {A B : XSt} {y : Fin NV} (w : ℤ) (hy : y ∈ xiWS)
    (hv : ∀ x : Fin NV, x ∉ xiWS → B.v x = A.v x) :
    ∀ x : Fin NV, x ∉ xiWS → (B.setv y w).v x = A.v x := by
  intro x hx
  rw [XSt.setv_v, if_neg (fun h : x = y => hx (h ▸ hy))]
  exact hv x hx

def XIArcInv (A : XSt) (p0 M : ℕ) (k : ℕ) (B : XSt) : Prop :=
  B.a = A.a ∧ (∀ x : Fin NV, x ∉ xiWS → B.v x = A.v x) ∧ B.c 0 = A.c 0 ∧
  (∀ n, (n < p0 + 4 ∨ p0 + 4 + 3 * M ≤ n) → B.e n = A.e n) ∧
  (∀ n, (n < p0 + 4 ∨ p0 + 4 + 3 * M ≤ n) → B.f n = A.f n) ∧
  ∀ i, i < k → B.e (p0 + 4 + 3 * i) = A.e (4 + 3 * i) ∧ B.e (p0 + 5 + 3 * i) = A.e (5 + 3 * i) ∧
    B.f (p0 + 6 + 3 * i) = A.f (6 + 3 * i)

theorem initArcs_eq : initArcs = xfor 60 61 56 vONE (seqs [.setc 62 3, .mul 16 62 60, .setc 62 4,
    .add 16 16 62, .eget 18 16, .add 16 16 vONE, .eget 63 16, .add 16 16 vONE, .fget 2 16,
    .sub 16 16 vONE, .sub 16 16 vONE, .add 17 16 59, .eset 17 18, .add 17 17 vONE, .eset 17 63,
    .add 17 17 vONE, .fset 17 2]) := rfl

set_option maxHeartbeats 4000000 in
theorem xi_arcs_runs {K : ℕ} {O : ExactQuery → ExactAnswer} (A : XSt) (N M NJ : ℕ) (U : ℝ)
    (hc : ICtx A N M NJ U) (hK : xp0 N M NJ + 5 + 3 * M + NJ + N + 200 ≤ K) :
    XRuns K O initArcs A (M * (27 + 7) + 10) 0 (XIArcInv A (xp0 N M NJ) M M) := by
  rw [initArcs_eq]
  refine (xfor_runs_le 60 61 56 vONE (by decide) (by decide) (by decide) _ M 27 0
    (XIArcInv A (xp0 N M NJ) M) A hc.m hc.one (by decide) (by decide) (by unfold xp0 at hK; omega)
    ?_ ?_ ?_).mono le_rfl (by simp) (fun _ h => h)
  · intro k B w ⟨ha, hv, hcc, he, hf, hj⟩
    exact ⟨⟨ha, xi_frame_setv w (by decide) hv, hcc, he, hf, hj⟩,
      ⟨ha, xi_frame_setv w (by decide) hv, hcc, he, hf, hj⟩⟩
  · exact ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun i hi => absurd hi (by omega)⟩
  · intro k hk B ⟨ha, hv, hcc, he, hf, hj⟩ hi hcnt ho
    have hcB := hc.frame (B := B) (fun x hx => hv x hx) hcc
    have hp : B.v 59 = (xp0 N M NJ : ℤ) := hcB.p
    have hi' : B.v 60 = k := hi
    have hc' : B.v 61 = (k : ℤ) - M := hcnt
    have ho' : B.v 0 = 1 := ho
    refine (wp_ok _ _ B ?_).mono (by decide) le_rfl (fun _ h => h)
    have hK' : ((xp0 N M NJ + 5 + 3 * M + NJ + N + 200 : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    push_cast at hK'
    have hkM : (k : ℤ) < M := by exact_mod_cast hk
    have hx0 : (xp0 N M NJ : ℤ) = 4 + 3 * M + NJ + 2 * N := by unfold xp0; push_cast; ring
    simp (config := {decide := true}) only [seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
      XSt.setv_f, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_f, XSt.sete_c, XSt.setf_v,
      XSt.setf_a, XSt.setf_e, XSt.setf_c, XSt.setc_v, XSt.setc_a, XSt.setc_e, XSt.setc_f,
      XSt.setc_c, vONE, if_true, if_false, hp, hi', hc', ho']
    have hx0n : xp0 N M NJ = 4 + 3 * M + NJ + 2 * N := rfl
    repeat' (first | exact True.intro | exact xi_abs (by omega) (by omega) | omega | apply And.intro)
    · exact ha
    · intro x hx
      have hx' := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hx'
      simp only [XSt.setv_v, XSt.sete_v, XSt.setf_v, XSt.setc_v, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, h11, if_false]
      exact hv x hx
    · exact hcc
    · intro n hn
      simp only [XSt.setv_e, XSt.sete_e, XSt.setf_e, XSt.setc_e]
      rw [if_neg (by omega), if_neg (by omega)]
      exact he n hn
    · intro n hn
      simp only [XSt.setv_f, XSt.sete_f, XSt.setf_f, XSt.setc_f]
      rw [if_neg (by omega)]
      exact hf n hn
    · intro i hi
      simp only [XSt.setv_e, XSt.sete_e, XSt.setf_e, XSt.setc_e, XSt.setv_f, XSt.sete_f,
        XSt.setf_f, XSt.setc_f]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        exact hj i hi
      · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        refine ⟨?_, ?_, ?_⟩
        · rw [← he (4 + 3 * i) (Or.inl (by omega))]; congr 1; omega
        · rw [← he (5 + 3 * i) (Or.inl (by omega))]; congr 1; omega
        · rw [← hf (6 + 3 * i) (Or.inl (by omega))]; congr 1; omega

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def JInv (A : XSt) (p0 M NJ : ℕ) (k : ℕ) (B : XSt) : Prop :=
  B.a = A.a ∧ (∀ x : Fin NV, x ∉ xiWS → B.v x = A.v x) ∧ B.c 0 = A.c 0 ∧
  (∀ n, (n < p0 + 5 + 3 * M ∨ p0 + 5 + 3 * M + NJ ≤ n) → B.e n = A.e n) ∧ B.f = A.f ∧
  ∀ j, j < k → B.e (p0 + 5 + 3 * M + j) = A.e (4 + 3 * M + j)

theorem initJ_eq : initJ = xfor 60 61 58 vONE
    (seqs [.add 16 19 60, .add 17 20 60, .eget 18 16, .eset 17 18]) := rfl

set_option maxHeartbeats 4000000 in
theorem xi_J_runs {K : ℕ} {O : ExactQuery → ExactAnswer} (A : XSt) (N M NJ : ℕ) (U : ℝ)
    (hc : ICtx A N M NJ U) (hK : xp0 N M NJ + 5 + 3 * M + NJ + N + 200 ≤ K) :
    XRuns K O initJ A (NJ * (4 + 7) + 10) 0 (JInv A (xp0 N M NJ) M NJ NJ) := by
  rw [initJ_eq]
  refine (xfor_runs_le 60 61 58 vONE (by decide) (by decide) (by decide) _ NJ 4 0
    (JInv A (xp0 N M NJ) M NJ) A hc.nj hc.one (by decide) (by decide) (by unfold xp0 at hK; omega)
    ?_ ?_ ?_).mono le_rfl (by simp) (fun _ h => h)
  · intro k B w ⟨ha, hv, hcc, he, hf, hj⟩
    exact ⟨⟨ha, xi_frame_setv w (by decide) hv, hcc, he, hf, hj⟩,
      ⟨ha, xi_frame_setv w (by decide) hv, hcc, he, hf, hj⟩⟩
  · exact ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, fun i hi => absurd hi (by omega)⟩
  · intro k hk B ⟨ha, hv, hcc, he, hf, hj⟩ hi hcnt ho
    have hcB := hc.frame (B := B) (fun x hx => hv x hx) hcc
    have h19 : B.v 19 = ((4 + 3 * M : ℕ) : ℤ) := hcB.s19
    have h20 : B.v 20 = ((xp0 N M NJ + 5 + 3 * M : ℕ) : ℤ) := hcB.s20
    have hi' : B.v 60 = k := hi
    have hc' : B.v 61 = (k : ℤ) - NJ := hcnt
    have ho' : B.v 0 = 1 := ho
    refine (wp_ok _ _ B ?_).mono (by decide) le_rfl (fun _ h => h)
    have hK' : ((xp0 N M NJ + 5 + 3 * M + NJ + N + 200 : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    push_cast at hK' h19 h20
    have hkM : (k : ℤ) < NJ := by exact_mod_cast hk
    simp (config := {decide := true}) only [seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
      XSt.setv_f, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_f, XSt.sete_c, vONE, if_true,
      if_false, h19, h20, hi', hc', ho']
    have hx0n : xp0 N M NJ = 4 + 3 * M + NJ + 2 * N := rfl
    repeat' (first | exact True.intro | exact xi_abs (by omega) (by omega) | omega | apply And.intro)
    · exact ha
    · intro x hx
      have hx' := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hx'
      simp only [XSt.setv_v, XSt.sete_v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, if_false]
      exact hv x hx
    · exact hcc
    · intro n hn
      simp only [XSt.setv_e, XSt.sete_e]
      rw [if_neg (by omega)]
      exact he n hn
    · exact hf
    · intro i hi
      simp only [XSt.setv_e, XSt.sete_e]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [if_neg (by omega)]
        exact hj i hi
      · rw [if_pos (by omega)]
        rw [← he (4 + 3 * M + i) (Or.inl (by omega))]; exact congrArg B.e (by omega)

def PhInv (A : XSt) (ph : ℕ) (k : ℕ) (B : XSt) : Prop :=
  B.a = A.a ∧ (∀ x : Fin NV, x ∉ xiWS → B.v x = A.v x) ∧ B.c 0 = A.c 0 ∧
  (∀ n, ¬ (ph ≤ n ∧ n < ph + k) → B.e n = A.e n) ∧ B.f = A.f ∧
  ∀ j, j < k → B.e (ph + j) = j

theorem initPh_eq : initPh = xfor 60 61 vN vONE (seqs [.add 17 21 60, .eset 17 60]) := rfl

set_option maxHeartbeats 4000000 in
theorem xi_ph_runs {K : ℕ} {O : ExactQuery → ExactAnswer} (A : XSt) (N M NJ : ℕ) (U : ℝ)
    (hc : ICtx A N M NJ U) (hK : xp0 N M NJ + 5 + 3 * M + NJ + N + 200 ≤ K) :
    XRuns K O initPh A (N * (2 + 7) + 10) 0 (PhInv A (xp0 N M NJ + 5 + 3 * M + NJ) N) := by
  rw [initPh_eq]
  refine (xfor_runs_le 60 61 vN vONE (by decide) (by decide) (by decide) _ N 2 0
    (PhInv A (xp0 N M NJ + 5 + 3 * M + NJ)) A hc.n hc.one (by decide) (by decide)
    (by unfold xp0 at hK; omega) ?_ ?_ ?_).mono le_rfl (by simp) (fun _ h => h)
  · intro k B w ⟨ha, hv, hcc, he, hf, hj⟩
    exact ⟨⟨ha, xi_frame_setv w (by decide) hv, hcc, he, hf, hj⟩,
      ⟨ha, xi_frame_setv w (by decide) hv, hcc, he, hf, hj⟩⟩
  · exact ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, fun i hi => absurd hi (by omega)⟩
  · intro k hk B ⟨ha, hv, hcc, he, hf, hj⟩ hi hcnt ho
    have hcB := hc.frame (B := B) (fun x hx => hv x hx) hcc
    have h21 : B.v 21 = ((xp0 N M NJ + 5 + 3 * M + NJ : ℕ) : ℤ) := hcB.s21
    have hi' : B.v 60 = k := hi
    have hc' : B.v 61 = (k : ℤ) - N := hcnt
    have ho' : B.v 0 = 1 := ho
    refine (wp_ok _ _ B ?_).mono (by decide) le_rfl (fun _ h => h)
    have hK' : ((xp0 N M NJ + 5 + 3 * M + NJ + N + 200 : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    push_cast at hK' h21
    have hkM : (k : ℤ) < N := by exact_mod_cast hk
    simp (config := {decide := true}) only [seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
      XSt.setv_f, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_f, XSt.sete_c, vONE, if_true,
      if_false, h21, hi', hc', ho']
    have hx0n : xp0 N M NJ = 4 + 3 * M + NJ + 2 * N := rfl
    repeat' (first | exact True.intro | exact xi_abs (by omega) (by omega) | omega | apply And.intro)
    · exact ha
    · intro x hx
      have hx' := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx'
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hx'
      simp only [XSt.setv_v, XSt.sete_v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, if_false]
      exact hv x hx
    · exact hcc
    · intro n hn
      simp only [XSt.setv_e, XSt.sete_e]
      rw [if_neg (by omega)]
      exact he n (by omega)
    · exact hf
    · intro i hi
      simp only [XSt.setv_e, XSt.sete_e]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [if_neg (by omega)]
        exact hj i hi
      · rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
theorem xi_tail_runs {K : ℕ} {O : ExactQuery → ExactAnswer} (A : XSt) (N M NJ : ℕ) (U : ℝ)
    (hc : ICtx A N M NJ U) (hK : xp0 N M NJ + 5 + 3 * M + NJ + N + 200 ≤ K) :
    XRuns K O initTail A (wcost initTail) 0 (fun B => ICtx B N M NJ U ∧ B.e = A.e ∧ B.f = A.f ∧
      B.a aStk 0 = xp0 N M NJ ∧ B.v vSP = 1 ∧ B.v vFP = xp0 N M NJ + 5 + 3 * M + NJ + N ∧
      B.v 22 = 2 * N ∧ B.v vBF = 0) := by
  refine wp_ok initTail _ A ?_
  have h21 : A.v 21 = ((xp0 N M NJ + 5 + 3 * M + NJ : ℕ) : ℤ) := hc.s21
  have hp : A.v 59 = (xp0 N M NJ : ℤ) := hc.p
  have hn : A.v 1 = N := hc.n
  have hK' : ((xp0 N M NJ + 5 + 3 * M + NJ + N + 200 : ℕ) : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
  push_cast at hK' h21
  simp (config := {decide := true}) only [initTail, seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
    XSt.setv_f, XSt.setv_c, XSt.seta_v, XSt.seta_e, XSt.seta_f, XSt.seta_c, XSt.seta_a, vONE, vN,
    vSP, vFP, vBF, aStk, if_true, if_false, h21, hp, hn, Int.reduceToNat, IWin]
  have hx0n : xp0 N M NJ = 4 + 3 * M + NJ + 2 * N := rfl
  repeat' (first | exact True.intro | exact xi_abs (by omega) (by omega) | omega | apply And.intro)
  refine hc.frame (fun x hx => ?_) (by simp only [XSt.setv_c, XSt.seta_c])
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hx
  simp only [XSt.setv_v, XSt.seta_v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, if_false]

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

def ZInv (A : XSt) (k : ℕ) (B : XSt) : Prop :=
  B.a = A.a ∧ (∀ x : Fin NV, x ∉ ([18, 60, 61] : List (Fin NV)) → B.v x = A.v x) ∧ B.c = A.c ∧
  B.f = A.f ∧ (∀ n, k ≤ n → B.e n = A.e n) ∧ ∀ n, n < k → B.e n = 0

theorem initZero_eq : initZero = xfor 60 61 22 vONE (seqs [.setc 18 0, .eset 60 18]) := rfl

theorem xi_zframe {A B : XSt} {y : Fin NV} (w : ℤ) (hy : y ∈ ([18, 60, 61] : List (Fin NV)))
    (hv : ∀ x : Fin NV, x ∉ ([18, 60, 61] : List (Fin NV)) → B.v x = A.v x) :
    ∀ x : Fin NV, x ∉ ([18, 60, 61] : List (Fin NV)) → (B.setv y w).v x = A.v x := by
  intro x hx
  rw [XSt.setv_v, if_neg (fun h : x = y => hx (h ▸ hy))]
  exact hv x hx

set_option maxHeartbeats 4000000 in
theorem xi_zero_runs {K : ℕ} {O : ExactQuery → ExactAnswer} (A : XSt) (N : ℕ)
    (h22 : A.v 22 = ((2 * N : ℕ) : ℤ)) (hone : A.v 0 = 1) (hK : 2 * N + 200 ≤ K) :
    XRuns K O initZero A (2 * N * (3 + 7) + 10) 0 (ZInv A (2 * N)) := by
  rw [initZero_eq]
  refine (xfor_runs_le 60 61 22 vONE (by decide) (by decide) (by decide) _ (2 * N) 3 0
    (ZInv A) A h22 hone (by decide) (by decide) (by omega) ?_ ?_ ?_).mono le_rfl (by simp)
    (fun _ h => h)
  · intro k B w ⟨ha, hv, hcc, hf, he, hz⟩
    exact ⟨⟨ha, xi_zframe w (by decide) hv, hcc, hf, he, hz⟩,
      ⟨ha, xi_zframe w (by decide) hv, hcc, hf, he, hz⟩⟩
  · exact ⟨rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl, fun i hi => absurd hi (by omega)⟩
  · intro k hk B ⟨ha, hv, hcc, hf, he, hz⟩ hi hcnt ho
    have hi' : B.v 60 = k := hi
    have hc' : B.v 61 = (k : ℤ) - ((2 * N : ℕ) : ℤ) := hcnt
    have ho' : B.v 0 = 1 := ho
    refine (wp_ok _ _ B ?_).mono (by decide) le_rfl (fun _ h => h)
    simp (config := {decide := true}) only [seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
      XSt.setv_f, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_f, XSt.sete_c, vONE, if_true,
      if_false, hi', hc', ho']
    repeat' (first | exact True.intro | exact xi_abs (by omega) (by omega) | omega | apply And.intro)
    · exact ha
    · intro x hx
      have hx' := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx'
      obtain ⟨h1, h2, h3⟩ := hx'
      simp only [XSt.setv_v, XSt.sete_v, h1, h2, h3, if_false]
      exact hv x hx
    · exact hcc
    · exact hf
    · intro n hn
      simp only [XSt.setv_e, XSt.sete_e]
      rw [if_neg (by omega)]
      exact he n (by omega)
    · intro i hi
      simp only [XSt.setv_e, XSt.sete_e]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [if_neg (by omega)]
        exact hz i hi
      · rw [if_pos (by omega)]

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.XV

open ChenCapacityTerminals.Exact

theorem initHdr_cost : wcost initHdr = 55 := by decide
theorem initTail_cost : wcost initTail = 41 := by decide

theorem rootNode_size (G : Network) (r : ℕ) (J : Finset ℕ) :
    nodeSize (rootNode G r J) = 5 + 3 * G.arcs.length + J.card + G.vertices.card := by
  simp [nodeSize, rootNode, Finset.length_toList]

set_option maxHeartbeats 4000000 in
theorem init_ok : InitSpec initProg := by
  intro K O G r J U _hV _harcs hr _hJ hRoom
  set N := G.vertices.card with hN
  set M := G.arcs.length with hM
  set NJ := J.card with hNJ
  set A0 := X0 (batchingInput G r J U) with hA0
  have hp0 : p0Of G J = xp0 N M NJ := by unfold p0Of xp0; omega
  have hsz : nodeSize (rootNode G r J) = 5 + 3 * M + NJ + N := rootNode_size G r J
  have hK : xp0 N M NJ + 5 + 3 * M + NJ + N + 200 ≤ K := by
    unfold Room at hRoom; rw [hp0, hsz] at hRoom; omega
  have hx0n : xp0 N M NJ = 4 + 3 * M + NJ + 2 * N := rfl
  have R : XRuns K O initProg A0 (wcost initHdr + ((M * (27 + 7) + 10) + ((NJ * (4 + 7) + 10) +
      ((N * (2 + 7) + 10) + (wcost initTail + ((2 * N * (3 + 7) + 10) + 0))))))
      (0 + (0 + (0 + (0 + (0 + (0 + 0)))))) (fun B =>
        NodeAt B (p0Of G J) (rootNode G r J) ∧ B.a aStk 0 = p0Of G J ∧ B.v vSP = 1 ∧
        B.v vFP = p0Of G J + nodeSize (rootNode G r J) ∧
        (∀ v, v < 2 * G.vertices.card → B.e v = 0) ∧ B.v vBF = 0 ∧ B.v vONE = 1 ∧
        B.v vN = G.vertices.card ∧ B.c cU = U) := by
    unfold initProg
    refine XRuns.seqs_cons (xi_hdr_runs A0 N M r NJ U (xi_e0 G r J U) (xi_e1 G r J U)
      (xi_e2 G r J U) (xi_e3 G r J U) (xi_f0 G r J U) hr hK) (fun B1 h1 => ?_)
    obtain ⟨c1, a1, f1, e1, k1, m1, r1, nj1⟩ := h1
    refine XRuns.seqs_cons (xi_arcs_runs B1 N M NJ U c1 hK) (fun B2 h2 => ?_)
    obtain ⟨a2, v2, cc2, e2, f2, arc2⟩ := h2
    have c2 := c1.frame v2 cc2
    refine XRuns.seqs_cons (xi_J_runs B2 N M NJ U c2 hK) (fun B3 h3 => ?_)
    obtain ⟨a3, v3, cc3, e3, f3, j3⟩ := h3
    have c3 := c2.frame v3 cc3
    refine XRuns.seqs_cons (xi_ph_runs B3 N M NJ U c3 hK) (fun B4 h4 => ?_)
    obtain ⟨a4, v4, cc4, e4, f4, ph4⟩ := h4
    have c4 := c3.frame v4 cc4
    refine XRuns.seqs_cons (xi_tail_runs B4 N M NJ U c4 hK) (fun B5 h5 => ?_)
    obtain ⟨c5, e5, f5, stk5, sp5, fp5, v22, bf5⟩ := h5
    refine XRuns.seqs_cons (xi_zero_runs B5 N (by rw [v22]; push_cast; ring) c5.one (by omega))
      (fun B6 h6 => ?_)
    obtain ⟨a6, v6, cc6, f6, e6, z6⟩ := h6
    refine (XRuns.seqs_nil B6).mono le_rfl le_rfl (fun B7 h7 => ?_)
    subst h7

    have E4 : ∀ n, 2 * N ≤ n → B7.e n = B4.e n := fun n hn => by rw [e6 n hn, e5]
    have E3 : ∀ n, 2 * N ≤ n → n < xp0 N M NJ + 5 + 3 * M + NJ → B7.e n = B3.e n :=
      fun n hn hn' => by rw [E4 n hn, e4 n (by omega)]
    have E2 : ∀ n, 2 * N ≤ n → n < xp0 N M NJ + 5 + 3 * M → B7.e n = B2.e n :=
      fun n hn hn' => by rw [E3 n hn (by omega), e3 n (by omega)]
    have F2 : B7.f = B2.f := by rw [f6, f5, f4, f3]
    have VV : ∀ x : Fin NV, x ∉ ([18, 60, 61] : List (Fin NV)) → B7.v x = B5.v x := v6
    rw [hp0, hsz]
    refine ⟨⟨?_, ?_, ?_, ?_, fun i hi => ?_, fun j hj => ?_, fun x hx => ?_⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [E2 _ (by omega) (by omega), e2 _ (by omega)]; exact k1
    · rw [E2 _ (by omega) (by omega), e2 _ (by omega)]; exact m1
    · rw [E2 _ (by omega) (by omega), e2 _ (by omega)]; exact r1
    · rw [show (rootNode G r J).arcs.length = M from rfl, E2 _ (by omega) (by omega),
        e2 _ (by omega)]
      simp only [rootNode, Finset.length_toList]; exact nj1
    · have hiM : i < M := hi
      obtain ⟨q1, q2, q3⟩ := arc2 i hiM
      obtain ⟨w1, w2, w3⟩ := xi_arc G r J U i hiM
      refine ⟨?_, ?_, ?_⟩
      · rw [E2 _ (by omega) (by omega), q1, e1 _ (by omega) (by omega) (by omega) (by omega)]
        exact w1
      · rw [E2 _ (by omega) (by omega), q2, e1 _ (by omega) (by omega) (by omega) (by omega)]
        exact w2
      · rw [F2, q3, f1]; exact w3
    · have hjN : j < NJ := by simpa [rootNode, Finset.length_toList] using hj
      have hjb : jBase (xp0 N M NJ) (rootNode G r J) + j = xp0 N M NJ + 5 + 3 * M + j := by
        simp [jBase, rootNode]; omega
      rw [hjb, E3 _ (by omega) (by omega), j3 j hjN,
        e2 _ (Or.inl (by omega)), e1 _ (by omega) (by omega) (by omega) (by omega), xi_J]
      rfl
    · have hxN : x < N := hx
      have hpb : phBase (xp0 N M NJ) (rootNode G r J) + x = xp0 N M NJ + 5 + 3 * M + NJ + x := by
        simp [phBase, jBase, rootNode, Finset.length_toList]; omega
      rw [hpb, E4 _ (by omega), ph4 x hxN]
      simp only [Node.ph, rootNode]
      rw [xi_range_getD N x hxN]
    · rw [a6]; exact_mod_cast stk5
    · rw [VV vSP (by decide)]; exact sp5
    · rw [VV vFP (by decide), fp5]; push_cast; ring
    · intro v hv; exact z6 v hv
    · rw [VV vBF (by decide)]; exact bf5
    · rw [VV vONE (by decide)]; exact c5.one
    · rw [VV vN (by decide)]; exact c5.n
    · rw [cc6]; exact c5.cu
  refine R.mono ?_ (by simp) (fun _ h => h)
  rw [initHdr_cost, initTail_cost]
  nlinarith

end ChenCapacityTerminals.Exact.XV


end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.XV

theorem xi_abs' {K : ℕ} {z : ℤ} (h0 : 0 ≤ z) (h1 : z ≤ K) : |z| ≤ (K : ℤ) := by
  rw [abs_le]; constructor <;> omega

open ChenCapacityTerminals.Exact

def finProbe : XS :=
  seqs [.setc 18 1, .setc 23 0, .eget 19 18, .eget 20 17, .eset 18 23, .eset 17 vONE, .eget 21 18,
    .eset 17 20, .eset 18 19]

set_option maxHeartbeats 4000000 in
theorem finProbe_wp {K : ℕ} {O : ExactQuery → ExactAnswer} (B : XSt) (m : ℕ) (h17 : B.v 17 = m)
    (hone : B.v 0 = 1) (hK : 2 ≤ K) (Q : XSt → Prop)
    (hQ : ∀ B', B'.e = B.e → B'.a = B.a → B'.f = B.f → B'.c = B.c →
      (∀ x : Fin NV, x ∉ ([18, 19, 20, 21, 23] : List (Fin NV)) → B'.v x = B.v x) →
      B'.v 21 = (if m = 1 then 1 else 0) → Q B') :
    wp K O finProbe Q B := by
  simp (config := {decide := true}) only [finProbe, seqs, wp, XSt.setv_v, XSt.setv_a, XSt.setv_e,
    XSt.setv_f, XSt.setv_c, XSt.sete_v, XSt.sete_a, XSt.sete_f, XSt.sete_c, vONE, if_true,
    if_false, h17, hone, Int.reduceToNat, Int.toNat_natCast]
  refine ⟨xi_abs' (by norm_num) (by omega), xi_abs' (by norm_num) (by omega), by norm_num,
    by positivity, by norm_num, by positivity, by norm_num, by positivity, by norm_num, ?_⟩
  refine hQ _ ?_ rfl rfl rfl ?_ ?_
  · funext n
    simp only [XSt.sete_e, XSt.setv_e]
    split_ifs <;> subst_vars <;> rfl
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx
    simp only [XSt.setv_v, XSt.sete_v, h1, h2, h3, h4, h5, if_false]
  · simp only [XSt.sete_v, XSt.setv_v, XSt.sete_e, XSt.setv_e, if_true]
    split_ifs <;> first | rfl | omega

end ChenCapacityTerminals.Exact.XV


end


