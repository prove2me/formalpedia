-- Prove2me | Definitions.hex_11.hex_3a.Def_CCT_SPC_U9
-- name    : CCT_SPC_U9
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:38.252056+00:00
-- url     : https://prove2.me/theorems/113abf79-31a2-4c87-90c0-8d26b2b6d3f7
-- title:
--   Schedule-and-packing word program, support unit 9
-- statement:
--   Support unit 9 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPT8`, `SPT9`, `SPT10`, `SPT11`, `SPT12`, `SPT13` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_79.hex_52.Def_CCT_SPC_U8

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

theorem spt_cast_add (a b : ℕ) : (a : ℤ) + (b : ℤ) = ((a + b : ℕ) : ℤ) := by push_cast; ring
theorem spt_cast_mul (a b : ℕ) : (a : ℤ) * (b : ℤ) = ((a * b : ℕ) : ℤ) := by push_cast; ring

abbrev chT : ℕ → Prop := fun i => i = 14 ∨ i = 15 ∨ i = 17 ∨ i = 21 ∨ 22 ≤ i ∧ i ≤ 26

abbrev chB1 : ℕ → Prop := fun i => i = 14 ∨ i = 15 ∨ 22 ≤ i ∧ i ≤ 26

section steps
variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spt_thdr (hW : 1 ≤ W) (B Ab : ISt) (p q nB m d l : ℕ) (h0 : B.v 0 = 1) (h2 : B.v 2 = p)
    (h3 : B.v 3 = ((nB + 1 : ℕ) : ℤ)) (h4 : B.v 4 = m) (h5 : B.v 5 = nB) (h7 : B.v 7 = d)
    (h9 : B.v 9 = l) (hq : B.v gFP = q) (hE : B.e = Ab.e)
    (haddr : ((q + 3 : ℕ) : ℤ) < 2 ^ (W - 1)) :
    XR W O tHdr B (wcostI tHdr) (fun tr X => tr = [] ∧
      VFr (fun i => 12 ≤ i ∧ i ≤ 18 ∨ i = 24 ∨ i = 25) B X ∧ X.a = B.a ∧
      Wrote X Ab q [((nB + 1 + 1 : ℕ) : ℤ), ((m + nB : ℕ) : ℤ), (nB : ℤ), ((nB + 1 : ℕ) : ℤ)] ∧
      X.v 12 = (((3 + l) * d * d * 12 : ℕ) : ℤ) ∧ X.v 13 = q ∧
      X.v 14 = ((q + 4 : ℕ) : ℤ) ∧ X.v 15 = ((p + 4 : ℕ) : ℤ) ∧ X.v 16 = nB ∧ X.v 17 = 0 ∧
      X.v 18 = ((m + nB : ℕ) : ℤ)) := by
  refine spi_wp_ok hW tHdr _ B ?_
  have hq' : B.v 56 = q := hq
  simp (config := {decide := true}) only [tHdr, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.sete_v,
    ISt.sete_a, h0, h2, h3, h4, h5, h7, h9, gFP, hq', if_true, if_false, Int.toNat_natCast,
    spt_cast_add1, spt_sete_setv, spt_wrote_setv, true_and, and_true]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_,
    by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · repeat (first | exact VFr.refl _ _ | refine VFr.setv ?_ _ _ (by decide) |
      refine VFr.sete ?_ _ _)
  · have h0' : Wrote B Ab q [] := by intro a; simp [hE]
    have := spt_wrote_push1 (spt_wrote_push3 h0' q (by simp) ((nB + 1 + 1 : ℕ) : ℤ)
      ((m : ℤ) + ((nB + 1 : ℕ) : ℤ) - 1) nB) (q + 1 + 1 + 1) (by simp) ((nB + 1 : ℕ) : ℤ)
    convert this using 2
    simp only [List.nil_append, List.cons_append, List.singleton_append]; push_cast; ring_nf

theorem spt_tB1 (hW : 1 ≤ W) (B0 Ab : ISt) (p q D : ℕ) (as : List IntegerArc) (L0 : List ℤ)
    (hN : (as.length : ℤ) ≤ 2 ^ (W - 1))
    (haddr : ∀ a, a < q + L0.length + 3 * as.length → (a : ℤ) < 2 ^ (W - 1))
    (hpq : p + 4 + 3 * as.length ≤ q)
    (h0 : B0.v 0 = 1) (h4 : B0.v 4 = as.length) (h12 : B0.v 12 = D)
    (h14 : B0.v 14 = ((q + L0.length : ℕ) : ℤ)) (h15 : B0.v 15 = ((p + 4 : ℕ) : ℤ))
    (hrd : ∀ i < as.length, Ab.e (p + 4 + 3 * i) = (as.getD i default).tail ∧
      Ab.e (p + 4 + 3 * i + 1) = (as.getD i default).head ∧
      Ab.e (p + 4 + 3 * i + 1 + 1) = (as.getD i default).capacity)
    (hWr : Wrote B0 Ab q L0) :
    XR W O (hfor 22 23 4 0 tB1) B0 (∑ k ∈ Finset.range as.length, (30 + 7) + 10) (fun tr B =>
      tr = [] ∧ VFr chB1 B0 B ∧ B.a = B0.a ∧
      Wrote B Ab q (L0 ++ (as.map (scl D)).flatMap tri) ∧
      B.v 14 = ((q + L0.length + 3 * as.length : ℕ) : ℤ)) := by
  refine (spi_hfor hW 22 23 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) tB1
    as.length hN (fun _ => 30) (fun k tr B => tr = [] ∧ VFr chB1 B0 B ∧ B.a = B0.a ∧
      Wrote B Ab q (L0 ++ ((as.take k).map (scl D)).flatMap tri) ∧
      B.v 14 = ((q + L0.length + 3 * k : ℕ) : ℤ) ∧ B.v 15 = ((p + 4 + 3 * k : ℕ) : ℤ))
      B0 h4 h0 ?_ ?_ ?_).mono le_rfl ?_
  · rintro k tr B w ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5, by simpa using h6⟩,
      ⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5, by simpa using h6⟩⟩
  · exact ⟨rfl, VFr.refl _ _, rfl, by simpa using hWr, by simpa using h14, by simpa using h15⟩
  · rintro k hk tr B ⟨rfl, hF, hA, hE, h14', h15'⟩ hi hc ho
    have h12' : B.v 12 = D := by rw [hF 12 (by decide), h12]
    have htk := spt_take_succ as k hk default
    have hlen : ((as.take k).map (scl D)).length = k := by simp; omega
    obtain ⟨r1, r2, r3⟩ := hrd k hk
    have e1 : B.e (p + 4 + 3 * k) = (as.getD k default).tail := by
      rw [spt_wrote_out hE _ (Or.inl (by omega)), r1]
    have e2 : B.e (p + 4 + 3 * k + 1) = (as.getD k default).head := by
      rw [spt_wrote_out hE _ (Or.inl (by omega)), r2]
    have e3 : B.e (p + 4 + 3 * k + 1 + 1) = (as.getD k default).capacity := by
      rw [spt_wrote_out hE _ (Or.inl (by omega)), r3]
    generalize as.getD k default = e at htk e1 e2 e3
    refine spt_wp_post hW tB1 B 30 (by decide) _ ?_
    simp (config := {decide := true}) only [tB1, seqs, wpI, ISt.setv_v, ISt.setv_a,
      ISt.sete_v, ISt.sete_a, h14', h15', ho, h12', Int.toNat_natCast, if_true, if_false,
      spt_cast_add1, spt_sete_setv, spt_wrote_setv, e1, e2, e3, true_and, and_true, hi, hc,
      ISt.setv_e]
    refine ⟨by omega, haddr _ (by omega), by omega, haddr _ (by omega), by omega,
      haddr _ (by omega), by omega,
      haddr _ (by omega), by omega, haddr _ (by omega), by omega, haddr _ (by omega), ?_, hA, ?_,
      by push_cast; ring, by push_cast; ring⟩
    · repeat (first | exact hF | refine VFr.setv ?_ _ _ (by decide) | refine VFr.sete ?_ _ _)
    · have := spt_wrote_push3 hE (q + L0.length + 3 * k)
        (by simp only [List.length_append, spt_tri_len, hlen]; omega) (e.tail : ℤ) (e.head : ℤ)
        ((e.capacity : ℤ) * D)
      rw [htk, List.map_append, List.flatMap_append, ← List.append_assoc]
      convert this using 2
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, tri, scl]
      push_cast; ring_nf
  · rintro tr B ⟨h1, h2, h3, h4, h5, -⟩
    rw [List.take_of_length_le le_rfl] at h4
    exact ⟨h1, h2, h3, h4, h5⟩

def sk (K L : ℕ) (ph ms : ℕ → ℕ) (x : ℕ) : IntegerArc := ⟨x, K, L * ms (ph x)⟩

theorem spt_tB2 (hW : 1 ≤ W) (B0 Ab : ISt) (PB q nB n K L : ℕ) (ph ms : ℕ → ℕ) (L0 : List ℤ)
    (hN : (nB : ℤ) ≤ 2 ^ (W - 1)) (hwin : ∀ k < n, Win W k)
    (haddr : ∀ a, a < q + L0.length + 3 * nB → (a : ℤ) < 2 ^ (W - 1))
    (hpq : PB + nB ≤ q)
    (h0 : B0.v 0 = 1) (h3 : B0.v 3 = K) (h6 : B0.v 6 = L) (h8 : B0.v 8 = PB)
    (h16 : B0.v 16 = nB) (h17 : B0.v 17 = 0) (h14 : B0.v 14 = ((q + L0.length : ℕ) : ℤ))
    (hph : ∀ x < nB, Ab.e (PB + x) = ph x ∧ ph x < n)
    (hms : ∀ v < n, B0.a aMA v = ms v)
    (hWr : Wrote B0 Ab q L0) :
    XR W O (hfor 22 23 16 0 tB2) B0 (∑ k ∈ Finset.range nB, (60 + 7) + 10) (fun tr B =>
      tr = [] ∧ VFr chT B0 B ∧ B.a = B0.a ∧
      Wrote B Ab q (L0 ++ ((List.range nB).map (sk K L ph ms)).flatMap tri) ∧
      B.v 14 = ((q + L0.length + 3 * nB : ℕ) : ℤ) ∧
      B.v 17 = ((((List.range nB).map (fun x => (sk K L ph ms x).capacity)).sum : ℕ) : ℤ)) := by
  refine (spi_hfor hW 22 23 16 0 (by decide) (by decide) (by decide) (by decide) (by decide) tB2
    nB hN (fun _ => 60) (fun k tr B => tr = [] ∧ VFr chT B0 B ∧ B.a = B0.a ∧
      Wrote B Ab q (L0 ++ ((List.range k).map (sk K L ph ms)).flatMap tri) ∧
      B.v 14 = ((q + L0.length + 3 * k : ℕ) : ℤ) ∧
      B.v 17 = ((((List.range k).map (fun x => (sk K L ph ms x).capacity)).sum : ℕ) : ℤ))
      B0 h16 h0 ?_ ?_ ?_).mono le_rfl ?_
  · rintro k tr B w ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5, by simpa using h6⟩,
      ⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5, by simpa using h6⟩⟩
  · exact ⟨rfl, VFr.refl _ _, rfl, by simpa using hWr, by simpa using h14, by simpa using h17⟩
  · rintro k hk tr B ⟨rfl, hF, hA, hE, h14', h17'⟩ hi hc ho
    have h3' : B.v 3 = K := by rw [hF 3 (by decide), h3]
    have h6' : B.v 6 = L := by rw [hF 6 (by decide), h6]
    have h8' : B.v 8 = PB := by rw [hF 8 (by decide), h8]
    have hlen : ((List.range k).map (sk K L ph ms)).length = k := by simp
    obtain ⟨r1, r2⟩ := hph k hk
    have e1 : B.e (PB + k) = ph k := by rw [spt_wrote_out hE _ (Or.inl (by omega)), r1]
    have m1 : B.a aMA (ph k) = ms (ph k) := by rw [hA, hms _ r2]
    refine spt_wp_post hW tB2 B 60 (by decide) _ ?_
    simp (config := {decide := true}) only [tB2, seqs, wpI, ISt.setv_v, ISt.setv_a,
      ISt.sete_v, ISt.sete_a, ISt.setv_e, h14', h17', ho, h3', h6', h8', hi, Int.toNat_natCast, if_true,
      if_false, spt_cast_add1, spt_sete_setv, spt_wrote_setv, spt_cast_add, e1, m1, true_and,
      and_true, hc]
    refine ⟨by omega, haddr _ (by omega), by omega, hwin _ r2, by omega, haddr _ (by omega),
      by omega, haddr _ (by omega), by omega, haddr _ (by omega), ?_, hA, ?_, by push_cast; ring,
      ?_⟩
    · repeat (first | exact hF | refine VFr.setv ?_ _ _ (by decide) | refine VFr.sete ?_ _ _)
    · have := spt_wrote_push3 hE (q + L0.length + 3 * k)
        (by simp only [List.length_append, spt_tri_len, hlen]; omega) (k : ℤ) (K : ℤ)
        ((ms (ph k) : ℤ) * L)
      rw [List.range_succ, List.map_append, List.flatMap_append, ← List.append_assoc]
      convert this using 2
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, tri, sk]
      push_cast; ring_nf
    · rw [List.range_succ, List.map_append, List.sum_append]
      simp only [sk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
  · rintro tr B h; exact h

end steps

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

def icf (X : Finset ℕ) (e : IntegerArc) : ℕ := if e.tail ∉ X ∧ e.head ∈ X then e.capacity else 0

theorem spt_icut_eq (as : List IntegerArc) (X : Finset ℕ) : icut as X = (as.map (icf X)).sum := rfl

theorem spt_icf_int (X : Finset ℕ) (e : IntegerArc) :
    (e.capacity : ℤ) * (1 - (if e.tail ∈ X then 1 else 0)) * (if e.head ∈ X then 1 else 0) =
      ((icf X e : ℕ) : ℤ) := by
  unfold icf; by_cases h1 : e.tail ∈ X <;> by_cases h2 : e.head ∈ X <;> simp [h1, h2]

abbrev chB3 : ℕ → Prop := fun i => i = 15 ∨ i = 21 ∨ 22 ≤ i ∧ i ≤ 26

section steps
variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spi_InR_of_nn' {a b : ℕ} (ha : (a : ℤ) < 2 ^ (W - 1)) (hb : (b : ℤ) ≤ 2 ^ (W - 1)) :
    ChenCapacityTerminals.Exact.SPI.InR W ((a : ℤ) - b) := by
  constructor <;> omega

theorem spt_tflow (B : ISt) (q rb : ℕ) (Q : IntegerQuery) (h13 : B.v 13 = q) (h19 : B.v 19 = rb)
    (hq : (q : ℤ) < 2 ^ (W - 1)) (hrb : (rb : ℤ) < 2 ^ (W - 1))
    (hQ : ∀ i < (qblk Q).length, B.e (q + i) = (qblk Q).getD i 0)
    (hb : ∀ z ∈ qblk Q, z < 2 ^ (W - 1)) (hval : Q.Valid) :
    XR W O (.flow 13 19) B (flowCost Q) (fun tr X => tr = [Q] ∧
      X = ⟨B.v, B.a, writeEI B.e rb Q (O Q)⟩) := by
  have hR : readEI B.e q = Q := spt_readEI B.e q Q hQ
  have hq' : (B.v 13).toNat = q := by rw [h13]; simp
  have := spi_flow (O := O) (W := W) 13 19 B (by rw [h13]; omega) (by rw [h13]; exact hq)
    (by rw [h19]; omega) (by rw [h19]; exact hrb) ?_ (by rw [hq', hR]; exact hval)
  · rw [hq', hR] at this
    refine this.mono le_rfl ?_
    rintro tr X ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    simp only [flowSt, hq', hR, h19, Int.toNat_natCast]
  · rw [hq']
    intro j hj1 hj2
    have hm : B.e (q + 1) = Q.graph.arcs.length := by
      rw [hQ 1 (by simp [qblk])]; simp [qblk]
    rw [hm, Int.toNat_natCast] at hj2
    have hlen : (qblk Q).length = 4 + 3 * Q.graph.arcs.length := by
      simp only [qblk, List.length_append, List.length_cons, List.length_nil, spt_tri_len]
    have hi : j - q < (qblk Q).length := by omega
    have hj : B.e j = (qblk Q).getD (j - q) 0 := by
      rw [← hQ _ hi]; congr 1; omega
    rw [hj, List.getD_eq_getElem _ _ hi]
    have hmem := List.getElem_mem hi
    refine ⟨?_, hb _ hmem⟩
    have : ∀ z ∈ qblk Q, 0 ≤ z := by
      intro z hz
      simp only [qblk, List.mem_append, List.mem_cons, List.mem_flatMap, tri] at hz
      rcases hz with hz | ⟨e, -, hz⟩
      · rcases hz with rfl | rfl | rfl | rfl | hz <;> first | positivity | simp at hz
      · rcases hz with rfl | rfl | rfl | hz <;> first | positivity | simp at hz
    exact this _ hmem

theorem spt_tB3 (hW : 1 ≤ W) (B0 : ISt) (q SB nQ : ℕ) (as : List IntegerArc) (X : Finset ℕ)
    (hN : (as.length : ℤ) ≤ 2 ^ (W - 1))
    (haddr : ((q + 4 + 3 * as.length : ℕ) : ℤ) < 2 ^ (W - 1))
    (haddr2 : ((SB + nQ : ℕ) : ℤ) < 2 ^ (W - 1))
    (h0 : B0.v 0 = 1) (h18 : B0.v 18 = as.length) (h15 : B0.v 15 = ((q + 4 : ℕ) : ℤ))
    (h20 : B0.v 20 = SB) (h21 : B0.v 21 = 0)
    (hrd : ∀ i < as.length, B0.e (q + 4 + 3 * i) = (as.getD i default).tail ∧
      B0.e (q + 4 + 3 * i + 1) = (as.getD i default).head ∧
      B0.e (q + 4 + 3 * i + 1 + 1) = (as.getD i default).capacity)
    (hend : ∀ e ∈ as, e.tail < nQ ∧ e.head < nQ)
    (hbit : ∀ u < nQ, B0.e (u + SB) = if u ∈ X then 1 else 0) :
    XR W O (hfor 22 23 18 0 tB3) B0 (∑ k ∈ Finset.range as.length, (30 + 7) + 10) (fun tr B =>
      tr = [] ∧ VFr chB3 B0 B ∧ B.a = B0.a ∧ B.e = B0.e ∧ B.v 21 = ((icut as X : ℕ) : ℤ)) := by
  refine (spi_hfor hW 22 23 18 0 (by decide) (by decide) (by decide) (by decide) (by decide) tB3
    as.length hN (fun _ => 30) (fun k tr B => tr = [] ∧ VFr chB3 B0 B ∧ B.a = B0.a ∧ B.e = B0.e ∧
      B.v 21 = (((as.take k).map (icf X)).sum : ℕ) ∧ B.v 15 = ((q + 4 + 3 * k : ℕ) : ℤ))
      B0 h18 h0 ?_ ?_ ?_).mono le_rfl ?_
  · rintro k tr B w ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5, by simpa using h6⟩,
      ⟨h1, h2.setv _ _ (by decide), h3, h4, by simpa using h5, by simpa using h6⟩⟩
  · exact ⟨rfl, VFr.refl _ _, rfl, rfl, by simpa using h21, by simpa using h15⟩
  · rintro k hk tr B ⟨rfl, hF, hA, hE, h21', h15'⟩ hi hc ho
    have h20' : B.v 20 = SB := by rw [hF 20 (by decide), h20]
    have htk := spt_take_succ as k hk default
    have hmem : as.getD k default ∈ as := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    obtain ⟨r1, r2, r3⟩ := hrd k hk
    rw [← hE] at r1 r2 r3
    generalize as.getD k default = e at htk r1 r2 r3 hmem
    obtain ⟨ht, hh⟩ := hend e hmem
    have b1 : B.e (e.tail + SB) = if e.tail ∈ X then 1 else 0 := by rw [hE, hbit _ ht]
    have b2 : B.e (e.head + SB) = if e.head ∈ X then 1 else 0 := by rw [hE, hbit _ hh]
    refine spt_wp_post hW tB3 B 30 (by decide) _ ?_
    simp (config := {decide := true}) only [tB3, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e,
      h15', h20', h21', ho, hi, hc, Int.toNat_natCast, if_true, if_false, spt_cast_add1,
      spt_cast_add, r1, r2, r3, b1, b2, true_and, and_true]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, ?_, hA, hE, ?_, by push_cast; ring⟩
    · repeat (first | exact hF | refine VFr.setv ?_ _ _ (by decide))
    · rw [htk, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, Nat.cast_add, ← spt_icf_int]
  · rintro tr B ⟨h1, h2, h3, h4, h5, -⟩
    rw [List.take_of_length_le le_rfl] at h5
    exact ⟨h1, h2, h3, h4, h5⟩

theorem spt_tend (hW : 1 ≤ W) (B : ISt) (CUT TOT SB K : ℕ) (h0 : B.v 0 = 1) (h21 : B.v 21 = CUT)
    (h17 : B.v 17 = TOT) (h20 : B.v 20 = SB) (h3 : B.v 3 = K) (hC : (CUT : ℤ) < 2 ^ (W - 1))
    (hT : (TOT : ℤ) ≤ 2 ^ (W - 1)) (hwin : Win W 7) :
    XR W O tEnd B (wcostI tEnd) (fun tr X => tr = [] ∧
      VFr (fun i => 24 ≤ i ∧ i ≤ 26 ∨ i = 56) B X ∧
      (∀ t j, X.a t j = if t = aG ∧ j = 7 then (if TOT ≤ CUT then 1 else 0) else B.a t j) ∧
      X.e = B.e ∧ X.v gFP = ((SB + K + 1 : ℕ) : ℤ)) := by
  refine spi_wp_ok hW tEnd _ B ?_
  simp (config := {decide := true}) only [tEnd, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ISt.seta_v, ISt.seta_e, h0, h21, h17, h20, h3, if_true, if_false, gFP, true_and, and_true]
  have h7 : Int.toNat 7 = 7 := rfl
  rw [h7]
  refine ⟨spi_InR_of_nn' hC hT, fun hlt => ⟨hwin, ?_, ?_, by push_cast; ring⟩,
    fun hlt => ⟨hwin, ?_, ?_, by push_cast; ring⟩⟩
  · repeat (first | exact VFr.refl _ _ | refine VFr.setv ?_ _ _ (by decide) |
      refine VFr.seta ?_ _ _ _)
  · intro t j; simp only [ISt.seta_a, ISt.setv_a]
    split_ifs <;> first | rfl | omega
  · repeat (first | exact VFr.refl _ _ | refine VFr.setv ?_ _ _ (by decide) |
      refine VFr.seta ?_ _ _ _)
  · intro t j; simp only [ISt.seta_a, ISt.setv_a, h0]
    split_ifs <;> first | rfl | omega

end steps

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

theorem spt_bnd {W : ℕ} {G : IntegerInput} {FP : ℕ} (hV : ValB W G FP) (z : ℕ)
    (hz : z ≤ 51 * (G.n + G.arcs.length + tcap G + 2) ^ 4) : (z : ℤ) < 2 ^ (W - 1) := by
  unfold ValB at hV
  generalize G.n + G.arcs.length + tcap G + 2 = X at hV hz
  have h1 : X ^ 4 ≤ X ^ 6 := by
    rcases Nat.eq_zero_or_pos X with h | h
    · subst h; simp
    · exact Nat.pow_le_pow_right h (by norm_num)
  have h2 : 51 * X ^ 6 ≤ 2 ^ 20 * (FP + 1) * X ^ 6 := by
    apply Nat.mul_le_mul_right
    have : 2 ^ 20 ≤ 2 ^ 20 * (FP + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have : (51 : ℕ) ≤ 2 ^ 20 := by norm_num
    omega
  have : z < 2 ^ (W - 1) := by
    have : 2 ^ 20 * (FP + 1) * X ^ 6 < 2 ^ (W - 1) := hV
    nlinarith
  exact_mod_cast this

theorem spt_icut_le (as : List IntegerArc) (X : Finset ℕ) :
    icut as X ≤ (as.map IntegerArc.capacity).sum := by
  unfold icut
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have : (if a.tail ∉ X ∧ a.head ∈ X then a.capacity else 0) ≤ a.capacity := by
      split_ifs <;> omega
    omega

theorem spt_capsum_scl (D : ℕ) (as : List IntegerArc) :
    ((as.map (scl D)).map IntegerArc.capacity).sum = D * (as.map IntegerArc.capacity).sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, scl]; ring

theorem spt_testD_eq (n d : ℕ) : testD n d = (3 + ceilLog₂ n) * d * d * 12 := by
  unfold testD terminalCoefficient; ring

section
variable (Gp : IntegerInput) (r : ℕ) (S : Finset ℕ) (d L : ℕ)

theorem spt_sk_snk (hr : r < Gp.n) (x : ℕ) (hx : x < rankI (regionS Gp.n r S) Gp.n) :
    sk (rankI (regionS Gp.n r S) Gp.n + 1) L (bRoot Gp r S []).ph (amass Gp r) x = snk Gp r S L x := by
  simp only [sk, snk, spt_bRoot_ph_lt Gp r S [] hr x hx]

theorem spt_map_sk (hr : r < Gp.n) :
    (List.range (rankI (regionS Gp.n r S) Gp.n)).map
      (sk (rankI (regionS Gp.n r S) Gp.n + 1) L (bRoot Gp r S []).ph (amass Gp r)) =
    (List.range (rankI (regionS Gp.n r S) Gp.n)).map (snk Gp r S L) :=
  List.map_congr_left (fun x hx => spt_sk_snk Gp r S L hr x (List.mem_range.1 hx))

theorem spt_qblk_eq (hr : r < Gp.n) : qblk (testQ Gp r S d L) =
    [((rankI (regionS Gp.n r S) Gp.n + 1 + 1 : ℕ) : ℤ),
      (((bRoot Gp r S []).arcs.length + rankI (regionS Gp.n r S) Gp.n : ℕ) : ℤ),
      ((rankI (regionS Gp.n r S) Gp.n : ℕ) : ℤ), ((rankI (regionS Gp.n r S) Gp.n + 1 : ℕ) : ℤ)] ++
    ((bRoot Gp r S []).arcs.map (scl (testD Gp.n d))).flatMap tri ++
    ((List.range (rankI (regionS Gp.n r S) Gp.n)).map
      (sk (rankI (regionS Gp.n r S) Gp.n + 1) L (bRoot Gp r S []).ph (amass Gp r))).flatMap tri := by
  rw [spt_map_sk Gp r S L hr, List.append_assoc, ← List.flatMap_append, ← spt_testQ_arcs Gp r S d L hr]
  unfold qblk
  rw [spt_testQ_n, spt_testQ_src, spt_testQ_snk, spt_testQ_arcs Gp r S d L hr]
  simp; ring

theorem spt_tot_eq (hr : r < Gp.n) : testTotal Gp r S L =
    ((List.range (rankI (regionS Gp.n r S) Gp.n)).map (fun x =>
      (sk (rankI (regionS Gp.n r S) Gp.n + 1) L (bRoot Gp r S []).ph (amass Gp r) x).capacity)).sum := by
  rw [spt_testTotal Gp r S L hr]
  congr 1
  exact List.map_congr_left (fun x hx => by rw [spt_sk_snk Gp r S L hr x (List.mem_range.1 hx)])

end

theorem spt_test_capsum (G : IntegerInput) (r : ℕ) (S : Finset ℕ) (d L : ℕ) (hr : r < G.n)
    (hd : d ≤ G.n) (hl : ceilLog₂ G.n ≤ G.n) (hL : L ≤ 2 ^ (nScales (prepG G r))) :
    ((testQ (prepG G r) r S d L).graph.arcs.map IntegerArc.capacity).sum ≤
      51 * (G.n + G.arcs.length + tcap G + 2) ^ 4 ∧
    testTotal (prepG G r) r S L ≤ 51 * (G.n + G.arcs.length + tcap G + 2) ^ 4 := by
  have hr' : r < (prepG G r).n := hr
  rw [spt_testQ_arcs _ r S d L hr', List.map_append, List.sum_append, spt_capsum_scl]
  have htot : ((List.range (rankI (regionS (prepG G r).n r S) (prepG G r).n)).map
      (snk (prepG G r) r S L)).map IntegerArc.capacity =
      (List.range (rankI (regionS (prepG G r).n r S) (prepG G r).n)).map
        (fun x => (snk (prepG G r) r S L x).capacity) := by rw [List.map_map]; rfl
  rw [htot, ← spt_testTotal _ r S L hr']
  generalize hX : G.n + G.arcs.length + tcap G + 2 = X
  have hT : tcap (prepG G r) ≤ tcap G := SPP.spp_tcap G r
  have hnX : G.n + 2 ≤ X := by omega
  have hTX : tcap (prepG G r) + 2 ≤ X := by omega

  have hS1 : ((bRoot (prepG G r) r S []).arcs.map IntegerArc.capacity).sum ≤ X := by
    rw [spt_bRoot_arcs']
    have := spt_cap_sum_le (prepG G r).arcs (arcP (regionS (prepG G r).n r S) (prepG G r).n)
      (arcG (regionS (prepG G r).n r S) (prepG G r).n (rankI (regionS (prepG G r).n r S)
        (prepG G r).n)) (fun e => rfl)
    unfold tcap at hTX
    omega

  have hD : testD (prepG G r).n d ≤ 48 * X ^ 3 := by
    rw [spt_testD_eq]
    have h1 : 3 + ceilLog₂ (prepG G r).n ≤ 4 * X := by
      show 3 + ceilLog₂ G.n ≤ 4 * X; omega
    have h2 : d ≤ X := by omega
    calc (3 + ceilLog₂ (prepG G r).n) * d * d * 12 ≤ (4 * X) * X * X * 12 := by gcongr
      _ = 48 * X ^ 3 := by ring

  have hLT : L ≤ 2 * tcap (prepG G r) + 1 := spt_L_le _ L hL
  have htt : testTotal (prepG G r) r S L ≤ 3 * X ^ 3 := by
    rw [spt_testTotal _ r S L hr']
    have hle : ∀ y ∈ (List.range (rankI (regionS (prepG G r).n r S) (prepG G r).n)).map
        (fun x => (snk (prepG G r) r S L x).capacity), y ≤ 3 * X ^ 2 := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      simp only [snk]
      have ha := spt_amass_le (prepG G r) r ((listOf (prepG G r).n (regionS (prepG G r).n r S)).getD x 0)
      have ha' : amass (prepG G r) r ((listOf (prepG G r).n (regionS (prepG G r).n r S)).getD x 0) ≤ X := by
        have : (prepG G r).n = G.n := rfl
        omega
      have hL' : L ≤ 3 * X := by omega
      calc L * _ ≤ (3 * X) * X := Nat.mul_le_mul hL' ha'
        _ = 3 * X ^ 2 := by ring
    have := List.sum_le_card_nsmul _ _ hle
    rw [List.length_map, List.length_range, smul_eq_mul] at this
    have hnB : rankI (regionS (prepG G r).n r S) (prepG G r).n ≤ X := by
      have := spt_rank_le (regionS (prepG G r).n r S) (prepG G r).n
      have : (prepG G r).n = G.n := rfl
      omega
    calc _ ≤ _ := this
      _ ≤ X * (3 * X ^ 2) := Nat.mul_le_mul_right _ hnB
      _ = 3 * X ^ 3 := by ring
  have hX1 : 1 ≤ X := by omega
  have h34 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hDS : testD (prepG G r).n d * ((bRoot (prepG G r) r S []).arcs.map
      IntegerArc.capacity).sum ≤ 48 * X ^ 4 := by
    calc _ ≤ 48 * X ^ 3 * X := Nat.mul_le_mul hD hS1
      _ = 48 * X ^ 4 := by ring
  constructor <;> omega

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

section steps
variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spt_tpre (hW : 1 ≤ W) (B : ISt) :
    XR W O tPre B (wcostI tPre) (fun tr X => tr = [] ∧ X = B.setv 19 (B.v 14)) :=
  spi_wp_ok hW tPre _ B rfl

theorem spt_tpost (hW : 1 ≤ W) (B : ISt) (q rb mQ : ℕ) (h13 : B.v 13 = q) (h19 : B.v 19 = rb)
    (h18 : B.v 18 = mQ) :
    XR W O tPost B (wcostI tPost) (fun tr X => tr = [] ∧ X.v 20 = ((rb + mQ : ℕ) : ℤ) ∧
      X.v 21 = 0 ∧ X.v 15 = ((q + 4 : ℕ) : ℤ) ∧
      VFr (fun i => i = 15 ∨ i = 20 ∨ i = 21 ∨ i = 24) B X ∧ X.a = B.a ∧ X.e = B.e) := by
  refine spi_wp_ok hW tPost _ B ?_
  simp (config := {decide := true}) only [tPost, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    h13, h19, h18, if_true, if_false, true_and, and_true]
  refine ⟨by push_cast; ring, by push_cast; ring, ?_⟩
  repeat (first | exact VFr.refl _ _ | refine VFr.setv ?_ _ _ (by decide))

end steps

theorem spt_wEI_lo (e : ℕ → ℤ) (b : ℕ) (Q : IntegerQuery) (Ans : IntegerAnswer) (a : ℕ)
    (ha : a < b ∨ b + Q.graph.arcs.length + Q.graph.n ≤ a) : writeEI e b Q Ans a = e a := by
  unfold writeEI; rw [if_neg (by omega), if_neg (by omega)]

theorem spt_wEI_bit (e : ℕ → ℤ) (b : ℕ) (Q : IntegerQuery) (Ans : IntegerAnswer) (u : ℕ)
    (hu : u < Q.graph.n) :
    writeEI e b Q Ans (u + (b + Q.graph.arcs.length)) = if u ∈ Ans.shore then 1 else 0 := by
  unfold writeEI; rw [if_neg (by omega), if_pos (by omega)]
  congr 2; omega

theorem spt_qblk_bnd (Q : IntegerQuery) (B : ℤ) (hn : (Q.graph.n : ℤ) < B)
    (hm : (Q.graph.arcs.length : ℤ) < B) (hs : (Q.source : ℤ) < B) (ht : (Q.sink : ℤ) < B)
    (hv : ∀ e ∈ Q.graph.arcs, (e.tail : ℤ) < B ∧ (e.head : ℤ) < B ∧ (e.capacity : ℤ) < B) :
    ∀ z ∈ qblk Q, z < B := by
  intro z hz
  simp only [qblk, List.mem_append, List.mem_cons, List.mem_flatMap, tri] at hz
  rcases hz with hz | ⟨e, he, hz⟩
  · rcases hz with rfl | rfl | rfl | rfl | hz
    · exact hn
    · exact hm
    · exact hs
    · exact ht
    · simp at hz
  · obtain ⟨h1, h2, h3⟩ := hv e he
    rcases hz with rfl | rfl | rfl | hz
    · exact h1
    · exact h2
    · exact h3
    · simp at hz

def testCost (n m nB fc : ℕ) : ℕ := wcostI tSetup + ((8 * n + 5) + (wcostI tHdr +
  ((∑ k ∈ Finset.range m, (30 + 7) + 10) + ((∑ k ∈ Finset.range nB, (60 + 7) + 10) +
  (wcostI tPre + (fc + (wcostI tPost + ((∑ k ∈ Finset.range (m + nB), (30 + 7) + 10) +
  (wcostI tEnd + 0)))))))))

theorem spt_testCost (n m nB fc M : ℕ) (hm : m ≤ M) (hnB : nB ≤ n)
    (hfc : fc ≤ 4 + 4 * (m + nB) + 2 * (nB + 2)) : testCost n m nB fc ≤ 1000 * (n + M + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := spt_tcosts
  unfold testCost
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

theorem spt_qblk_get (Q : IntegerQuery) (i j : ℕ) (hi : i < Q.graph.arcs.length) (hj : j < 3) :
    (qblk Q).getD (4 + (3 * i + j)) 0 = (tri (Q.graph.arcs.getD i default)).getD j 0 := by
  unfold qblk
  rw [spt_gB (by simp), show 4 + (3 * i + j) - List.length [(Q.graph.n : ℤ),
    (Q.graph.arcs.length : ℤ), (Q.source : ℤ), (Q.sink : ℤ)] = 3 * i + j by simp,
    spt_tri_get _ _ _ hi hj]

theorem spt_qblk_len (Q : IntegerQuery) : (qblk Q).length = 4 + 3 * Q.graph.arcs.length := by
  simp only [qblk, List.length_append, List.length_cons, List.length_nil, spt_tri_len]

section steps
variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spt_test_tail (hW : 1 ≤ W) (A A5 : ISt) (q nB TOT FPb : ℕ) (Q : IntegerQuery)
    (hFPb : ∀ a, a ≤ FPb → (a : ℤ) < 2 ^ (W - 1)) (hwin7 : Win W 7)
    (hroom : q + (qblk Q).length + Q.graph.arcs.length + nB + 2 ≤ FPb)
    (h5W : Wrote A5 A q (qblk Q)) (h5_14 : A5.v 14 = ((q + (qblk Q).length : ℕ) : ℤ))
    (h5_13 : A5.v 13 = q) (h5_18 : A5.v 18 = Q.graph.arcs.length) (h5_17 : A5.v 17 = TOT)
    (h5_0 : A5.v 0 = 1) (h5_3 : A5.v 3 = ((nB + 1 : ℕ) : ℤ))
    (hQn : Q.graph.n = nB + 2) (hval : Q.Valid) (hb : ∀ z ∈ qblk Q, z < 2 ^ (W - 1))
    (hC : ((icut Q.graph.arcs (O Q).shore : ℕ) : ℤ) < 2 ^ (W - 1))
    (hT : (TOT : ℤ) ≤ 2 ^ (W - 1)) :
    XR W O (seqs [tPre, .flow 13 19, tPost, hfor 22 23 18 0 tB3, tEnd]) A5
      (wcostI tPre + (flowCost Q + (wcostI tPost +
        ((∑ k ∈ Finset.range Q.graph.arcs.length, (30 + 7) + 10) + (wcostI tEnd + 0)))))
      (fun tr A10 => tr = [Q] ∧ (∀ x : Fin NV, 26 < x.val → x.val ≠ 56 → A10.v x = A5.v x) ∧
        A10.v gFP = ((q + (qblk Q).length + Q.graph.arcs.length + nB + 2 : ℕ) : ℤ) ∧
        (∀ t j, A10.a t j = if t = aG ∧ j = 7 then
          (if TOT ≤ icut Q.graph.arcs (O Q).shore then 1 else 0) else A5.a t j) ∧
        (∀ j, j < q → A10.e j = A.e j) ∧
        (∀ j, q + (qblk Q).length + Q.graph.arcs.length + nB + 2 ≤ j → A10.e j = A.e j)) := by
  have hQl := spt_qblk_len Q
  set RB := q + (qblk Q).length with hRBd
  set mQ := Q.graph.arcs.length with hmQ
  refine XR.seqs_cons0 (spt_tpre hW A5) (fun A6 hA6 => ?_)
  obtain ⟨-, rfl⟩ := hA6
  refine XR.seqs_cons (spt_tflow (A5.setv 19 (A5.v 14)) q RB Q
    (by rw [ISt.setv_v, if_neg (by decide), h5_13])
    (by rw [ISt.setv_v, if_pos rfl, h5_14]) (hFPb _ (by omega)) (hFPb _ (by omega))
    (fun i hi => spt_wrote_get h5W i hi) hb hval) (fun tr1 A7 hA7 => ?_)
  obtain ⟨rfl, hA7⟩ := hA7
  have h7v : ∀ x : Fin NV, x ≠ 19 → A7.v x = A5.v x := fun x hx => by
    rw [hA7]; show (A5.setv 19 (A5.v 14)).v x = _; rw [ISt.setv_v, if_neg hx]
  have h7a : A7.a = A5.a := by rw [hA7]; rfl
  have h7e : A7.e = writeEI A5.e RB Q (O Q) := by rw [hA7]; rfl
  have h7_19 : A7.v 19 = (RB : ℤ) := by
    rw [hA7]; show (A5.setv 19 (A5.v 14)).v 19 = _; rw [ISt.setv_v, if_pos rfl, h5_14]
  refine XR.seqs_cons0 (spt_tpost hW A7 q RB mQ
    (by rw [h7v 13 (by decide), h5_13]) h7_19 (by rw [h7v 18 (by decide), h5_18]))
    (fun A8 hA8 => ?_)
  obtain ⟨h8_20, h8_21, h8_15, h8F, h8A, h8E⟩ := hA8
  refine XR.seqs_cons0 (spt_tB3 hW A8 q (RB + mQ) (nB + 2) Q.graph.arcs (O Q).shore
    (hFPb _ (by omega)).le (hFPb _ (by omega)) (hFPb _ (by omega))
    (by rw [h8F 0 (by decide), h7v 0 (by decide), h5_0])
    (by rw [h8F 18 (by decide), h7v 18 (by decide), h5_18]) h8_15 h8_20 h8_21
    (fun i hi => by
      have g : ∀ j, j < 3 → A8.e (q + 4 + 3 * i + j) =
          (tri (Q.graph.arcs.getD i default)).getD j 0 := fun j hj => by
        rw [h8E, h7e, spt_wEI_lo _ _ _ _ _ (Or.inl (by omega)),
          show q + 4 + 3 * i + j = q + (4 + (3 * i + j)) by ring,
          spt_wrote_get h5W _ (by omega), spt_qblk_get Q i j hi hj]
      have g0 := g 0 (by decide)
      have g1 := g 1 (by decide)
      have g2 := g 2 (by decide)
      simp only [add_zero, tri] at g0 g1 g2
      exact ⟨g0, g1, g2⟩)
    (fun e he => by
      obtain ⟨ht, hh⟩ := hval.1.2 e he
      rw [hQn] at ht hh; exact ⟨ht, hh⟩)
    (fun u hu => by
      rw [h8E, h7e]
      exact spt_wEI_bit _ _ _ _ u (by rw [hQn]; exact hu)))
    (fun A9 hA9 => ?_)
  obtain ⟨h9F, h9A, h9E, h9_21⟩ := hA9
  refine XR.seqs_cons0 (spt_tend hW A9 (icut Q.graph.arcs (O Q).shore) TOT (RB + mQ) (nB + 1)
    (by rw [h9F 0 (by decide), h8F 0 (by decide), h7v 0 (by decide), h5_0]) h9_21
    (by rw [h9F 17 (by decide), h8F 17 (by decide), h7v 17 (by decide), h5_17])
    (by rw [h9F 20 (by decide), h8_20])
    (by rw [h9F 3 (by decide), h8F 3 (by decide), h7v 3 (by decide), h5_3]) hC hT hwin7)
    (fun A10 hA10 => ?_)
  obtain ⟨h10F, h10A, h10E, h10_FP⟩ := hA10
  have hE10 : A10.e = writeEI A5.e RB Q (O Q) := by rw [h10E, h9E, h8E, h7e]
  refine XR.skip' ⟨by simp, fun x hx hx56 => ?_, ?_, fun t j => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hx19 : x ≠ 19 := by rintro rfl; revert hx; decide
    rw [h10F x (by omega), h9F x (by simp only [chB3]; omega), h8F x (by omega), h7v x hx19]
  · rw [h10_FP]; congr 1
  · rw [h10A, h9A, h8A, h7a]
  · rw [hE10, spt_wEI_lo _ _ _ _ _ (Or.inl (by omega)), spt_wrote_out h5W _ (Or.inl hj)]
  · rw [hE10, spt_wEI_lo _ _ _ _ _ (Or.inr (by rw [hQn]; omega)),
      spt_wrote_out h5W _ (Or.inr (by omega))]

end steps

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

set_option maxHeartbeats 2000000 in
theorem spt_test_main : TestSpec testProg := by
  refine ⟨1000, ?_⟩
  intro W O G r L d S A hG hr hO hreach hGp hFr hLv hdv hL1 hd1 hdn hS hsz hp0 hnd hLs hV
  obtain ⟨hW, hwin, haddr, -⟩ := spt_valb hV
  have hmsz : msz (prepG G r) = G.n + (prepG G r).arcs.length := rfl
  have hpv : A.v gFP = ((fpOf A : ℕ) : ℤ) := (Int.toNat_of_nonneg hFr.1).symm
  have hr' : r < (prepG G r).n := hr

  have hnB := spt_rank_le (regionS G.n r S) G.n
  have hmle : (bRoot (prepG G r) r S []).arcs.length ≤ (prepG G r).arcs.length := by
    rw [spt_bRoot_arcs', List.length_map]; exact List.length_filter_le _ _
  generalize hnBd : rankI (regionS G.n r S) G.n = nB at hnB
  generalize hmd : (bRoot (prepG G r) r S []).arcs.length = m at hmle
  generalize hpd : (A.a aG sP0).toNat = p at hsz hnd
  have hpv6 : A.a aG 6 = (p : ℤ) := by rw [← hpd]; exact (Int.toNat_of_nonneg hp0).symm
  have hsz' : p + (5 + 3 * m + nB + 1) ≤ fpOf A := by
    have : nodeSz (bRoot (prepG G r) r S []) = 5 + 3 * m + 0 + (nB + 1) := by
      unfold nodeSz; rw [hmd, spt_bRoot_J_nil, spt_bRoot_k]; rw [← hnBd]; rfl
    omega
  have hFPb : ∀ a, a ≤ fpOf A + 1000 * (G.n + (prepG G r).arcs.length + 1) → (a : ℤ) < 2 ^ (W - 1) :=
    fun a ha => haddr a (by rw [hmsz]; exact ha)
  have hWb : ∀ a, a ≤ fpOf A + 1000 * (G.n + (prepG G r).arcs.length + 1) → Win W a :=
    fun a ha => hwin a (by rw [hmsz]; exact ha)
  have hn1 : 1 ≤ G.n := by omega

  have hk : A.e p = ((nB + 1 : ℕ) : ℤ) := by
    have := hnd.hk; rw [spt_bRoot_k] at this; rw [this]; rw [← hnBd]; rfl
  have hm : A.e (p + 1) = (m : ℤ) := by rw [hnd.hm, hmd]
  have hrt : A.e (p + 1 + 1) = (nB : ℤ) := by
    have := hnd.hrt; rw [spt_bRoot_rt] at this; rw [show p + 1 + 1 = p + 2 by ring, this, ← hnBd]; rfl
  refine XR.mono (c := testCost G.n m nB (flowCost (testQ (prepG G r) r S d L))) ?_
    (by
      have := spt_testCost G.n m nB (flowCost (testQ (prepG G r) r S d L))
        (prepG G r).arcs.length hmle (by omega) (by
          unfold flowCost
          rw [spt_testQ_arcs _ r S d L hr', spt_testQ_n]
          simp only [List.length_append, List.length_map, List.length_range]
          rw [hmd]; show _ ≤ 4 + 4 * (m + nB) + 2 * (nB + 2); rw [← hnBd]; rfl)
      rw [hmsz]; omega) (fun _ _ h => h)
  unfold testProg testCost
  refine XR.seqs_cons0 (spt_tsetup hW A G.n p (nB + 1) m nB L d hGp.hn hpv6 hk hm hrt hLv hdv
    (hWb 6 (by omega)) (hFPb _ (by omega))) (fun A1 hA1 => ?_)
  obtain ⟨h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, h1_11, h1F, h1A,
    h1E⟩ := hA1
  refine XR.seqs_cons0 (spt_tlog hW A1 G.n hn1 (by have := hFPb (2 * G.n) (by omega); push_cast at this; exact this)
    h1_0 h1_1 h1_9 h1_10 h1_11) (fun A2 hA2 => ?_)
  obtain ⟨h2F, h2A, h2E, h2_9, hlog⟩ := hA2
  have r2 : ∀ x : Fin NV, x.val < 9 ∨ 11 < x.val → A2.v x = A1.v x := fun x hx => h2F x (by
    simp only [chG]; omega)
  refine XR.seqs_cons0 (spt_thdr hW A2 A p (fpOf A) nB m d (ceilLog₂ G.n)
    (by rw [r2 0 (by decide), h1_0]) (by rw [r2 2 (by decide), h1_2])
    (by rw [r2 3 (by decide), h1_3]) (by rw [r2 4 (by decide), h1_4])
    (by rw [r2 5 (by decide), h1_5]) (by rw [r2 7 (by decide), h1_7]) h2_9
    (by rw [show gFP = (56 : Fin NV) from rfl, r2 56 (by decide), h1F 56 (by decide)]; exact hpv)
    (by rw [h2E, h1E]) (hFPb _ (by omega))) (fun A3 hA3 => ?_)
  obtain ⟨h3F, h3A, h3W, h3_12, h3_13, h3_14, h3_15, h3_16, h3_17, h3_18⟩ := hA3
  have r3 : ∀ x : Fin NV, x.val < 9 ∨ 25 < x.val → A3.v x = A1.v x := fun x hx => by
    rw [h3F x (by omega), r2 x (by omega)]
  set H : List ℤ := [((nB + 1 + 1 : ℕ) : ℤ), ((m + nB : ℕ) : ℤ), (nB : ℤ), ((nB + 1 : ℕ) : ℤ)]
    with hHd
  have hHl : H.length = 4 := rfl
  set D := (3 + ceilLog₂ G.n) * d * d * 12 with hDd
  rw [show (∑ k ∈ Finset.range m, (30 + 7) + 10) =
    ∑ k ∈ Finset.range (bRoot (prepG G r) r S []).arcs.length, (30 + 7) + 10 by rw [hmd]]
  refine XR.seqs_cons0 (spt_tB1 hW A3 A p (fpOf A) D (bRoot (prepG G r) r S []).arcs H
    (by rw [hmd]; exact (hFPb m (by omega)).le)
    (fun a ha => hFPb a (by rw [hHl, hmd] at ha; omega)) (by rw [hmd]; omega)
    (by rw [r3 0 (by decide), h1_0]) (by rw [r3 4 (by decide), h1_4, hmd]) h3_12
    (by rw [h3_14, hHl]) h3_15
    (fun i hi => by
      obtain ⟨a1, a2, a3⟩ := hnd.harc i hi
      refine ⟨a1, ?_, ?_⟩
      · rw [show p + 4 + 3 * i + 1 = p + 5 + 3 * i by ring, a2]
      · rw [show p + 4 + 3 * i + 1 + 1 = p + 6 + 3 * i by ring, a3]) h3W)
    (fun A4 hA4 => ?_)
  obtain ⟨h4F, h4A, h4W, h4_14⟩ := hA4
  rw [hmd] at h4_14
  have r4 : ∀ x : Fin NV, x.val < 9 ∨ 26 < x.val → A4.v x = A1.v x := fun x hx => by
    rw [h4F x (by simp only [chB1]; omega), r3 x (by omega)]
  set L1 := H ++ ((bRoot (prepG G r) r S []).arcs.map (scl D)).flatMap tri with hL1d
  have hL1l : L1.length = 4 + 3 * m := by
    rw [hL1d, List.length_append, hHl, spt_tri_len, List.length_map, hmd]
  have hA4a : A4.a = A.a := by rw [h4A, h3A, h2A, h1A]
  refine XR.seqs_cons0 (spt_tB2 hW A4 A (p + 3 * m + 5) (fpOf A) nB G.n (nB + 1) L
    (bRoot (prepG G r) r S []).ph (amass (prepG G r) r) L1
    (hFPb nB (by omega)).le (fun k hk => hWb k (by omega))
    (fun a ha => hFPb a (by rw [hL1l] at ha; omega)) (by omega)
    (by rw [r4 0 (by decide), h1_0]) (by rw [r4 3 (by decide), h1_3])
    (by rw [r4 6 (by decide), h1_6]) (by rw [r4 8 (by decide), h1_8])
    (by rw [h4F 16 (by decide), h3_16]) (by rw [h4F 17 (by decide), h3_17])
    (by rw [h4_14, hL1l, hHl]; congr 1; omega)
    (fun x hx => by
      have hx' : x < rankI (regionS (prepG G r).n r S) (prepG G r).n := by
        show x < rankI (regionS G.n r S) G.n; rw [hnBd]; exact hx
      have a1 := hnd.hph x (by rw [spt_bRoot_k]; omega)
      rw [hmd, spt_bRoot_J_nil, List.length_nil, add_zero] at a1
      refine ⟨by rw [show p + 3 * m + 5 + x = p + 5 + 3 * m + x by ring, a1], ?_⟩
      rw [spt_bRoot_ph_lt _ r S [] hr' x hx']
      exact (spt_listOf_get_lt _ _ x (by rw [spt_listOf_len]; exact hx')).1)
    (fun v hv => by rw [hA4a]; exact hGp.hmass v hv) h4W)
    (fun A5 hA5 => ?_)
  obtain ⟨h5F, h5A, h5W, h5_14, h5_17⟩ := hA5
  have r5 : ∀ x : Fin NV, x.val < 9 ∨ 26 < x.val → A5.v x = A1.v x := fun x hx => by
    rw [h5F x (by simp only [chT]; omega), r4 x hx]

  have e1 : rankI (regionS (prepG G r).n r S) (prepG G r).n = nB := hnBd
  have eD : testD (prepG G r).n d = D := by rw [spt_testD_eq]; rfl
  have hQb : qblk (testQ (prepG G r) r S d L) = L1 ++
      ((List.range nB).map (sk (nB + 1) L (bRoot (prepG G r) r S []).ph
        (amass (prepG G r) r))).flatMap tri := by
    rw [spt_qblk_eq _ r S d L hr', e1, hmd, eD]
  have hQn : (testQ (prepG G r) r S d L).graph.n = nB + 2 := by rw [spt_testQ_n, e1]
  have hQm : (testQ (prepG G r) r S d L).graph.arcs.length = m + nB := by
    rw [spt_testQ_arcs _ r S d L hr']
    simp only [List.length_append, List.length_map, List.length_range]; rw [hmd, e1]
  have hQs : (testQ (prepG G r) r S d L).source = nB := by rw [spt_testQ_src, e1]
  have hQk : (testQ (prepG G r) r S d L).sink = nB + 1 := by rw [spt_testQ_snk, e1]
  have hval := spt_testQ_valid _ r S d L hr'
  have hcs := spt_test_capsum G r S d L hr hdn hlog hLs
  have hTOT : testTotal (prepG G r) r S L = ((List.range nB).map (fun x =>
      (sk (nB + 1) L (bRoot (prepG G r) r S []).ph (amass (prepG G r) r) x).capacity)).sum := by
    rw [spt_tot_eq _ r S L hr', e1]
  rw [← hTOT] at h5_17
  rw [← hQb] at h5W
  have hQl := spt_qblk_len (testQ (prepG G r) r S d L)
  rw [hQm] at hQl
  have h5_14' : A5.v 14 = ((fpOf A + (qblk (testQ (prepG G r) r S d L)).length : ℕ) : ℤ) := by
    rw [h5_14, hQl, hL1l]; congr 1; ring
  have hA5a : A5.a = A.a := by rw [h5A, hA4a]
  have hreg5 : ∀ x : Fin NV, 26 < x.val → A5.v x = A.v x := fun x hx => by
    rw [r5 x (Or.inr hx), h1F x (by omega)]
  have h5_13 : A5.v 13 = (fpOf A : ℤ) := by rw [h5F 13 (by decide), h4F 13 (by decide), h3_13]
  have h5_18 : A5.v 18 = (testQ (prepG G r) r S d L).graph.arcs.length := by
    rw [h5F 18 (by decide), h4F 18 (by decide), h3_18, hQm]
  have h5_0 : A5.v 0 = 1 := by rw [r5 0 (by decide), h1_0]
  have h5_3 : A5.v 3 = ((nB + 1 : ℕ) : ℤ) := by rw [r5 3 (by decide), h1_3]
  have hroom : fpOf A + (qblk (testQ (prepG G r) r S d L)).length +
      (testQ (prepG G r) r S d L).graph.arcs.length + nB + 2 + 2 * G.n + 10 ≤
      fpOf A + 1000 * (G.n + (prepG G r).arcs.length + 1) := by
    rw [hQl, hQm]; omega
  clear * - hW hFPb hWb hroom hQl hQm hQn hQs hQk hval hcs hV h5W h5_14' h5_13 h5_18 h5_17 h5_0
    h5_3 hreg5 hA5a hmsz hFr
  refine (spt_test_tail hW A A5 (fpOf A) nB (testTotal (prepG G r) r S L)
    (fpOf A + 1000 * (G.n + (prepG G r).arcs.length + 1)) (testQ (prepG G r) r S d L) hFPb
    (hWb 7 (by omega)) (by omega) h5W h5_14' h5_13 h5_18 h5_17 h5_0 h5_3 hQn hval
    (spt_qblk_bnd _ _ (by rw [hQn]; exact hFPb _ (by omega)) (by rw [hQm]; exact hFPb _ (by omega))
      (by rw [hQs]; exact hFPb _ (by omega)) (by rw [hQk]; exact hFPb _ (by omega))
      (fun e he => by
        obtain ⟨ht, hh⟩ := hval.1.2 e he
        rw [hQn] at ht hh
        have hc : e.capacity ≤ 51 * (G.n + G.arcs.length + tcap G + 2) ^ 4 :=
          (List.le_sum_of_mem (List.mem_map_of_mem he)).trans hcs.1
        exact ⟨hFPb _ (by omega), hFPb _ (by omega), spt_bnd hV _ hc⟩))
    (spt_bnd hV _ ((spt_icut_le _ _).trans hcs.1)) (spt_bnd hV _ hcs.2).le).mono
    (le_of_eq (by rw [hQm])) (fun tr A10 h => ?_)
  obtain ⟨rfl, hregs, hfp, harr, hlo, hhi⟩ := h
  have hfp' : fpOf A10 = fpOf A + (qblk (testQ (prepG G r) r S d L)).length +
      (testQ (prepG G r) r S d L).graph.arcs.length + nB + 2 := by
    show (A10.v gFP).toNat = _; rw [hfp, Int.toNat_natCast]
  have hR : ∀ x : Fin NV, 56 < x.val → A10.v x = A.v x := fun x hx => by
    rw [hregs x (by omega) (by omega), hreg5 x (by omega)]
  have hAr : ∀ t : Fin NA, t ≠ aG → A10.a t = A.a t := fun t ht => by
    funext j; rw [harr, if_neg (fun h => ht h.1), hA5a]
  rw [hQl, hQm] at hfp'
  refine ⟨rfl, ⟨by omega, ?_, ?_, hR _ (by decide), hR _ (by decide), hR _ (by decide),
    hR _ (by decide), hAr _ (by decide), hAr _ (by decide)⟩, ⟨?_, fun j hj => ?_⟩, by rw [hmsz]; omega,
    fun j hj => hlo j hj, hAr _ (by decide), hR _ (by decide), hR _ (by decide), hR _ (by decide),
    fun s hs => ?_, ?_⟩
  · rintro t (rfl | rfl | rfl | rfl) <;> exact hAr _ (by decide)
  · intro s hs; rw [harr, if_neg (by rintro ⟨-, h⟩; omega), hA5a]
  · rw [hfp]; exact Int.natCast_nonneg _
  · rw [hhi j (by rw [hQl, hQm]; omega)]; exact hFr.2 j (by omega)
  · rw [harr, if_neg (by rintro ⟨-, h⟩; exact hs h), hA5a]
  · rw [harr, if_pos ⟨rfl, rfl⟩]

end ChenCapacityTerminals.Exact.SPI.SPT


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPT

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP

theorem spt_root_final : RootSpec rootProg := spt_root_main

theorem spt_test_final : TestSpec testProg := spt_test_main

end ChenCapacityTerminals.Exact.SPI.SPT


end


