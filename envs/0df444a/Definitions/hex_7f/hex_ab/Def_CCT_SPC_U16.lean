-- Prove2me | Definitions.hex_7f.hex_ab.Def_CCT_SPC_U16
-- name    : CCT_SPC_U16
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:19:56.856977+00:00
-- url     : https://prove2.me/theorems/7fabc5ce-e5d6-5772-944f-b1a8eb5391de
-- title:
--   Schedule-and-packing word program, support unit 16
-- statement:
--   Support unit 16 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPX16`, `SPX17`, `SPX18`, `SPX19`, `SPX20`, `SPX21` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_5f.hex_7e.Def_CCT_SPC_U15

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def chA (S : Finset ℕ) (k bsz : ℕ) (l : List IntegerArc) : List IntegerArc :=
  (l.filter (fun e => e.head ∈ S ∧ e.head < k)).map (fun e =>
    ⟨if e.tail ∈ S ∧ e.tail < k then rankI S e.tail else bsz, rankI S e.head, e.capacity⟩)

def chJ (S : Finset ℕ) (k : ℕ) (H : List ℕ) : List ℕ :=
  (H.filter (fun t => t ∈ S ∧ t < k)).map (rankI S)

theorem spx_child_eq (nd : INode) (H : List ℕ) (S : Finset ℕ) :
    nd.child H S = ⟨rankI S nd.k + 1, rankI S nd.k, chA S nd.k (rankI S nd.k) nd.arcs,
      chJ S nd.k H, plOf S nd.ph nd.k ++ [nd.ph nd.rt]⟩ := rfl

theorem spx_chA_snoc (S : Finset ℕ) (k bsz : ℕ) (l : List IntegerArc) (a : IntegerArc) :
    chA S k bsz (l ++ [a]) = chA S k bsz l ++ (if a.head ∈ S ∧ a.head < k then
      [⟨if a.tail ∈ S ∧ a.tail < k then rankI S a.tail else bsz, rankI S a.head, a.capacity⟩] else []) := by
  unfold chA; rw [List.filter_append, List.map_append]
  by_cases h : a.head ∈ S ∧ a.head < k <;> simp [h]

theorem spx_chJ_snoc (S : Finset ℕ) (k : ℕ) (l : List ℕ) (t : ℕ) :
    chJ S k (l ++ [t]) = chJ S k l ++ (if t ∈ S ∧ t < k then [rankI S t] else []) := by
  unfold chJ; rw [List.filter_append, List.map_append]
  by_cases h : t ∈ S ∧ t < k <;> simp [h]

theorem spx_chA_length_le (S : Finset ℕ) (k bsz : ℕ) (l : List IntegerArc) :
    (chA S k bsz l).length ≤ l.length := by
  unfold chA; simp only [List.length_map]; exact List.length_filter_le _ _

theorem spx_chJ_length_le (S : Finset ℕ) (k : ℕ) (l : List ℕ) : (chJ S k l).length ≤ l.length := by
  unfold chJ; simp only [List.length_map]; exact List.length_filter_le _ _

theorem spx_caLoop (K : ℕ) (hK : KB W K) (A : ISt) (p cb : ℕ) (nd : INode) (S : Finset ℕ)
    (h0 : A.v 0 = 1) (h11 : A.v 11 = nd.arcs.length) (h26 : A.v 26 = ((p + 4 : ℕ) : ℤ))
    (h5 : A.v 5 = ((cb + 4 : ℕ) : ℤ)) (h34 : A.v 34 = (rankI S nd.k : ℤ)) (h37 : A.v 37 = 0)
    (hN : NodeAtI A p nd)
    (hbits : ∀ y < nd.k, A.a 22 y = if y ∈ S then 1 else 0)
    (hrk : ∀ y < nd.k, A.a 23 y = (rankI S y : ℤ))
    (hend : ∀ e ∈ nd.arcs, e.tail < nd.k ∧ e.head < nd.k)
    (hpc : p + nodeSz nd ≤ cb) (hcK : cb + 4 + 3 * nd.arcs.length + 3 ≤ K) :
    XN W O (sfor 20 21 11 0 caB) A (nd.arcs.length * 207 + 20) (fun B =>
      B.v 5 = ((cb + 4 + 3 * (chA S nd.k (rankI S nd.k) nd.arcs).length : ℕ) : ℤ) ∧
      B.v 37 = ((chA S nd.k (rankI S nd.k) nd.arcs).length : ℤ) ∧
      ArcsAt B.e (cb + 4) (chA S nd.k (rankI S nd.k) nd.arcs) ∧
      (∀ b, (b < cb + 4 ∨ cb + 4 + 3 * (chA S nd.k (rankI S nd.k) nd.arcs).length ≤ b) → B.e b = A.e b) ∧
      (∀ z, z ∉ wv (sfor 20 21 11 0 caB) → B.v z = A.v z) ∧ B.a = A.a) := by
  have hsz := hpc; unfold nodeSz at hsz
  set bsz := rankI S nd.k
  have L := sfor_frame (W := W) (O := O) 20 21 11 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) caB (by decide) (by decide) (by decide) (by decide) nd.arcs.length 200
    (fun j C => C.v 26 = ((p + 4 + 3 * j : ℕ) : ℤ) ∧
      C.v 5 = ((cb + 4 + 3 * (chA S nd.k bsz (nd.arcs.take j)).length : ℕ) : ℤ) ∧
      C.v 37 = ((chA S nd.k bsz (nd.arcs.take j)).length : ℤ) ∧
      ArcsAt C.e (cb + 4) (chA S nd.k bsz (nd.arcs.take j)) ∧
      (∀ b, (b < cb + 4 ∨ cb + 4 + 3 * (chA S nd.k bsz (nd.arcs.take j)).length ≤ b) → C.e b = A.e b))
    A h11 h0 (kb_lt hK (by push_cast; omega))
    (fun j C w h => ⟨by simpa using h, by simpa using h⟩)
    ⟨by simpa using h26, by simpa [chA] using h5, by simpa [chA] using h37,
      fun j hj => absurd hj (by simp [chA]), fun b _ => rfl⟩ ?_
  · refine L.mono le_rfl ?_
    rintro B ⟨⟨b26, b5, b37, barc, bf⟩, f1, f2, f3⟩
    rw [List.take_of_length_le le_rfl] at b5 b37 barc bf
    exact ⟨b5, b37, barc, bf, f1, funext fun t => f2 t (by simp [wa, caB, seqs])⟩
  · intro j hj C ⟨c26, c5, c37, carc, cf⟩ hCi hCf hCa
    set a := nd.arcs.getD j default with ha
    have hmem : a ∈ nd.arcs := by
      rw [ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp
    have ⟨htk, hhk⟩ := hend a hmem
    have hlj := spx_chA_length_le S nd.k bsz (nd.arcs.take j)
    have hlt : (nd.arcs.take j).length = j := by simp; omega
    have harc := hN.harc j hj
    have hCa' : ∀ t, t ∉ wa caB → C.a t = A.a t := hCa
    have a22 : C.a 22 = A.a 22 := hCa 22 (by simp [wa, caB, seqs])
    have a23 : C.a 23 = A.a 23 := hCa 23 (by simp [wa, caB, seqs])
    have R := spx_caB (O := O) K hK C (cb + 4 + 3 * (chA S nd.k bsz (nd.arcs.take j)).length)
      (p + 4 + 3 * j) a.tail a.head a.capacity bsz (chA S nd.k bsz (nd.arcs.take j)).length
      (rankI S a.tail) (rankI S a.head) (a.tail ∈ S ∧ a.tail < nd.k) (a.head ∈ S ∧ a.head < nd.k)
      (by rw [hCf 0 (by decide), h0]) c5 c26 (by rw [hCf 34 (by decide), h34]) c37
      (by rw [cf _ (Or.inl (by omega)), harc.1])
      (by rw [cf _ (Or.inl (by omega)), show p + 4 + 3 * j + 1 = p + 5 + 3 * j by omega, harc.2.1])
      (by rw [cf _ (Or.inl (by omega)), show p + 4 + 3 * j + 2 = p + 6 + 3 * j by omega, harc.2.2])
      (by rw [a22, hbits _ htk]; simp [htk])
      (by rw [a22, hbits _ hhk]; simp [hhk])
      (by rw [a23, hrk _ htk]) (by rw [a23, hrk _ hhk])
      (by omega) (by omega) (by omega) (by omega) (by omega)
    refine R.mono le_rfl ?_
    rintro C' ⟨d26, d5, d37, dw, df, dn⟩
    rw [spx_take_succ nd.arcs j default hj, spx_chA_snoc, ← ha]
    by_cases hd : a.head ∈ S ∧ a.head < nd.k
    · rw [if_pos hd] at d5 d37 ⊢
      obtain ⟨w1, w2, w3⟩ := dw hd
      simp only [List.length_append, List.length_singleton]
      refine ⟨by rw [d26] <;> omega, by rw [d5] <;> omega, by rw [d37] <;> omega,
        spx_arcsAt_snoc _ carc (fun x hx => df x (by omega)) w1 w2 w3, fun b hb => ?_⟩
      rw [df b (by omega)]; exact cf b (by omega)
    · rw [if_neg hd] at d5 d37 ⊢
      rw [List.append_nil, dn hd]
      exact ⟨by rw [d26]; omega, by rw [d5]; simp, by rw [d37]; simp, carc, cf⟩

theorem spx_cjLoop (K : ℕ) (hK : KB W K) (A : ISt) (hb w0 k : ℕ) (H : List ℕ) (S : Finset ℕ)
    (h0 : A.v 0 = 1) (h17 : A.v 17 = H.length) (h16 : A.v 16 = hb) (h5 : A.v 5 = w0)
    (h39 : A.v 39 = 0) (he : ∀ j < H.length, A.e (hb + j) = H.getD j 0)
    (hHk : ∀ t ∈ H, t < k)
    (hbits : ∀ y < k, A.a 22 y = if y ∈ S then 1 else 0)
    (hrk : ∀ y < k, A.a 23 y = (rankI S y : ℤ))
    (hbw : hb + H.length ≤ w0) (hwK : w0 + H.length + 1 ≤ K) (hkK : k ≤ K) :
    XN W O (sfor 20 21 17 0 cjB) A (H.length * 107 + 20) (fun B =>
      B.v 5 = ((w0 + (chJ S k H).length : ℕ) : ℤ) ∧ B.v 39 = ((chJ S k H).length : ℤ) ∧
      (∀ i < (chJ S k H).length, B.e (w0 + i) = (((chJ S k H).getD i 0 : ℕ) : ℤ)) ∧
      (∀ b, (b < w0 ∨ w0 + (chJ S k H).length ≤ b) → B.e b = A.e b) ∧
      (∀ z, z ∉ wv (sfor 20 21 17 0 cjB) → B.v z = A.v z) ∧ B.a = A.a) := by
  have L := sfor_frame (W := W) (O := O) 20 21 17 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) cjB (by decide) (by decide) (by decide) (by decide) H.length 100
    (fun j C => C.v 5 = ((w0 + (chJ S k (H.take j)).length : ℕ) : ℤ) ∧
      C.v 39 = ((chJ S k (H.take j)).length : ℤ) ∧
      (∀ i < (chJ S k (H.take j)).length, C.e (w0 + i) = (((chJ S k (H.take j)).getD i 0 : ℕ) : ℤ)) ∧
      (∀ b, (b < w0 ∨ w0 + (chJ S k (H.take j)).length ≤ b) → C.e b = A.e b))
    A h17 h0 (kb_lt hK (by push_cast; omega))
    (fun j C w h => ⟨by simpa using h, by simpa using h⟩)
    ⟨by simpa [chJ] using h5, by simpa [chJ] using h39, fun i hi => absurd hi (by simp [chJ]),
      fun b _ => rfl⟩ ?_
  · refine L.mono le_rfl ?_
    rintro B ⟨⟨b5, b39, bl, bf⟩, f1, f2, f3⟩
    rw [List.take_of_length_le le_rfl] at b5 b39 bl bf
    exact ⟨b5, b39, bl, bf, f1, funext fun t => f2 t (by simp [wa, cjB, seqs])⟩
  · intro j hj C ⟨c5, c39, cl, cf⟩ hCi hCf hCa
    set t := H.getD j 0 with ht
    have hmem : t ∈ H := by
      rw [ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp
    have htk := hHk t hmem
    have hlj := spx_chJ_length_le S k (H.take j)
    have hlt : (H.take j).length = j := by simp; omega
    have a22 : C.a 22 = A.a 22 := hCa 22 (by simp [wa, cjB, seqs])
    have a23 : C.a 23 = A.a 23 := hCa 23 (by simp [wa, cjB, seqs])
    have R := spx_cjB (O := O) K hK C j hb (w0 + (chJ S k (H.take j)).length) t (rankI S t)
      (chJ S k (H.take j)).length (t ∈ S ∧ t < k)
      (by rw [hCf 0 (by decide), h0]) (by rw [hCf 16 (by decide), h16]) hCi c5 c39
      (by rw [cf _ (Or.inl (by omega)), he j hj]) (by rw [a22, hbits _ htk]; simp [htk])
      (by rw [a23, hrk _ htk]) (by omega) (by omega) (by omega) (by omega)
    refine R.mono le_rfl ?_
    rintro C' ⟨d5, d39, dw, dne, dn⟩
    rw [spx_take_succ H j 0 hj, spx_chJ_snoc, ← ht]
    by_cases hd : t ∈ S ∧ t < k
    · rw [if_pos hd] at d5 d39 ⊢
      simp only [List.length_append, List.length_singleton]
      refine ⟨by rw [d5] <;> omega, by rw [d39] <;> omega, fun i hi => ?_, fun b hb => ?_⟩
      · rw [spx_getD_append_single]
        by_cases hil : i < (chJ S k (H.take j)).length
        · rw [if_pos hil, dne _ (by omega), cl i hil]
        · have : i = (chJ S k (H.take j)).length := by omega
          subst this; rw [if_neg (lt_irrefl _), if_pos rfl, dw hd]
      · rw [dne _ (by omega)]; exact cf b (by omega)
    · rw [if_neg hd] at d5 d39 ⊢
      rw [List.append_nil, dn hd]
      exact ⟨by rw [d5]; simp, by rw [d39]; simp, cl, cf⟩

theorem spx_cpLoop (K : ℕ) (hK : KB W K) (A : ISt) (k pb F : ℕ) (S : Finset ℕ) (phv : ℕ → ℕ)
    (h0 : A.v 0 = 1) (h10 : A.v 10 = k) (h29 : A.v 29 = pb) (h5 : A.v 5 = F)
    (hbits : ∀ y < k, A.a 22 y = if y ∈ S then 1 else 0)
    (hph : ∀ y < k, A.e (pb + y) = phv y)
    (hpF : pb + k ≤ F) (hFK : F + k + 1 ≤ K) :
    XN W O (sfor 20 21 10 0 cpB) A (k * 107 + 20) (fun B =>
      B.v 5 = ((F + rankI S k : ℕ) : ℤ) ∧
      (∀ j < rankI S k, B.e (F + j) = (((plOf S phv k).getD j 0 : ℕ) : ℤ)) ∧
      (∀ b, (b < F ∨ F + rankI S k ≤ b) → B.e b = A.e b) ∧
      (∀ z, z ∉ wv (sfor 20 21 10 0 cpB) → B.v z = A.v z) ∧ B.a = A.a) := by
  have L := sfor_frame (W := W) (O := O) 20 21 10 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) cpB (by decide) (by decide) (by decide) (by decide) k 100
    (fun x C => C.v 5 = ((F + rankI S x : ℕ) : ℤ) ∧
      (∀ j < rankI S x, C.e (F + j) = (((plOf S phv x).getD j 0 : ℕ) : ℤ)) ∧
      (∀ b, (b < F ∨ F + rankI S x ≤ b) → C.e b = A.e b)) A h10 h0
    (kb_lt hK (by push_cast; omega))
    (fun x C w h => ⟨by simpa using h, by simpa using h⟩)
    ⟨by simp [h5, rankI], fun j hj => absurd hj (by simp [rankI]), fun b _ => rfl⟩ ?_
  · refine L.mono le_rfl ?_
    rintro B ⟨⟨b1, b2, b3⟩, f1, f2, f3⟩
    exact ⟨b1, b2, b3, f1, funext fun t => f2 t (by simp [wa, cpB, seqs])⟩
  · intro x hx C ⟨c5, cl, cf⟩ hCi hCf hCa
    have hrx := spx_rank_le S x
    have R := spx_cpB (O := O) K hK C x pb (F + rankI S x) (phv x) (x ∈ S)
      (by rw [hCf 0 (by decide), h0]) hCi (by rw [hCf 29 (by decide), h29]) c5
      (by rw [hCa 22 (by simp [wa, cpB, seqs]), hbits x hx])
      (by rw [cf _ (Or.inl (by omega)), hph x hx]) (by omega) (by omega) (by omega)
    refine R.mono le_rfl ?_
    rintro C' ⟨d5, dS, dne, dn⟩
    have hrs := spx_rank_succ S x
    refine ⟨by rw [d5, hrs]; push_cast; ring, fun j hj => ?_, fun b hb => ?_⟩
    · rw [spx_pl_succ]
      by_cases hs : x ∈ S
      · simp only [hs, if_true] at hrs ⊢
        rw [spx_getD_append_single, spx_pl_length]
        by_cases hjx : j < rankI S x
        · rw [if_pos hjx, dne _ (by omega), cl j hjx]
        · have : j = rankI S x := by omega
          subst this; rw [if_neg (lt_irrefl _), if_pos rfl, dS hs]
      · simp only [hs, if_false, List.append_nil] at hrs ⊢
        rw [dn hs]; exact cl j (by omega)
    · by_cases hs : x ∈ S
      · simp only [hs, if_true] at hrs
        rw [dne _ (by omega)]; exact cf b (by omega)
      · simp only [hs, if_false] at hrs
        rw [dn hs]; exact cf b (by omega)

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spx_pre : ∀ (pre rest : List HS) (A : ISt) (c : ℕ) (Q : ISt → Prop),
    swp W (seqs pre) (fun B => XN W O (seqs rest) B c Q) A →
      XN W O (seqs (pre ++ rest)) A (scost (seqs pre) + c) Q
  | [], rest, A, c, Q, h => by simpa [seqs, swp, scost] using h
  | i :: pre, rest, A, c, Q, h => by
    have := XN.seq (swp_ok (O := O) i _ A h) (fun A1 h1 => spx_pre pre rest A1 c Q h1)
    simpa [seqs, scost, Nat.add_assoc] using this

theorem spx_encA (K : ℕ) (hK : KB W K) (D : ISt) (p κ F : ℕ) (nd : INode) (S : Finset ℕ)
    (h0 : D.v 0 = 1) (hH : HdrOK D p κ nd) (h34 : D.v 34 = (rankI S nd.k : ℤ)) (h56 : D.v 56 = F)
    (hN : NodeAtI D p nd)
    (hbits : ∀ y < nd.k, D.a 22 y = if y ∈ S then 1 else 0)
    (hrk : ∀ y < nd.k, D.a 23 y = (rankI S y : ℤ))
    (hend : ∀ e ∈ nd.arcs, e.tail < nd.k ∧ e.head < nd.k)
    (hpF : p + nodeSz nd ≤ F) (hFK : F + 4 + 3 * nd.arcs.length + 3 ≤ K) :
    XN W O encA D (nd.arcs.length * 207 + 60) (fun B =>
      B.v 5 = ((F + 4 + 3 * (chA S nd.k (rankI S nd.k) nd.arcs).length : ℕ) : ℤ) ∧
      B.v 36 = F ∧ B.v 37 = ((chA S nd.k (rankI S nd.k) nd.arcs).length : ℤ) ∧
      ArcsAt B.e (F + 4) (chA S nd.k (rankI S nd.k) nd.arcs) ∧
      (∀ b, (b < F + 4 ∨ F + 4 + 3 * (chA S nd.k (rankI S nd.k) nd.arcs).length ≤ b) →
        B.e b = D.e b) ∧
      (∀ z, z ∉ wv encA → B.v z = D.v z) ∧ B.a = D.a) := by
  obtain ⟨g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩ := hH
  have T := spx_pre (W := W) (O := O) [.mov 36 56, .setc 27 4, .add 5 36 27, .setc 37 0, .add 26 8 27]
    [sfor 20 21 11 0 caB] D (nd.arcs.length * 207 + 20 + 0) (fun B =>
      B.v 5 = ((F + 4 + 3 * (chA S nd.k (rankI S nd.k) nd.arcs).length : ℕ) : ℤ) ∧
      B.v 36 = F ∧ B.v 37 = ((chA S nd.k (rankI S nd.k) nd.arcs).length : ℤ) ∧
      ArcsAt B.e (F + 4) (chA S nd.k (rankI S nd.k) nd.arcs) ∧
      (∀ b, (b < F + 4 ∨ F + 4 + 3 * (chA S nd.k (rankI S nd.k) nd.arcs).length ≤ b) →
        B.e b = D.e b)) ?_
  · have Tf := T.frame
    refine Tf.mono (by simp [seqs, scost, cC_0]; have : cC 4 ≤ 20 := by decide
                       omega) ?_
    rintro B ⟨hq, hv, ha, -⟩
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2, hv,
      funext fun t => ha t (by simp [wa, encA, caB, sfor, seqs])⟩
  · simp only [seqs, swp]
    have L := spx_caLoop (O := O) K hK
      (((((D.setv 36 (D.v 56)).setv 27 4).setv 5 (((D.setv 36 (D.v 56)).setv 27 4).v 36 +
        ((D.setv 36 (D.v 56)).setv 27 4).v 27)).setv 37 0).setv 26
        (((((D.setv 36 (D.v 56)).setv 27 4).setv 5 (((D.setv 36 (D.v 56)).setv 27 4).v 36 +
        ((D.setv 36 (D.v 56)).setv 27 4).v 27)).setv 37 0).v 8 +
        ((((D.setv 36 (D.v 56)).setv 27 4).setv 5 (((D.setv 36 (D.v 56)).setv 27 4).v 36 +
        ((D.setv 36 (D.v 56)).setv 27 4).v 27)).setv 37 0).v 27))
      p F nd S (by simp [h0]) (by simp [g11]) (by simp [g8]) (by simp [h56]) (by simp [h34])
      (by simp) (spx_nodeAt_mono hN (fun a _ => by simp)) (by simpa using hbits)
      (by simpa using hrk) hend hpF (by omega)
    refine XN.seq L (fun B hB => swp_ok (O := O) (W := W) .skip _ B ?_)
    obtain ⟨b5, b37, barc, bf, bv, ba⟩ := hB
    refine ⟨b5, by rw [bv 36 (by decide)]; simp [h56], b37, barc, fun b hb => by rw [bf b hb]; simp⟩

theorem spx_encB (K : ℕ) (hK : KB W K) (E : ISt) (F hb bsz k : ℕ) (ca : List IntegerArc)
    (H : List ℕ) (S : Finset ℕ)
    (h0 : E.v 0 = 1) (h34 : E.v 34 = bsz) (h36 : E.v 36 = F) (h37 : E.v 37 = ca.length)
    (h5 : E.v 5 = ((F + 4 + 3 * ca.length : ℕ) : ℤ)) (h16 : E.v 16 = hb) (h17 : E.v 17 = H.length)
    (he : ∀ j < H.length, E.e (hb + j) = H.getD j 0) (hHk : ∀ t ∈ H, t < k)
    (hbits : ∀ y < k, E.a 22 y = if y ∈ S then 1 else 0)
    (hrk : ∀ y < k, E.a 23 y = (rankI S y : ℤ)) (harc : ArcsAt E.e (F + 4) ca)
    (hbF : hb + H.length ≤ F) (hFK : F + 5 + 3 * ca.length + H.length + 1 ≤ K) (hkK : k ≤ K) :
    XN W O encB E (H.length * 107 + 80) (fun B =>
      B.v 5 = ((F + 5 + 3 * ca.length + (chJ S k H).length : ℕ) : ℤ) ∧ B.v 36 = F ∧ B.v 39 = ((chJ S k H).length : ℤ) ∧
      B.e F = bsz + 1 ∧ B.e (F + 1) = ca.length ∧ B.e (F + 2) = bsz ∧ ArcsAt B.e (F + 4) ca ∧
      B.e (F + 4 + 3 * ca.length) = (chJ S k H).length ∧
      (∀ i < (chJ S k H).length, B.e (F + 5 + 3 * ca.length + i) = (((chJ S k H).getD i 0 : ℕ) : ℤ)) ∧
      (∀ b, (b < F ∨ F + 5 + 3 * ca.length + (chJ S k H).length ≤ b) → B.e b = E.e b) ∧
      (∀ z, z ∉ wv encB → B.v z = E.v z) ∧ B.a = E.a) := by
  have T := spx_pre (W := W) (O := O) [.add 27 34 0, .eset 36 27, .add 27 36 0, .eset 27 37,
    .add 27 27 0, .eset 27 34, .mov 38 5, .add 5 5 0, .setc 39 0]
    [sfor 20 21 17 0 cjB, .eset 38 39] E (H.length * 107 + 20 + (1 + 0)) (fun B =>
      B.v 5 = ((F + 5 + 3 * ca.length + (chJ S k H).length : ℕ) : ℤ) ∧ B.v 36 = F ∧ B.v 39 = ((chJ S k H).length : ℤ) ∧
      B.e F = bsz + 1 ∧ B.e (F + 1) = ca.length ∧ B.e (F + 2) = bsz ∧ ArcsAt B.e (F + 4) ca ∧
      B.e (F + 4 + 3 * ca.length) = (chJ S k H).length ∧
      (∀ i < (chJ S k H).length, B.e (F + 5 + 3 * ca.length + i) = (((chJ S k H).getD i 0 : ℕ) : ℤ)) ∧
      (∀ b, (b < F ∨ F + 5 + 3 * ca.length + (chJ S k H).length ≤ b) → B.e b = E.e b)) ?_
  · have Tf := T.frame
    refine Tf.mono (by simp [seqs, scost, cC_0]; omega) ?_
    rintro B ⟨hq, hv, ha, -⟩
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1,
      hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2, hv,
      funext fun t => ha t (by simp [wa, encB, cjB, sfor, seqs])⟩
  · have hlj := spx_chJ_length_le S k H
    have key : ∀ E' : ISt, E'.v 0 = 1 → E'.v 5 = ((F + 5 + 3 * ca.length : ℕ) : ℤ) →
        E'.v 16 = hb → E'.v 17 = H.length → E'.v 39 = 0 →
        E'.v 38 = ((F + 4 + 3 * ca.length : ℕ) : ℤ) → E'.v 36 = F →
        E'.e F = bsz + 1 → E'.e (F + 1) = ca.length → E'.e (F + 2) = bsz →
        (∀ b, b ≠ F → b ≠ F + 1 → b ≠ F + 2 → E'.e b = E.e b) → E'.a = E.a →
        XN W O (seqs [sfor 20 21 17 0 cjB, .eset 38 39]) E' (H.length * 107 + 20 + (1 + 0)) (fun B =>
          B.v 5 = ((F + 5 + 3 * ca.length + (chJ S k H).length : ℕ) : ℤ) ∧ B.v 36 = F ∧ B.v 39 = ((chJ S k H).length : ℤ) ∧
          B.e F = bsz + 1 ∧ B.e (F + 1) = ca.length ∧ B.e (F + 2) = bsz ∧ ArcsAt B.e (F + 4) ca ∧
          B.e (F + 4 + 3 * ca.length) = (chJ S k H).length ∧
          (∀ i < (chJ S k H).length, B.e (F + 5 + 3 * ca.length + i) =
            (((chJ S k H).getD i 0 : ℕ) : ℤ)) ∧
          (∀ b, (b < F ∨ F + 5 + 3 * ca.length + (chJ S k H).length ≤ b) → B.e b = E.e b)) := by
      intro E' q0 q5 q16 q17 q39 q38 q36 qF qF1 qF2 qe qa
      have L := spx_cjLoop (O := O) K hK E' hb (F + 5 + 3 * ca.length) k H S q0 q17 q16 q5 q39
        (fun j hj => by rw [qe _ (by omega) (by omega) (by omega)]; exact he j hj) hHk
        (by rw [qa]; exact hbits) (by rw [qa]; exact hrk) (by omega) (by omega) hkK
      refine XN.seq L (fun B hB => ?_)
      obtain ⟨b5, b39, bl, bf, bv, ba⟩ := hB
      refine swp_ok (O := O) (W := W) (seqs [.eset 38 39]) _ B ?_
      have b38 : B.v 38 = ((F + 4 + 3 * ca.length : ℕ) : ℤ) := by rw [bv 38 (by decide), q38]
      have b36 : B.v 36 = F := by rw [bv 36 (by decide), q36]
      simp only [seqs, swp, b38, b39, b5, b36, Int.toNat_natCast, ISt.sete_v, ISt.sete_e]
      unfold KB at hK
      refine ⟨⟨by omega, by omega⟩, by first | trivial | rfl, by first | trivial | rfl,
        by first | trivial | rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [if_neg (by omega), bf _ (Or.inl (by omega)), qF]
      · rw [if_neg (by omega), bf _ (Or.inl (by omega)), qF1]
      · rw [if_neg (by omega), bf _ (Or.inl (by omega)), qF2]
      · intro j hj
        simp only [ISt.sete_e]
        have hjl : j < ca.length := hj
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), bf _ (Or.inl (by omega)),
          bf _ (Or.inl (by omega)), bf _ (Or.inl (by omega)), qe _ (by omega) (by omega) (by omega),
          qe _ (by omega) (by omega) (by omega), qe _ (by omega) (by omega) (by omega)]
        exact harc j hj
      · simp
      · intro i hi; rw [if_neg (by omega)]; exact bl i hi
      · intro b hb
        rw [if_neg (by omega), bf _ (by omega)]
        exact qe _ (by omega) (by omega) (by omega)
    simp only [seqs, swp]
    unfold KB at hK
    have e0 : (0 : ℤ) ≤ F := by omega
    refine ⟨⟨by simp [h36], by simp [h36]; omega⟩, ⟨by simp [h36, h0]; omega, by simp [h36, h0]; omega⟩,
      ⟨by simp [h36, h0]; omega, by simp [h36, h0]; omega⟩, ?_⟩
    apply key <;> simp (config := {decide := true}) [h0, h5, h16, h17, h36, h37, h34]
    · omega
    · intro b n1 n2 n3; simp [n1, n2, n3]

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spx_encC (K : ℕ) (hK : KB W K) (E : ISt) (k rt pb0 nJ w1 : ℕ) (S : Finset ℕ)
    (phv : ℕ → ℕ) (h0 : E.v 0 = 1) (h10 : E.v 10 = k) (h12 : E.v 12 = rt) (h14 : E.v 14 = pb0)
    (h15 : E.v 15 = nJ) (h5 : E.v 5 = w1)
    (hbits : ∀ y < k, E.a 22 y = if y ∈ S then 1 else 0)
    (hph : ∀ y < k, E.e (pb0 + nJ + y) = phv y) (hrt : rt < k)
    (hpF : pb0 + nJ + k ≤ w1) (hFK : w1 + k + 2 ≤ K) :
    XN W O encC E (k * 107 + 40) (fun B =>
      B.v 56 = ((w1 + rankI S k + 1 : ℕ) : ℤ) ∧
      (∀ x < rankI S k + 1, B.e (w1 + x) = (((plOf S phv k ++ [phv rt]).getD x 0 : ℕ) : ℤ)) ∧
      (∀ b, (b < w1 ∨ w1 + rankI S k + 1 ≤ b) → B.e b = E.e b) ∧
      (∀ z, z ∉ wv encC → B.v z = E.v z) ∧ B.a = E.a) := by
  have hrk := spx_rank_le S k
  have T := spx_pre (W := W) (O := O) [.add 29 14 15]
    [sfor 20 21 10 0 cpB, .add 28 29 12, .eget 22 28, .eset 5 22, .add 5 5 0, .mov 56 5] E
    (k * 107 + 20 + (1 + (1 + (1 + (1 + (2 + 0)))))) (fun B =>
      B.v 56 = ((w1 + rankI S k + 1 : ℕ) : ℤ) ∧
      (∀ x < rankI S k + 1, B.e (w1 + x) = (((plOf S phv k ++ [phv rt]).getD x 0 : ℕ) : ℤ)) ∧
      (∀ b, (b < w1 ∨ w1 + rankI S k + 1 ≤ b) → B.e b = E.e b)) ?_
  · have Tf := T.frame
    refine Tf.mono (by simp only [seqs, scost]; omega) ?_
    rintro B ⟨hq, hv, ha, -⟩
    exact ⟨hq.1, hq.2.1, hq.2.2, hv, funext fun t => ha t (by simp [wa, encC, cpB, sfor, seqs])⟩
  · simp only [seqs, swp]
    have L := spx_cpLoop (O := O) K hK (E.setv 29 (E.v 14 + E.v 15)) k (pb0 + nJ) w1 S phv
      (by simp [h0]) (by simp [h10]) (by simp [h14, h15]) (by simp [h5]) (by simpa using hbits)
      (by simpa using hph) hpF (by omega)
    refine XN.seq L (fun B hB => ?_)
    obtain ⟨b5, bl, bf, bv, ba⟩ := hB
    refine swp_ok (O := O) (W := W) (seqs [.add 28 29 12, .eget 22 28, .eset 5 22, .add 5 5 0,
      .mov 56 5]) _ B ?_
    have b29 : B.v 29 = ((pb0 + nJ : ℕ) : ℤ) := by rw [bv 29 (by decide)]; simp [h14, h15]
    have b12 : B.v 12 = rt := by rw [bv 12 (by decide)]; simp [h12]
    have b0 : B.v 0 = 1 := by rw [bv 0 (by decide)]; simp [h0]
    have er : B.e (pb0 + nJ + rt) = phv rt := by
      rw [bf _ (Or.inl (by omega))]; simpa using hph rt hrt
    have er' : B.e (((pb0 + nJ : ℕ) : ℤ) + (rt : ℤ)).toNat = phv rt := by
      rw [show (((pb0 + nJ : ℕ) : ℤ) + (rt : ℤ)).toNat = pb0 + nJ + rt by omega, er]
    simp (config := {decide := true}) only [seqs, swp, ISt.setv_v, ISt.setv_e, ISt.sete_v,
      ISt.sete_e, ↓reduceIte, b29, b12, b5, b0, er', Int.toNat_natCast, if_false]
    unfold KB at hK
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by push_cast; ring, fun x hx => ?_,
      fun b hb => ?_⟩
    · rw [spx_getD_append_single, spx_pl_length]
      by_cases hxl : x < rankI S k
      · rw [if_neg (by omega), if_pos hxl]; exact bl x hxl
      · have : x = rankI S k := by omega
        subst this; rw [if_pos rfl, if_neg (lt_irrefl _), if_pos rfl]
    · rw [if_neg (by omega), bf b (by omega)]; simp

theorem spx_encD (K : ℕ) (hK : KB W K) (E : ISt) (nj F nx : ℕ) (h0 : E.v 0 = 1)
    (h39 : E.v 39 = nj) (h36 : E.v 36 = F) (h51 : E.v 51 = nx) (hnj : nj ≤ K) (hnx : nx + 1 ≤ K) :
    XN W O encD E 100 (fun B => B.e = E.e ∧
      (nj = 0 → B.v 51 = nx ∧ B.a = E.a) ∧
      (nj ≠ 0 → B.v 51 = ((nx + 1 : ℕ) : ℤ) ∧ B.a 25 nx = F ∧ (∀ i, i ≠ nx → B.a 25 i = E.a 25 i) ∧
        ∀ t, t ≠ 25 → B.a t = E.a t) ∧
      (∀ z, z ∉ wv encD → B.v z = E.v z)) := by
  have Tf := (swp_ok (O := O) (W := W) encD (fun B => B.e = E.e ∧
      (nj = 0 → B.v 51 = nx ∧ B.a = E.a) ∧
      (nj ≠ 0 → B.v 51 = ((nx + 1 : ℕ) : ℤ) ∧ B.a 25 nx = F ∧ (∀ i, i ≠ nx → B.a 25 i = E.a 25 i) ∧
        ∀ t, t ≠ 25 → B.a t = E.a t)) E ?_).frame
  · refine Tf.mono (by decide) ?_
    rintro B ⟨hq, hv, -, -⟩
    exact ⟨hq.1, hq.2.1, hq.2.2, hv⟩
  · have wx := kb_win hK (show nx ≤ K by omega)
    simp (config := {decide := true}) only [encD, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
      ISt.seta_v, ISt.seta_a, ISt.seta_e, ↓reduceIte, h0, h39, h36, h51, Int.toNat_natCast, if_false]
    unfold KB at hK
    simp only [ChenCapacityTerminals.Exact.SPI.InR]
    generalize (2 : ℤ) ^ (W - 1) = P at *
    refine ⟨⟨by omega, by omega⟩, fun hlt => ⟨⟨by omega, wx⟩, ?_⟩, fun hge => ?_⟩
    · have hn : nj ≠ 0 := by omega
      refine ⟨trivial, fun h => absurd h hn, fun _ => ⟨by push_cast; ring, trivial,
        fun i hi => by simp [hi], fun t ht => ?_⟩⟩
      funext l; simp [ISt.seta_a, ht]
    · have hn : nj = 0 := by omega
      repeat' (first | apply And.intro | intro)
      all_goals first
        | trivial
        | omega
        | (exfalso; omega)
        | simp_all

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spx_Hof_mem (nd : INode) (κ t : ℕ) (h : t ∈ Hof nd κ) : t ∈ nd.J := by
  unfold Hof at h; exact List.mem_of_mem_drop (List.mem_of_mem_take h)

def encCost (nd : INode) : ℕ := 207 * nd.arcs.length + 107 * nd.J.length + 107 * nd.k + 300

theorem spx_encP (K : ℕ) (hK : KB W K) (D : ISt) (p κ F nx : ℕ) (nd : INode) (S : Finset ℕ)
    (h0 : D.v 0 = 1) (hH : HdrOK D p κ nd) (h34 : D.v 34 = (rankI S nd.k : ℤ)) (h56 : D.v 56 = F)
    (h51 : D.v 51 = nx) (hN : NodeAtI D p nd)
    (hbits : ∀ y < nd.k, D.a 22 y = if y ∈ S then 1 else 0)
    (hrk : ∀ y < nd.k, D.a 23 y = (rankI S y : ℤ))
    (hend : ∀ e ∈ nd.arcs, e.tail < nd.k ∧ e.head < nd.k) (hJk : ∀ t ∈ nd.J, t < nd.k)
    (hrt : nd.rt < nd.k)
    (hpF : p + nodeSz nd ≤ F) (hFK : F + 3 * nd.arcs.length + nd.J.length + nd.k + 10 ≤ K)
    (hnx : nx + 1 ≤ K) :
    XN W O encP D (encCost nd) (fun B =>
      NodeAtI B F (nd.child (Hof nd κ) S) ∧
      B.v 56 = ((F + nodeSz (nd.child (Hof nd κ) S) : ℕ) : ℤ) ∧
      (∀ b, (b < F ∨ F + nodeSz (nd.child (Hof nd κ) S) ≤ b) → B.e b = D.e b) ∧
      ((nd.child (Hof nd κ) S).J = [] → B.v 51 = nx ∧ B.a = D.a) ∧
      ((nd.child (Hof nd κ) S).J ≠ [] → B.v 51 = ((nx + 1 : ℕ) : ℤ) ∧ B.a 25 nx = F ∧
        (∀ i, i ≠ nx → B.a 25 i = D.a 25 i) ∧ ∀ t, t ≠ 25 → B.a t = D.a t) ∧
      (∀ z, z ∉ wv encP → B.v z = D.v z)) := by
  have hH' := hH
  obtain ⟨g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩ := hH'
  have hsz := hpF; unfold nodeSz at hsz
  set bsz := rankI S nd.k with hbsz
  set ca := chA S nd.k bsz nd.arcs with hca
  set H := Hof nd κ with hHd
  set J' := chJ S nd.k H with hJ'
  have hcal : ca.length ≤ nd.arcs.length := spx_chA_length_le _ _ _ _
  have hcal' : (chA S nd.k (rankI S nd.k) nd.arcs).length = ca.length := rfl
  have hHl : H.length = hnOf κ nd.J.length := spx_Hof_length nd κ
  have hhn := spx_hn_le κ nd.J.length
  have hJl : J'.length ≤ H.length := spx_chJ_length_le _ _ _
  have hJl' : (chJ S nd.k H).length = J'.length := rfl
  have hbk : bsz ≤ nd.k := spx_rank_le S nd.k

  obtain ⟨t1, E1, X1, c1, a5, a36, a37, aarc, af, av, aa⟩ :=
    spx_encA (O := O) K hK D p κ F nd S h0 hH h34 h56 hN hbits hrk hend hpF (by omega)
  have v1 : ∀ z : Fin NV, z ∉ wv encA → E1.v z = D.v z := av

  obtain ⟨t2, E2, X2, c2, b5, b36, b39, bF, bF1, bF2, barc, bnj, bJ, bf, bv, ba⟩ :=
    spx_encB (O := O) K hK E1 F (p + 5 + 3 * nd.arcs.length + hsOf κ nd.J.length) bsz nd.k ca H S
      (by rw [av 0 (by decide), h0]) (by rw [av 34 (by decide), h34])
      a36 a37 a5 (by rw [av 16 (by decide), g16]) (by rw [av 17 (by decide), g17, hHl])
      (fun j hj => by
        rw [af _ (Or.inl (by omega)), hHd, spx_Hof_getD nd κ j (by omega)]
        rw [show p + 5 + 3 * nd.arcs.length + hsOf κ nd.J.length + j =
          p + 5 + 3 * nd.arcs.length + (hsOf κ nd.J.length + j) by omega]
        exact hN.hJ _ (by omega))
      (fun t ht => hJk t (spx_Hof_mem nd κ t ht))
      (by rw [aa]; exact hbits) (by rw [aa]; exact hrk) aarc (by omega) (by omega) (by omega)

  obtain ⟨t3, E3, X3, c3, c56, cph, cf, cv, ca3⟩ :=
    spx_encC (O := O) K hK E2 nd.k nd.rt (p + 5 + 3 * nd.arcs.length) nd.J.length
      (F + 5 + 3 * ca.length + J'.length) S nd.ph
      (by rw [bv 0 (by decide), av 0 (by decide), h0]) (by rw [bv 10 (by decide), av 10 (by decide), g10])
      (by rw [bv 12 (by decide), av 12 (by decide), g12]) (by rw [bv 14 (by decide), av 14 (by decide), g14])
      (by rw [bv 15 (by decide), av 15 (by decide), g15]) b5
      (by rw [ba, aa]; exact hbits)
      (fun y hy => by
        rw [bf _ (Or.inl (by omega)), af _ (Or.inl (by omega))]
        exact hN.hph y hy) hrt (by omega) (by omega)

  obtain ⟨t4, E4, X4, c4, de, d0, d1, dv⟩ :=
    spx_encD (O := O) K hK E3 J'.length F nx
      (by rw [cv 0 (by decide), bv 0 (by decide), av 0 (by decide), h0])
      (by rw [cv 39 (by decide), b39]) (by rw [cv 36 (by decide), b36]) (by rw [cv 51 (by decide), bv 51 (by decide), av 51 (by decide), h51])
      (by omega) hnx
  have hch := spx_child_eq nd H S
  rw [← hbsz, ← hca, ← hJ'] at hch
  have hns : nodeSz (nd.child H S) = 5 + 3 * ca.length + J'.length + (bsz + 1) := by rw [hch]; rfl
  have EF := EX.seq0 X1 (EX.seq0 X2 (EX.seq0 X3 (EX.seq0 X4 (EX.skip (W := W) (O := O) E4))))
  have Fr := EX.frame EF
  have e4 : ∀ b, E4.e b = E3.e b := fun b => by rw [de]
  refine ⟨t1 + (t2 + (t3 + (t4 + 0))), E4, EF, by unfold encCost; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hch]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [e4, cf _ (Or.inl (by omega)), bF]; push_cast; ring
    · dsimp only; rw [e4, cf _ (Or.inl (by omega)), bF1]
    · dsimp only; rw [e4, cf _ (Or.inl (by omega)), bF2]
    · dsimp only; rw [e4, cf _ (Or.inl (by omega)), bnj]
    · dsimp only; intro i hi
      obtain ⟨r1, r2, r3⟩ := barc i hi
      rw [e4, e4, e4, cf _ (Or.inl (by omega)), cf _ (Or.inl (by omega)), cf _ (Or.inl (by omega)),
        show F + 5 + 3 * i = F + 4 + 3 * i + 1 by omega, show F + 6 + 3 * i = F + 4 + 3 * i + 2 by omega]
      exact ⟨r1, r2, r3⟩
    · dsimp only; intro j hj
      rw [e4, cf _ (Or.inl (by omega))]; exact bJ j hj
    · dsimp only; intro x hx
      unfold INode.ph; dsimp only
      rw [e4]; exact cph x hx
  · rw [dv 56 (by decide), c56, hns]; push_cast; ring
  · intro b hb
    rw [hns] at hb
    rw [e4, cf b (by omega), bf b (by omega), af b (by omega)]
  · intro hJ0
    have hl : J'.length = 0 := by rw [hch] at hJ0; simp only at hJ0; rw [hJ0]; rfl
    obtain ⟨q1, q2⟩ := d0 hl
    refine ⟨q1, ?_⟩
    rw [q2, ca3, ba, aa]
  · intro hJ0
    have hl : J'.length ≠ 0 := by
      rw [hch] at hJ0; simp only at hJ0; intro h; exact hJ0 (List.eq_nil_of_length_eq_zero h)
    obtain ⟨q1, q2, q3, q4⟩ := d1 hl
    refine ⟨q1, q2, fun i hi => by rw [q3 i hi, ca3, ba, aa], fun t ht => by rw [q4 t ht, ca3, ba, aa]⟩
  · intro z hz
    exact Fr.1 z (by simpa [encP, seqs, wv] using hz)

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spx_compOf_enc (nd : INode) (κ : ℕ) (h1 : κ ≠ 0) (h2 : κ ≤ 2) :
    compOf nd κ = .enc nd (Hof nd κ) := by
  unfold compOf Hof hsOf hnOf halfL halfR
  rcases (by omega : κ = 1 ∨ κ = 2) with rfl | rfl
  · simp
  · simp

theorem spx_compOf_leaf (nd : INode) : compOf nd 0 = .leaf nd (nd.J.headD 0) := by simp [compOf]

theorem spx_mem_ps (nd : INode) (κ U off : ℕ) (X : Finset ℕ) (x : ℕ) (hx : x < nIOf nd κ) :
    x ∈ projShore ((compOf nd κ).query U) off X ↔ cmV nd.rt (snkOf nd κ) off x ∈ X := by
  rw [spx_cq]; simp [projShore, cmap, cmV, hx]

def DPost (B B' : ISt) (F nx : ℕ) (c : ℕ × List ℕ) (nd : INode)
    (r : List (ℕ × List ℕ) × List INode) : Prop :=
  IncAt B' (bestOf c r.1) ∧ 0 ≤ B'.v 56 ∧ F ≤ fpOf B' ∧ fpOf B' ≤ F + nodeSz nd + 1 ∧
  (∀ b, (b < F ∨ fpOf B' ≤ b) → B'.e b = B.e b) ∧ B'.v 51 = ((nx + r.2.length : ℕ) : ℤ) ∧
  (∀ x, (x < nx ∨ nx + r.2.length ≤ x) → B'.a 25 x = B.a 25 x) ∧
  (∀ j < r.2.length, B'.a 25 (nx + j) = F ∧
    F + nodeSz (r.2.getD j ⟨0, 0, [], [], []⟩) ≤ fpOf B' ∧ NodeAtI B' F (r.2.getD j ⟨0, 0, [], [], []⟩))

def dCost (nd : INode) : ℕ := 1000 * (nd.arcs.length + nd.J.length + nd.k + 1)

theorem spx_child_sz (nd : INode) (H : List ℕ) (S : Finset ℕ) :
    nodeSz (nd.child H S) ≤ 5 + 3 * nd.arcs.length + H.length + nd.k + 1 := by
  rw [spx_child_eq]
  have := spx_chA_length_le S nd.k (rankI S nd.k) nd.arcs
  have := spx_chJ_length_le S nd.k H
  have := spx_rank_le S nd.k
  unfold nodeSz; dsimp only; omega

theorem spx_hi_dpre : ∀ z : Fin NV, 8 ≤ z.val → z.val ≤ 18 →
    z ∉ wv cmFill ∧ z ∉ wv (sfor 20 21 10 0 insB) := by decide

set_option maxHeartbeats 1000000 in
theorem spx_dbody (K : ℕ) (hK : KB W K) (B : ISt) (i p κ off bb F nx U : ℕ) (nd : INode)
    (X : Finset ℕ) (c : ℕ × List ℕ)
    (h0 : B.v 0 = 1) (h1 : B.v 1 = U) (h2 : B.v 2 = i) (hp : B.a 26 i = p) (hκ : B.a 27 i = κ)
    (hN : NodeAtI B p nd) (hc : CW nd κ) (hoff : B.a 28 i = off) (h33 : B.v 33 = bb)
    (hX : ∀ y < nIOf nd κ, B.e (bb + cmV nd.rt (snkOf nd κ) off y) =
      if cmV nd.rt (snkOf nd κ) off y ∈ X then 1 else 0)
    (h56 : B.v 56 = F) (h51 : B.v 51 = nx) (hinc : IncAt B c)
    (hpF : p + nodeSz nd ≤ F) (hi : i ≤ K)
    (hFK : F + 3 * nd.arcs.length + nd.J.length + nd.k + 10 ≤ K) (hnx : nx + 1 ≤ K)
    (hbK : bb + off + nIOf nd κ ≤ K) (hU : U ≤ K) (hcK : c.1 ≤ K)
    (hcap : ∀ e ∈ nd.arcs, e.capacity ≤ K / (nd.arcs.length + 1)) :
    XN W O dbody B (dCost nd) (fun B' =>
      DPost B B' F nx c nd (compRes U (compOf nd κ) (projShore ((compOf nd κ).query U) off X)) ∧
      (∀ z, z ∉ wv dbody → B'.v z = B.v z) ∧ (∀ t, t ∉ wa dbody → B'.a t = B.a t)) := by
  set S := projShore ((compOf nd κ).query U) off X with hS
  have hsz := hpF; unfold nodeSz at hsz
  have hnI : nd.k ≤ nIOf nd κ := by unfold nIOf; split_ifs <;> omega
  have hnI2 : nIOf nd κ ≤ nd.k + 1 := by unfold nIOf; split_ifs <;> omega
  have snkK := spx_snk_lt hc

  obtain ⟨t1, B1, E1, ht1, hH, f1, a1, e1⟩ :=
    spx_hdr (O := O) K hK B i p κ nd h0 h2 hp hκ hN (by omega) hi hc.k2 hc.Jk hc.leaf
  have hH' := hH
  obtain ⟨g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩ := hH'

  have E2 := EX.aget (W := W) (O := O) 19 28 2 B1 (by rw [f1 2 (by decide), h2]; simp)
    (by rw [f1 2 (by decide), h2]; simpa using kb_win hK hi)
  set B2 := B1.setv 19 (B1.a 28 (B1.v 2).toNat) with hB2
  have b2v : ∀ z, z ≠ 19 → B2.v z = B1.v z := by intro z hz; simp [B2, hz]
  have b2_19 : B2.v 19 = off := by simp [B2, a1, f1 2 (by decide), h2, hoff]

  obtain ⟨t3, B3, E3, ht3, m3, f3, a3, e3⟩ := spx_cmFill (O := O) K hK B2 nd.rt (snkOf nd κ) off
    (nIOf nd κ) (by rw [b2v 0 (by decide), f1 0 (by decide), h0]) (by rw [b2v 12 (by decide), g12])
    (by rw [b2v 13 (by decide), g13]) b2_19 (by rw [b2v 18 (by decide), g18])
    (by have := hc.rtk; omega) (by omega) (by omega)

  have E4 := EX.setc (W := W) (O := O) 34 0 B3
  set B4 := B3.setv 34 0 with hB4
  have hB4e : B4.e = B.e := by simp [B4, e3, B2, e1]

  obtain ⟨t5, B5, E5, ht5, r34, rbits, rf, ra, re⟩ := spx_insLoop (O := O) K hK B4 nd.k bb
    (cmV nd.rt (snkOf nd κ) off) S
    (by simp only [B4, ISt.setv_v]; rw [if_neg (by decide), f3 0 (by decide), b2v 0 (by decide),
      f1 0 (by decide), h0])
    (by simp only [B4, ISt.setv_v]; rw [if_neg (by decide), f3 10 (by decide), b2v 10 (by decide), g10])
    (by simp only [B4, ISt.setv_v]; rw [if_neg (by decide), f3 33 (by decide), b2v 33 (by decide),
      f1 33 (by decide), h33])
    (by simp [B4])
    (fun x hx => by simp only [B4, ISt.setv_a]; exact m3 x (by omega))
    (fun x hx => by
      rw [hB4e, hX x (by omega)]; simp only [hS, spx_mem_ps nd κ U off X x (by omega)])
    (by omega) (fun x hx => by unfold cmV; split_ifs <;> omega)

  have E6 := EX.sub (W := W) (O := O) 27 9 0 B5
  set B6 := B5.setv 27 (B5.v 9 - B5.v 0) with hB6
  have g6 : ∀ z : Fin NV, z ∉ wv hdr → z ≠ 19 → z ∉ wv cmFill → z ≠ 34 →
      z ∉ wv (sfor 20 21 10 0 insB) → z ≠ 27 → B6.v z = B.v z := by
    intro z q1 q2 q3 q4 q5 q6
    simp only [B6, ISt.setv_v, if_neg q6]
    rw [rf z q5]; simp only [B4, ISt.setv_v, if_neg q4]
    rw [f3 z q3, b2v z q2, f1 z q1]
  have g18 : ∀ z : Fin NV, 8 ≤ z.val → z.val ≤ 18 → B6.v z = B1.v z := by
    intro z q1 q2
    have n27 : z ≠ 27 := by intro h; subst h; exact absurd q2 (by decide)
    have n34 : z ≠ 34 := by intro h; subst h; exact absurd q2 (by decide)
    have n19 : z ≠ 19 := by intro h; subst h; exact absurd q2 (by decide)
    obtain ⟨w1, w2⟩ := spx_hi_dpre z q1 q2
    simp only [B6, ISt.setv_v, if_neg n27]
    rw [rf z w2]; simp only [B4, ISt.setv_v, if_neg n34]
    rw [f3 z w1, b2v z n19]
  have hH6 : HdrOK B6 p κ nd := spx_hdrOK_congr hH g18
  have v0 : B6.v 0 = 1 := by
    rw [g6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0]
  have v1 : B6.v 1 = U := by
    rw [g6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1]
  have v56 : B6.v 56 = F := by
    rw [g6 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h56]
  have v51 : B6.v 51 = nx := by
    rw [g6 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h51]
  have v61 := g6 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v62 := g6 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v63 := g6 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have v34 : B6.v 34 = (rankI S nd.k : ℤ) := by simp only [B6, ISt.setv_v]; rw [if_neg (by decide)]; exact r34
  have v27 : B6.v 27 = (κ : ℤ) - 1 := by
    simp only [B6, ISt.setv_v, if_pos]
    rw [show B5.v 9 = B6.v 9 by simp [B6], show B5.v 0 = B6.v 0 by simp [B6], hH6.2.1, v0]
  have hB6e : B6.e = B.e := by simp only [B6, ISt.setv_e]; rw [re]; exact hB4e
  have hB6a : B6.a = B5.a := by simp [B6]
  have a25 : B6.a 25 = B.a 25 := by
    rw [hB6a, ra 25 (by decide) (by decide)]; simp only [B4, ISt.setv_a]
    rw [a3 25 (by decide)]; simp only [B2, ISt.setv_a]; rw [a1]
  have hbits : ∀ y < nd.k, B6.a 22 y = if y ∈ S then 1 else 0 := fun y hy => by
    rw [hB6a]; exact (rbits y hy).1
  have hrk : ∀ y < nd.k, B6.a 23 y = (rankI S y : ℤ) := fun y hy => by rw [hB6a]; exact (rbits y hy).2
  have hN6 : NodeAtI B6 p nd := spx_nodeAt_mono hN (fun a _ => by rw [hB6e])
  have hinc6 : IncAt B6 c := spx_incAt_mono hinc ⟨v61, v62, v63⟩ (by simp [fpOf, gFP, v56, h56])
    (fun a _ => by rw [hB6e])
  have hfpB : fpOf B = F := by simp [fpOf, gFP, h56]
  have hIR : ChenCapacityTerminals.Exact.SPI.InR W (B6.v 27) := by rw [v27]; have := hc.k2; exact kb_inr hK (by omega) (by omega)

  have BR : ∃ t7 B7, EX W O (.ite 27 leafP encP) B6 t7 [] B7 ∧
      t7 ≤ 207 * nd.arcs.length + 107 * nd.J.length + 107 * nd.k + 305 ∧
      DPost B B7 F nx c nd (compRes U (compOf nd κ) S) := by
    by_cases hκ0 : κ = 0
    · have hl : B6.v 27 < 0 := by rw [v27, hκ0]; norm_num
      have hH0 : HdrOK B6 p 0 nd := by rw [← hκ0]; exact hH6
      obtain ⟨t7, B7, E7, ht7, ⟨lq1, lq2, lq3, lq4, lq5⟩, lv, la⟩ := spx_leafP (O := O) K hK B6 p F U
        (nd.J.headD 0) nd S c v0 v1 hH0 v56 v34 hinc6 hbits hN6 hpF (by omega) hc.arcs hcap hU hcK
      refine ⟨t7 + 1, B7, EX.iteT _ _ _ _ _ _ _ hIR hl E7, by omega, ?_⟩
      rw [show compOf nd κ = .leaf nd (nd.J.headD 0) by rw [hκ0]; exact spx_compOf_leaf nd]
      have e2 : (compRes U (.leaf nd (nd.J.headD 0)) S).2 = [] := rfl
      rw [DPost, e2]
      refine ⟨lq1, lq2, lq3, by unfold nodeSz; omega, fun b hb => by rw [lq5 b hb, hB6e], ?_, ?_, ?_⟩
      · rw [lv 51 (by decide), v51]; simp
      · intro x _; rw [la, a25]
      · intro j hj; exact absurd hj (by simp)
    · have hge : ¬ B6.v 27 < 0 := by rw [v27]; omega
      obtain ⟨t7, B7, E7, ht7, n1, n2, n3, n4, n5, n6⟩ := spx_encP (O := O) K hK B6 p κ F nx nd S v0
        hH6 v34 v56 v51 hN6 hbits hrk hc.arcs (fun t ht => (hc.J t ht).1) hc.rtk hpF (by omega) hnx
      refine ⟨t7 + 5, B7, EX.iteF _ _ _ _ _ _ _ hIR hge E7, by unfold encCost at ht7; omega, ?_⟩
      rw [show compOf nd κ = .enc nd (Hof nd κ) from spx_compOf_enc nd κ hκ0 hc.k2]
      have e1 : (compRes U (.enc nd (Hof nd κ)) S).1 = [] := rfl
      have e2 : (compRes U (.enc nd (Hof nd κ)) S).2 =
          if (nd.child (Hof nd κ) S).J = [] then [] else [nd.child (Hof nd κ) S] := rfl
      have hcs := spx_child_sz nd (Hof nd κ) S
      have hHl := spx_Hof_length nd κ
      have hhn := spx_hn_le κ nd.J.length
      have fB7 : fpOf B7 = F + nodeSz (nd.child (Hof nd κ) S) := by
        simp only [fpOf, gFP, n2, Int.toNat_natCast]
      rw [DPost, e1, e2]
      refine ⟨spx_incAt_mono hinc6 ⟨n6 61 (by decide), n6 62 (by decide), n6 63 (by decide)⟩
          (by rw [fB7]; simp [fpOf, gFP, v56]) (fun a ha => by
            rw [n3 a (Or.inl (by simp [fpOf, gFP, v56] at ha; omega))]),
        by rw [n2]; omega, by omega, by rw [fB7]; unfold nodeSz at hcs ⊢; omega,
        fun b hb => by rw [n3 b (by omega), hB6e], ?_⟩
      by_cases hJ0 : (nd.child (Hof nd κ) S).J = []
      · rw [if_pos hJ0]
        obtain ⟨q1, q2⟩ := n4 hJ0
        refine ⟨by rw [q1]; simp, fun x _ => by rw [q2, a25], fun j hj => absurd hj (by simp)⟩
      · rw [if_neg hJ0]
        obtain ⟨q1, q2, q3, q4⟩ := n5 hJ0
        refine ⟨by rw [q1]; simp, fun x hx => by rw [q3 x (by simp at hx; omega), a25],
          fun j hj => ?_⟩
        simp at hj; subst hj
        exact ⟨by simpa using q2, by simp [fB7], by simpa using n1⟩
  obtain ⟨t7, B7, E7, ht7, hP⟩ := BR
  have EF := EX.seq0 E1 (EX.seq0 E2 (EX.seq0 E3 (EX.seq0 E4 (EX.seq0 E5 (EX.seq0 E6
    (EX.seq0 E7 (EX.skip (W := W) (O := O) B7)))))))
  have Fr := EX.frame EF
  refine ⟨_, B7, EF, ?_, hP, Fr.1, Fr.2.1⟩
  have c1 : cA 28 ≤ 30 := cA_le 28
  unfold dCost; unfold hdrCost at ht1; simp only [cC_0]; omega

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

def rOf (U : ℕ) (cs : List (INode × ℕ)) (X : Finset ℕ) (j : ℕ) : List (ℕ × List ℕ) × List INode :=
  compRes U (compOf (cs.getD j d0).1 (cs.getD j d0).2)
    (projShore ((compOf (cs.getD j d0).1 (cs.getD j d0).2).query U) (2 + nsum ((qsOf U cs).take j)) X)

def candsP (U : ℕ) (cs : List (INode × ℕ)) (X : Finset ℕ) (i : ℕ) : List (ℕ × List ℕ) :=
  (((List.range i).map (rOf U cs X)).map Prod.fst).flatten

def nextP (U : ℕ) (cs : List (INode × ℕ)) (X : Finset ℕ) (i : ℕ) : List INode :=
  (((List.range i).map (rOf U cs X)).map Prod.snd).flatten

theorem spx_candsP_succ (U : ℕ) (cs : List (INode × ℕ)) (X : Finset ℕ) (i : ℕ) :
    candsP U cs X (i + 1) = candsP U cs X i ++ (rOf U cs X i).1 := by
  simp [candsP, List.range_succ]

theorem spx_nextP_succ (U : ℕ) (cs : List (INode × ℕ)) (X : Finset ℕ) (i : ℕ) :
    nextP U cs X (i + 1) = nextP U cs X i ++ (rOf U cs X i).2 := by
  simp [nextP, List.range_succ]

theorem spx_res_eq (U : ℕ) (cs : List (INode × ℕ)) (X : Finset ℕ) :
    ((cs.map fun p => compOf p.1 p.2).zip (joinOffs ((cs.map fun p => compOf p.1 p.2).map
      (Comp.query U)) 2)).map (fun p => compRes U p.1 (projShore (p.1.query U) p.2 X)) =
    (List.range cs.length).map (rOf U cs X) := by
  have hq : (cs.map fun p => compOf p.1 p.2).map (Comp.query U) = qsOf U cs := by
    simp [qsOf, List.map_map]
  rw [hq]
  apply List.ext_getElem
  · simp [spx_joinOffs_length, qsOf]
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    have hn : n < cs.length := by simpa using h2
    have hj := spx_joinOffs_getD (qsOf U cs) 2 n (by simpa [qsOf] using hn)
    rw [List.getD_eq_getElem _ _ (by simpa [spx_joinOffs_length, qsOf] using hn)] at hj
    unfold rOf
    rw [hj, List.getD_eq_getElem _ _ hn]

theorem spx_blockOut (O : IntegerQuery → IntegerAnswer) (U : ℕ) (cs : List (INode × ℕ)) :
    blockOut O U (cs.map fun p => compOf p.1 p.2) =
      ⟨[joinQ (qsOf U cs)], candsP U cs (O (joinQ (qsOf U cs))).shore cs.length,
        nextP U cs (O (joinQ (qsOf U cs))).shore cs.length⟩ := by
  have hq : (cs.map fun p => compOf p.1 p.2).map (Comp.query U) = qsOf U cs := by
    simp [qsOf, List.map_map]
  unfold blockOut
  simp only
  rw [spx_res_eq, hq]
  rfl

theorem spx_bestOf_le (c : ℕ × List ℕ) (l : List (ℕ × List ℕ)) : (bestOf c l).1 ≤ c.1 := by
  unfold bestOf
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    refine le_trans (ih _) ?_
    split_ifs with h
    · omega
    · exact le_rfl

theorem spx_compRes_snd_le (U : ℕ) (c : Comp) (S : Finset ℕ) : (compRes U c S).2.length ≤ 1 := by
  cases c with
  | leaf nd t => simp [compRes]
  | enc nd H => simp only [compRes]; split_ifs <;> simp

theorem spx_nextP_le (U : ℕ) (cs : List (INode × ℕ)) (X : Finset ℕ) (i : ℕ) :
    (nextP U cs X i).length ≤ i := by
  induction i with
  | zero => simp [nextP]
  | succ i ih =>
    rw [spx_nextP_succ, List.length_append]
    have := spx_compRes_snd_le U (compOf (cs.getD i d0).1 (cs.getD i d0).2)
      (projShore ((compOf (cs.getD i d0).1 (cs.getD i d0).2).query U) (2 + nsum ((qsOf U cs).take i)) X)
    unfold rOf; omega

theorem spx_nodesAt_append {A : ISt} {t : Fin NA} {l l2 : List INode} (h : NodesAt A t l)
    (h2 : ∀ j < l2.length, 0 ≤ A.a t (l.length + j) ∧
      (A.a t (l.length + j)).toNat + nodeSz (l2.getD j ⟨0, 0, [], [], []⟩) ≤ fpOf A ∧
      NodeAtI A (A.a t (l.length + j)).toNat (l2.getD j ⟨0, 0, [], [], []⟩)) :
    NodesAt A t (l ++ l2) := by
  intro i hi
  simp only [List.length_append] at hi
  by_cases hil : i < l.length
  · have e : (l ++ l2).getD i ⟨0, 0, [], [], []⟩ = l.getD i ⟨0, 0, [], [], []⟩ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hil]
    rw [e]; exact h i hil
  · have e : (l ++ l2).getD i ⟨0, 0, [], [], []⟩ = l2.getD (i - l.length) ⟨0, 0, [], [], []⟩ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : l.length ≤ i)]
    rw [e]
    have := h2 (i - l.length) (by omega)
    rw [show l.length + (i - l.length) = i by omega] at this
    exact this

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def szOf (cs : List (INode × ℕ)) (j : ℕ) : ℕ := nodeSz (cs.getD j d0).1 + 10

def DInv (A : ISt) (U F0 : ℕ) (cs : List (INode × ℕ)) (X : Finset ℕ) (c0 : ℕ × List ℕ)
    (nxt : List INode) (i : ℕ) (C : ISt) : Prop :=
  IncAt C (bestOf c0 (candsP U cs X i)) ∧ 0 ≤ C.v 56 ∧ F0 ≤ fpOf C ∧
  fpOf C ≤ F0 + ∑ j ∈ Finset.range i, szOf cs j ∧
  (∀ b, (b < F0 ∨ fpOf C ≤ b) → C.e b = A.e b) ∧
  C.v 51 = ((nxt ++ nextP U cs X i).length : ℤ) ∧ NodesAt C aL1 (nxt ++ nextP U cs X i)

theorem spx_wv_dbody : ∀ z : Fin NV, z = 0 ∨ z = 1 ∨ z = 33 ∨ z = 50 ∨ z = 2 ∨ z = 3 →
    z ∉ wv dbody := by decide

theorem spx_wv_sfor0 : (0 : Fin NV) ∉ wv (sfor 2 3 50 0 dbody) := by decide
theorem spx_wv_sfor1 : (1 : Fin NV) ∉ wv (sfor 2 3 50 0 dbody) := by decide
theorem spx_wv_sfor33 : (33 : Fin NV) ∉ wv (sfor 2 3 50 0 dbody) := by decide

theorem spx_dinv_setv {A : ISt} {U F0 : ℕ} {cs : List (INode × ℕ)} {X : Finset ℕ}
    {c0 : ℕ × List ℕ} {nxt : List INode} {i : ℕ} {C : ISt} (x : Fin NV) (hx : x.val < 50) (w : ℤ)
    (h : ChenCapacityTerminals.Exact.SPI.SPX.DInv A U F0 cs X c0 nxt i C) : ChenCapacityTerminals.Exact.SPI.SPX.DInv A U F0 cs X c0 nxt i (C.setv x w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have n56 : (56 : Fin NV) ≠ x := by intro e; subst e; exact absurd hx (by decide)
  have n51 : (51 : Fin NV) ≠ x := by intro e; subst e; exact absurd hx (by decide)
  have n61 : (61 : Fin NV) ≠ x := by intro e; subst e; exact absurd hx (by decide)
  have n62 : (62 : Fin NV) ≠ x := by intro e; subst e; exact absurd hx (by decide)
  have n63 : (63 : Fin NV) ≠ x := by intro e; subst e; exact absurd hx (by decide)
  have fp : fpOf (C.setv x w) = fpOf C := by simp [fpOf, gFP, n56]
  refine ⟨spx_incAt_mono h1 ⟨by simp [gBV, n61], by simp [gBP, n62], by simp [gBL, n63]⟩ (by rw [fp])
      (fun a _ => by simp), by simpa [n56] using h2, by rw [fp]; exact h3, by rw [fp]; exact h4,
    fun b hb => by rw [fp] at hb; simpa using h5 b hb, by simpa [n51] using h6,
    spx_nodesAt_mono h7 (by rw [fp]) (fun a _ => by simp) (fun i _ => by simp)⟩

theorem spx_wa_dbody : ∀ t : Fin NA, t = 26 ∨ t = 27 ∨ t = 28 → t ∉ wa dbody := by decide

theorem spx_sz_le (cs : List (INode × ℕ)) (k : ℕ) (hk : k < cs.length) :
    ∑ j ∈ Finset.range (k + 1), szOf cs j ≤ ∑ j ∈ Finset.range cs.length, szOf cs j :=
  Finset.sum_le_sum_of_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)

theorem spx_decode (K : ℕ) (hK : KB W K) (A : ISt) (U bb F0 : ℕ) (cs : List (INode × ℕ))
    (X : Finset ℕ) (c0 : ℕ × List ℕ) (nxt : List INode)
    (h0 : A.v 0 = 1) (h1 : A.v 1 = U) (h50 : A.v 50 = cs.length) (h33 : A.v 33 = bb)
    (h56 : A.v 56 = F0) (h51 : A.v 51 = nxt.length)
    (hcs : ∀ i < cs.length, 0 ≤ A.a 26 i ∧ (A.a 26 i).toNat + nodeSz (cs.getD i d0).1 ≤ F0 ∧
      NodeAtI A (A.a 26 i).toNat (cs.getD i d0).1 ∧ A.a 27 i = (cs.getD i d0).2)
    (hcw : ∀ i < cs.length, CW (cs.getD i d0).1 (cs.getD i d0).2)
    (h28 : ∀ j < cs.length, A.a 28 j = ((2 + nsum ((qsOf U cs).take j) : ℕ) : ℤ))
    (hbits : ∀ x < joinN (qsOf U cs), A.e (bb + x) = if x ∈ X then 1 else 0)
    (hbN : bb + joinN (qsOf U cs) ≤ F0)
    (hinc : IncAt A c0) (hNd : NodesAt A aL1 nxt)
    (hKF : F0 + 2 * ∑ j ∈ Finset.range cs.length, szOf cs j + cs.length + nxt.length + 10 ≤ K)
    (hU : U ≤ K) (hc0 : c0.1 ≤ K)
    (hcap : ∀ j < cs.length, ∀ e ∈ (cs.getD j d0).1.arcs,
      e.capacity ≤ K / ((cs.getD j d0).1.arcs.length + 1)) :
    XN W O (sfor 2 3 50 0 dbody) A (∑ k ∈ Finset.range cs.length, (dCost (cs.getD k d0).1 + 7) + 20)
      (fun B => ChenCapacityTerminals.Exact.SPI.SPX.DInv A U F0 cs X c0 nxt cs.length B ∧
        (∀ z, z ∉ wv (sfor 2 3 50 0 dbody) → B.v z = A.v z) ∧
        (∀ t, t ∉ wa dbody → B.a t = A.a t)) := by
  have hfpA : fpOf A = F0 := by simp [fpOf, gFP, h56]
  have hNN : 2 ≤ joinN (qsOf U cs) := by simp [joinN]
  have hsN : ∑ j ∈ Finset.range cs.length, szOf cs j ≥ 0 := Nat.zero_le _
  have L := sfor_frameV (W := W) (O := O) 2 3 50 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) dbody (spx_wv_dbody 2 (by simp)) (spx_wv_dbody 3 (by simp))
    (spx_wv_dbody 0 (by simp)) (spx_wv_dbody 50 (by simp)) cs.length
    (fun k => dCost (cs.getD k d0).1) (ChenCapacityTerminals.Exact.SPI.SPX.DInv A U F0 cs X c0 nxt) A h50 h0
    (kb_lt hK (by push_cast; omega))
    (fun k C w h => ⟨spx_dinv_setv 2 (by decide) w h, spx_dinv_setv 3 (by decide) w h⟩)
    ⟨by simpa [candsP, bestOf] using hinc, by rw [h56]; omega, by rw [hfpA], by rw [hfpA]; simp,
      fun b _ => rfl, by simp [nextP, h51], by simpa [nextP] using hNd⟩ ?_
  · refine L.mono le_rfl ?_
    rintro B ⟨hI, hv, ha, -⟩
    exact ⟨hI, hv, ha⟩
  · intro k hk C hC hCi hCf hCa
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hC
    set nd := (cs.getD k d0).1 with hnd
    set κ := (cs.getD k d0).2 with hκd
    obtain ⟨p0, pF, pN, pκ⟩ := hcs k hk
    set p := (A.a 26 k).toNat with hpd
    set off := 2 + nsum ((qsOf U cs).take k) with hoff
    set F := fpOf C with hFd
    set nx := (nxt ++ nextP U cs X k).length with hnxd
    set c := bestOf c0 (candsP U cs X k) with hcd
    have hcwk := hcw k hk
    have hlt := spx_nextP_le U cs X k
    have hsk := spx_sz_le cs k hk
    rw [Finset.sum_range_succ] at hsk
    have hszk : szOf cs k = nodeSz nd + 10 := rfl
    have hnodek := hszk; unfold nodeSz at hnodek
    have hoffN : off + nIOf nd κ ≤ joinN (qsOf U cs) := by
      have e1 := spx_nsum_take_succ (qsOf U cs) k (by simpa [qsOf] using hk)
        ((compOf d0.1 d0.2).query U)
      rw [spx_qs_getD U cs k hk, spx_cq_n, ← hnd, ← hκd] at e1
      have e2 := spx_nsum_le (qsOf U cs) (k + 1)
      have hj : joinN (qsOf U cs) = 2 + nsum (qsOf U cs) := rfl
      omega
    have hC56 : C.v 56 = (F : ℤ) := by simp only [hFd, fpOf, gFP]; omega
    have hc1 : c.1 ≤ K := le_trans (spx_bestOf_le _ _) hc0
    have hnxl : nx = nxt.length + (nextP U cs X k).length := by simp [hnxd]
    have R := spx_dbody (O := O) K hK C k p κ off bb F nx U nd X c
      (by rw [hCf 0 (spx_wv_sfor0), h0]) (by rw [hCf 1 (spx_wv_sfor1), h1]) hCi
      (by rw [hCa 26 (spx_wa_dbody 26 (by simp))]; simp only [hpd]; omega)
      (by rw [hCa 27 (spx_wa_dbody 27 (by simp)), pκ])
      (spx_nodeAt_mono pN (fun a ha => i5 a (Or.inl (lt_of_lt_of_le ha pF)))) hcwk
      (by rw [hCa 28 (spx_wa_dbody 28 (by simp)), h28 k hk])
      (by rw [hCf 33 (spx_wv_sfor33), h33])
      (fun y hy => by
        have hx : cmV nd.rt (snkOf nd κ) off y < joinN (qsOf U cs) := by
          unfold cmV; split_ifs <;> omega
        rw [i5 _ (Or.inl (by omega)), hbits _ hx])
      hC56 (by rw [i6]) i1 (le_trans pF i3) (by omega) (by omega) (by omega) (by omega) hU hc1 (hcap k hk)
    refine R.mono le_rfl ?_
    rintro C' ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8⟩, -, -⟩
    have hr : rOf U cs X k = compRes U (compOf nd κ) (projShore ((compOf nd κ).query U) off X) := rfl
    rw [← hr] at q1 q6 q7 q8
    refine ⟨?_, q2, by omega, ?_, fun b hb => ?_, ?_, ?_⟩
    · rw [spx_candsP_succ, spx_bestOf_append]; exact q1
    · rw [Finset.sum_range_succ, hszk]; omega
    · rw [q5 b (by omega)]; exact i5 b (by omega)
    · rw [q6, spx_nextP_succ, ← List.append_assoc]; simp only [List.length_append, hnxl]
    · rw [spx_nextP_succ, ← List.append_assoc]
      apply spx_nodesAt_append (spx_nodesAt_mono i7 q3 (fun a ha => q5 a (Or.inl ha))
        (fun x hx => q7 x (Or.inl hx)))
      intro j hj
      obtain ⟨r1, r2, r3⟩ := q8 j hj
      simp only [aL1]; rw [r1]
      exact ⟨by omega, by simpa using r2, by simpa using r3⟩

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

theorem spx_sum_comp (U : ℕ) (cs : List (INode × ℕ)) (f : INode × ℕ → ℕ) (a b d : ℕ)
    (h : ∀ p ∈ cs, f p ≤ a + b * ((compOf p.1 p.2).query U).graph.arcs.length +
      d * ((compOf p.1 p.2).query U).graph.n) :
    ∑ k ∈ Finset.range cs.length, f (cs.getD k d0) ≤
      a * cs.length + b * (joinArcs (qsOf U cs) 2).length + d * nsum (qsOf U cs) := by
  rw [spx_sum_range_getD cs f d0 cs.length le_rfl, List.take_length, spx_joinArcs_length]
  induction cs with
  | nil => simp [qsOf, nsum]
  | cons p cs ih =>
    have hp := h p (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, qsOf, nsum] at ih' ⊢
    nlinarith

theorem spx_cw_of (G : IntegerInput) (p : INode × ℕ) (h : CompWF G p) : CW p.1 p.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hJk : p.1.J.length ≤ p.1.k := spx_length_le_of_nodup _ _ h8 (fun t ht => (h7 t ht).1)
  refine ⟨by omega, fun hh => by omega, h2, h6, h7, hJk, fun hh => by omega⟩

end ChenCapacityTerminals.Exact.SPI.SPX


end


