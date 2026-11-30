-- Prove2me | Definitions.hex_b1.hex_cb.Def_CCT_SPC_U14
-- name    : CCT_SPC_U14
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:48:15.292721+00:00
-- url     : https://prove2.me/theorems/b1cb8b2c-f149-5007-8a70-acd4edbf48e5
-- title:
--   Schedule-and-packing word program, support unit 14
-- statement:
--   Support unit 14 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPX7`, `SPX8`, `SPX9`, `SPX10`, `SPX11`, `SPX12`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_5b.hex_ef.Def_CCT_SPC_U13

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def cmArc (rt s off : ℕ) (e : IntegerArc) : IntegerArc :=
  ⟨cmV rt s off e.tail, cmV rt s off e.head, e.capacity⟩

theorem spx_getD_map {α β : Type} (l : List α) (f : α → β) (j : ℕ) (d : α) (hj : j < l.length) :
    (l.map f).getD j (f d) = f (l.getD j d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]

theorem spx_arcLoop (K : ℕ) (hK : KB W K) (A : ISt) (p w0 off nI : ℕ) (nd : INode) (s : ℕ)
    (h0 : A.v 0 = 1) (h11 : A.v 11 = nd.arcs.length) (h26 : A.v 26 = ((p + 4 : ℕ) : ℤ))
    (h5 : A.v 5 = w0) (hN : NodeAtI A p nd) (hpw : p + nodeSz nd ≤ w0)
    (hw : w0 + 3 * nd.arcs.length + 3 ≤ K)
    (hcm : ∀ y < nI, A.a 29 y = cmV nd.rt s off y)
    (hend : ∀ e ∈ nd.arcs, e.tail < nI ∧ e.head < nI) (hnI : nI ≤ K) :
    XN W O (sfor 20 21 11 0 arcB) A (nd.arcs.length * 207 + 20) (fun B =>
      B.v 5 = ((w0 + 3 * nd.arcs.length : ℕ) : ℤ) ∧
      ArcsAt B.e w0 (nd.arcs.map (cmArc nd.rt s off)) ∧
      (∀ b, (b < w0 ∨ w0 + 3 * nd.arcs.length ≤ b) → B.e b = A.e b) ∧
      (∀ z, z ∉ wv (sfor 20 21 11 0 arcB) → B.v z = A.v z) ∧ (∀ t, t ∉ wa arcB → B.a t = A.a t)) := by
  have hsz := hpw; unfold nodeSz at hsz
  have L := sfor_frame (W := W) (O := O) 20 21 11 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) arcB (by decide) (by decide) (by decide) (by decide) nd.arcs.length 200
    (fun j C => C.v 26 = ((p + 4 + 3 * j : ℕ) : ℤ) ∧ C.v 5 = ((w0 + 3 * j : ℕ) : ℤ) ∧
      ArcsAt C.e w0 ((nd.arcs.map (cmArc nd.rt s off)).take j) ∧
      (∀ b, (b < w0 ∨ w0 + 3 * j ≤ b) → C.e b = A.e b)) A h11 h0 (kb_lt hK (by push_cast; omega))
    (fun j C w h => ⟨by simpa using h, by simpa using h⟩)
    ⟨by simpa using h26, by simpa using h5, by intro j hj; simp at hj, fun b _ => rfl⟩ ?_
  · refine L.mono le_rfl ?_
    rintro B ⟨⟨b1, b2, b3, b4⟩, f1, f2, f3⟩
    refine ⟨b2, ?_, b4, f1, f2⟩
    rwa [List.take_of_length_le (by simp)] at b3
  · intro j hj C ⟨c26, c5, c3, c4⟩ hCi hCf hCa
    have ha := hN.harc j hj
    have hmem : nd.arcs.getD j default ∈ nd.arcs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp
    have hte := hend _ hmem
    have hCa29 : C.a 29 = A.a 29 := hCa 29 (by decide)
    have R := spx_arcB (O := O) K hK C (w0 + 3 * j) (p + 4 + 3 * j) (nd.arcs.getD j default)
      (cmV nd.rt s off (nd.arcs.getD j default).tail) (cmV nd.rt s off (nd.arcs.getD j default).head)
      (by rw [hCf 0 (by decide), h0]) c5 c26
      (by rw [c4 _ (Or.inl (by omega)), ha.1])
      (by rw [c4 _ (Or.inl (by omega)), show p + 4 + 3 * j + 1 = p + 5 + 3 * j by omega, ha.2.1])
      (by rw [c4 _ (Or.inl (by omega)), show p + 4 + 3 * j + 2 = p + 6 + 3 * j by omega, ha.2.2])
      (by rw [hCa29, hcm _ hte.1]) (by rw [hCa29, hcm _ hte.2]) (by omega) (by nlinarith)
      (by omega) (by omega)
    refine R.mono le_rfl ?_
    rintro C' ⟨d5, d26, e1, e2, e3, e4⟩
    refine ⟨by rw [d26]; push_cast; ring, by rw [d5]; push_cast; ring, ?_, fun b hb => ?_⟩
    · have hl : ((nd.arcs.map (cmArc nd.rt s off)).take j).length = j := by simp; omega
      rw [spx_take_succ _ j (cmArc nd.rt s off default) (by simpa using hj),
        spx_getD_map _ _ _ _ hj]
      refine spx_arcsAt_snoc _ c3 (fun x hx => e4 x (by rw [hl] at hx; omega)) ?_ ?_ ?_ <;> rw [hl]
      · exact e1
      · exact e2
      · exact e3
    · rw [e4 b (by omega), c4 b (by omega)]

theorem spx_harcB (K : ℕ) (hK : KB W K) (C : ISt) (w hsA j t U cT cS : ℕ)
    (h0 : C.v 0 = 1) (h1 : C.v 1 = U) (h5 : C.v 5 = w) (h16 : C.v 16 = hsA) (h20 : C.v 20 = j)
    (h40 : C.v 40 = cS) (et : C.e (hsA + j) = t) (mt : C.a 29 t = cT)
    (hw : w + 3 ≤ K) (hr : hsA + j ≤ K) (ht : t ≤ K) :
    XN W O harcB C 200 (fun C' => C'.v 5 = ((w + 3 : ℕ) : ℤ) ∧
      C'.e w = cT ∧ C'.e (w + 1) = cS ∧ C'.e (w + 2) = U ∧
      ∀ b, (b < w ∨ w + 3 ≤ b) → C'.e b = C.e b) := by
  have wt := kb_win hK ht
  refine (swp_ok (O := O) _ _ _ ?_).mono (by decide) (fun _ h => h)
  have et' : C.e ((hsA : ℤ) + (j : ℤ)).toNat = t := by
    rw [show ((hsA : ℤ) + (j : ℤ)).toNat = hsA + j by omega, et]
  simp (config := {decide := true}) only [harcB, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ISt.sete_v, ISt.sete_a, ISt.sete_e, ↓reduceIte, h0, h1, h5, h16, h20, h40, Int.toNat_natCast,
    spx_tn1, spx_tn2, spx_tn3, et', mt, if_false]
  unfold KB at hK
  generalize (2 : ℤ) ^ (W - 1) = P at *
  repeat' (first | apply And.intro | intro)
  all_goals first
    | trivial
    | omega
    | (push_cast; ring)

theorem spx_hLoop (K : ℕ) (hK : KB W K) (A : ISt) (p κ w1 off nI U : ℕ) (nd : INode)
    (h0 : A.v 0 = 1) (h1 : A.v 1 = U) (h5 : A.v 5 = w1) (hH : HdrOK A p κ nd)
    (h40 : A.v 40 = cmV nd.rt (snkOf nd κ) off (snkOf nd κ)) (hN : NodeAtI A p nd)
    (hpw : p + nodeSz nd ≤ w1) (hw : w1 + 3 * hnOf κ nd.J.length + 3 ≤ K)
    (hcm : ∀ y < nI, A.a 29 y = cmV nd.rt (snkOf nd κ) off y)
    (hJ : ∀ t ∈ nd.J, t < nI) (hnI : nI ≤ K) :
    XN W O (sfor 20 21 17 0 harcB) A (hnOf κ nd.J.length * 207 + 20) (fun B =>
      B.v 5 = ((w1 + 3 * hnOf κ nd.J.length : ℕ) : ℤ) ∧
      ArcsAt B.e w1 (((Hof nd κ).map (fun t => (⟨t, snkOf nd κ, U⟩ : IntegerArc))).map
        (cmArc nd.rt (snkOf nd κ) off)) ∧
      (∀ b, (b < w1 ∨ w1 + 3 * hnOf κ nd.J.length ≤ b) → B.e b = A.e b) ∧
      (∀ z, z ∉ wv (sfor 20 21 17 0 harcB) → B.v z = A.v z) ∧
      (∀ t, t ∉ wa harcB → B.a t = A.a t)) := by
  obtain ⟨_, _, _, _, _, _, _, _, h16, h17, _⟩ := hH
  have hsz := hpw; unfold nodeSz at hsz
  have hle := spx_hn_le κ nd.J.length
  set Hl := ((Hof nd κ).map (fun t => (⟨t, snkOf nd κ, U⟩ : IntegerArc))).map
    (cmArc nd.rt (snkOf nd κ) off) with hHl
  have hHlen : Hl.length = hnOf κ nd.J.length := by simp [hHl, spx_Hof_length]
  have L := sfor_frame (W := W) (O := O) 20 21 17 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) harcB (by decide) (by decide) (by decide) (by decide) (hnOf κ nd.J.length) 200
    (fun j C => C.v 5 = ((w1 + 3 * j : ℕ) : ℤ) ∧ ArcsAt C.e w1 (Hl.take j) ∧
      (∀ b, (b < w1 ∨ w1 + 3 * j ≤ b) → C.e b = A.e b)) A h17 h0 (kb_lt hK (by push_cast; omega))
    (fun j C w h => ⟨by simpa using h, by simpa using h⟩)
    ⟨by simpa using h5, by intro j hj; simp at hj, fun b _ => rfl⟩ ?_
  · refine L.mono le_rfl ?_
    rintro B ⟨⟨b2, b3, b4⟩, f1, f2, f3⟩
    refine ⟨b2, ?_, b4, f1, f2⟩
    rwa [List.take_of_length_le (by omega)] at b3
  · intro j hj C ⟨c5, c3, c4⟩ hCi hCf hCa
    have hjJ : hsOf κ nd.J.length + j < nd.J.length := by omega
    have eJ := hN.hJ _ hjJ
    have hmem : nd.J.getD (hsOf κ nd.J.length + j) 0 ∈ nd.J := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjJ]; simp
    have htn := hJ _ hmem
    have hCa29 : C.a 29 = A.a 29 := hCa 29 (by decide)
    have R := spx_harcB (O := O) K hK C (w1 + 3 * j) (p + 5 + 3 * nd.arcs.length + hsOf κ nd.J.length)
      j (nd.J.getD (hsOf κ nd.J.length + j) 0) U
      (cmV nd.rt (snkOf nd κ) off (nd.J.getD (hsOf κ nd.J.length + j) 0))
      (cmV nd.rt (snkOf nd κ) off (snkOf nd κ))
      (by rw [hCf 0 (by decide), h0]) (by rw [hCf 1 (by decide), h1]) c5
      (by rw [hCf 16 (by decide), h16]) hCi (by rw [hCf 40 (by decide), h40])
      (by rw [c4 _ (Or.inl (by omega)), show p + 5 + 3 * nd.arcs.length + hsOf κ nd.J.length + j =
          p + 5 + 3 * nd.arcs.length + (hsOf κ nd.J.length + j) by omega, eJ])
      (by rw [hCa29, hcm _ htn]) (by omega) (by omega) (by omega)
    refine R.mono le_rfl ?_
    rintro C' ⟨d5, e1, e2, e3, e4⟩
    refine ⟨by rw [d5]; push_cast; ring, ?_, fun b hb => ?_⟩
    · have hl : (Hl.take j).length = j := by simp; omega
      have hjH : j < (Hof nd κ).length := by rw [spx_Hof_length]; exact hj
      rw [spx_take_succ _ j (cmArc nd.rt (snkOf nd κ) off ⟨0, snkOf nd κ, U⟩) (by omega), hHl,
        spx_getD_map _ _ _ _ (by simpa using hjH), spx_getD_map _ _ _ _ hjH,
        spx_Hof_getD _ _ _ hj]
      refine spx_arcsAt_snoc _ c3 (fun x hx => e4 x (by rw [hl] at hx; omega)) ?_ ?_ ?_ <;> rw [hl]
      · exact e1
      · exact e2
      · exact e3
    · rw [e4 b (by omega), c4 b (by omega)]

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spx_mapA_cq (nd : INode) (κ U off : ℕ) :
    mapA ((compOf nd κ).query U) off =
      nd.arcs.map (cmArc nd.rt (snkOf nd κ) off) ++
      ((Hof nd κ).map (fun t => (⟨t, snkOf nd κ, U⟩ : IntegerArc))).map
        (cmArc nd.rt (snkOf nd κ) off) := by
  rw [spx_cq]; simp only [mapA, List.map_append, List.map_map]; rfl

structure CW (nd : INode) (κ : ℕ) : Prop where
  k2 : κ ≤ 2
  leaf : κ = 0 → nd.J.length = 1
  rtk : nd.rt < nd.k
  arcs : ∀ e ∈ nd.arcs, e.tail < nd.k ∧ e.head < nd.k
  J : ∀ t ∈ nd.J, t < nd.k ∧ t ≠ nd.rt
  Jk : nd.J.length ≤ nd.k
  enc : κ ≠ 0 → 2 ≤ nd.J.length

theorem spx_snk_lt {nd : INode} {κ : ℕ} (h : CW nd κ) : snkOf nd κ < nIOf nd κ := by
  unfold snkOf nIOf
  split_ifs with hk
  · have := h.leaf hk
    cases hJ : nd.J with
    | nil => rw [hJ] at this; simp at this
    | cons a l => simp; exact (h.J a (by simp [hJ])).1
  · omega

theorem EX.seq0 {a b : HS} {A A1 A2 : ISt} {t1 t2 : ℕ} (h1 : EX W O a A t1 [] A1)
    (h2 : EX W O b A1 t2 [] A2) : EX W O (.seq a b) A (t1 + t2) [] A2 := by
  simpa using EX.seq _ _ _ _ _ _ _ _ _ h1 h2

theorem spx_hdrOK_congr {C D : ISt} {p κ : ℕ} {nd : INode} (h : HdrOK D p κ nd)
    (hv : ∀ z : Fin NV, 8 ≤ z.val → z.val ≤ 18 → C.v z = D.v z) : HdrOK C p κ nd := by
  obtain ⟨g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [hv 8 (by decide) (by decide)]; assumption)
    | (rw [hv 9 (by decide) (by decide)]; assumption)
    | (rw [hv 10 (by decide) (by decide)]; assumption)
    | (rw [hv 11 (by decide) (by decide)]; assumption)
    | (rw [hv 12 (by decide) (by decide)]; assumption)
    | (rw [hv 13 (by decide) (by decide)]; assumption)
    | (rw [hv 14 (by decide) (by decide)]; assumption)
    | (rw [hv 15 (by decide) (by decide)]; assumption)
    | (rw [hv 16 (by decide) (by decide)]; assumption)
    | (rw [hv 17 (by decide) (by decide)]; assumption)
    | (rw [hv 18 (by decide) (by decide)]; assumption)

def wCost (nd : INode) (κ : ℕ) : ℕ :=
  700 * (nIOf nd κ + nd.arcs.length + hnOf κ nd.J.length + 1)

theorem spx_wbody (K : ℕ) (hK : KB W K) (B : ISt) (i p κ off w Ma U : ℕ) (nd : INode)
    (h0 : B.v 0 = 1) (h1 : B.v 1 = U) (h2 : B.v 2 = i) (h5 : B.v 5 = w) (h6 : B.v 6 = off)
    (h7 : B.v 7 = Ma) (hp : B.a 26 i = p) (hκ : B.a 27 i = κ) (hN : NodeAtI B p nd)
    (hpw : p + nodeSz nd ≤ w) (hi : i ≤ K) (hc : CW nd κ)
    (hb1 : w + 3 * (nd.arcs.length + hnOf κ nd.J.length) + 3 ≤ K)
    (hb2 : off + nIOf nd κ ≤ K) (hb3 : Ma + nd.arcs.length + hnOf κ nd.J.length ≤ K) :
    XN W O wbody B (wCost nd κ) (fun B' =>
      B'.v 5 = ((w + 3 * (nd.arcs.length + hnOf κ nd.J.length) : ℕ) : ℤ) ∧
      B'.v 6 = ((off + nIOf nd κ : ℕ) : ℤ) ∧
      B'.v 7 = ((Ma + nd.arcs.length + hnOf κ nd.J.length : ℕ) : ℤ) ∧
      ArcsAt B'.e w (mapA ((compOf nd κ).query U) off) ∧
      (∀ b, (b < w ∨ w + 3 * (nd.arcs.length + hnOf κ nd.J.length) ≤ b) → B'.e b = B.e b) ∧
      B'.a 28 i = off ∧ (∀ j, j ≠ i → B'.a 28 j = B.a 28 j) ∧
      (∀ z, z ∉ wv wbody → B'.v z = B.v z) ∧ (∀ t, t ∉ wa wbody → B'.a t = B.a t)) := by
  have hsz := hpw; unfold nodeSz at hsz
  have hJk := hc.Jk
  have hle := spx_hn_le κ nd.J.length

  obtain ⟨t1, B1, E1, ht1, hH, f1, a1, e1⟩ :=
    spx_hdr (O := O) K hK B i p κ nd h0 h2 hp hκ hN (by omega) hi hc.k2 hJk hc.leaf
  have hH' := hH
  obtain ⟨g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩ := hH'
  have v0 : B1.v 0 = 1 := by rw [f1 0 (by decide), h0]
  have v1 : B1.v 1 = U := by rw [f1 1 (by decide), h1]
  have v2 : B1.v 2 = i := by rw [f1 2 (by decide), h2]
  have v5 : B1.v 5 = w := by rw [f1 5 (by decide), h5]
  have v6 : B1.v 6 = off := by rw [f1 6 (by decide), h6]
  have v7 : B1.v 7 = Ma := by rw [f1 7 (by decide), h7]

  have E2 := EX.mov (W := W) (O := O) 19 6 B1
  set B2 := B1.setv 19 (B1.v 6)
  have E3 := EX.aset (W := W) (O := O) 28 2 19 B2 (by simp [B2, v2]) (by simpa [B2, v2] using kb_win hK hi)
  set B3 := B2.seta 28 (B2.v 2).toNat (B2.v 19)
  have b3v : ∀ z, z ≠ 19 → B3.v z = B1.v z := by intro z hz; simp [B3, B2, hz]
  have b3_19 : B3.v 19 = off := by simp [B3, B2, v6]

  obtain ⟨t4, B4, E4, ht4, m4, f4, a4, e4⟩ := spx_cmFill (O := O) K hK B3 nd.rt (snkOf nd κ) off
    (nIOf nd κ) (by rw [b3v 0 (by decide), v0]) (by rw [b3v 12 (by decide), g12])
    (by rw [b3v 13 (by decide), g13]) b3_19 (by rw [b3v 18 (by decide), g18])
    (by have := hc.rtk; unfold nIOf at hb2; split_ifs at hb2 <;> omega)
    (by have := spx_snk_lt hc; omega) hb2
  have c4 : ∀ z, z ≠ 19 → z ∉ wv cmFill → B4.v z = B1.v z := by
    intro z h1 h2; rw [f4 z h2, b3v z h1]
  have hB4e : B4.e = B.e := by rw [e4]; simp [B3, B2, e1]

  have E5 := EX.setc (W := W) (O := O) 27 4 B4
  have E6 := EX.add (W := W) (O := O) 26 8 27 (B4.setv 27 4)
  set B6 := (B4.setv 27 4).setv 26 ((B4.setv 27 4).v 8 + (B4.setv 27 4).v 27)
  have b6v : ∀ z, z ≠ 26 → z ≠ 27 → B6.v z = B4.v z := by intro z h1 h2; simp [B6, h1, h2]
  have w4 : ∀ z, z ≠ 19 → z ≠ 20 → z ≠ 21 → z ≠ 22 → z ≠ 23 → z ≠ 24 → z ≠ 25 → B4.v z = B1.v z := by
    intro z a b c d e f g; apply c4 z a
    simp (config := {decide := true}) [wv, cmFill, sfor, cmB, cmS, cmN, seqs, a, b, c, d, e, f, g]
  have v26 : B6.v 26 = ((p + 4 : ℕ) : ℤ) := by
    simp [B6, w4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g8]
  have hNB6 : NodeAtI B6 p nd := by
    apply spx_nodeAt_mono hN; intro a _; simp [B6, hB4e]

  obtain ⟨t7, B7, E7, ht7, r5, r3, r4, f7, a7⟩ := spx_arcLoop (O := O) K hK B6 p w off
    (nIOf nd κ) nd (snkOf nd κ)
    (by rw [b6v 0 (by decide) (by decide), w4 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), v0])
    (by rw [b6v 11 (by decide) (by decide), w4 11 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g11]) v26
    (by rw [b6v 5 (by decide) (by decide), w4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), v5]) hNB6 hpw (by omega)
    (fun y hy => by simp only [B6, ISt.setv_a]; exact m4 y hy)
    (fun e he => by have := hc.arcs e he; unfold nIOf; split_ifs <;> omega) (by omega)
  have w7 : ∀ z : Fin NV, 8 ≤ z.val → z.val ≤ 18 → B7.v z = B1.v z := by
    intro z a b
    have n20 : z ≠ 20 := by intro h; subst h; exact absurd b (by decide)
    have n21 : z ≠ 21 := by intro h; subst h; exact absurd b (by decide)
    have n22 : z ≠ 22 := by intro h; subst h; exact absurd b (by decide)
    have n23 : z ≠ 23 := by intro h; subst h; exact absurd b (by decide)
    have n24 : z ≠ 24 := by intro h; subst h; exact absurd b (by decide)
    have n25 : z ≠ 25 := by intro h; subst h; exact absurd b (by decide)
    have n26 : z ≠ 26 := by intro h; subst h; exact absurd b (by decide)
    have n27 : z ≠ 27 := by intro h; subst h; exact absurd b (by decide)
    have n19 : z ≠ 19 := by intro h; subst h; exact absurd b (by decide)
    have n5 : z ≠ 5 := by intro h; subst h; exact absurd a (by decide)
    rw [f7 z (by simp (config := {decide := true}) [wv, sfor, arcB, seqs, n20, n21, n22, n23, n5, n26]),
      b6v z n26 n27, w4 z n19 n20 n21 n22 n23 n24 n25]
  have snkK := spx_snk_lt hc
  have v13 : B7.v 13 = snkOf nd κ := by rw [w7 13 (by decide) (by decide), g13]
  have a729 : B7.a 29 = B4.a 29 := by rw [a7 29 (by decide)]; simp [B6]

  have E8 := EX.mov (W := W) (O := O) 22 13 B7
  have E9 := EX.aget (W := W) (O := O) 23 29 22 (B7.setv 22 (B7.v 13)) (by simp [v13])
    (by simpa [v13] using kb_win hK (show snkOf nd κ ≤ K by omega))
  have E10 := EX.mov (W := W) (O := O) 40 23
    ((B7.setv 22 (B7.v 13)).setv 23 ((B7.setv 22 (B7.v 13)).a 29 ((B7.setv 22 (B7.v 13)).v 22).toNat))
  set B10 := ((B7.setv 22 (B7.v 13)).setv 23 ((B7.setv 22 (B7.v 13)).a 29
    ((B7.setv 22 (B7.v 13)).v 22).toNat)).setv 40
    (((B7.setv 22 (B7.v 13)).setv 23 ((B7.setv 22 (B7.v 13)).a 29
      ((B7.setv 22 (B7.v 13)).v 22).toNat)).v 23) with hB10
  have w10 : ∀ z : Fin NV, 8 ≤ z.val → z.val ≤ 18 → B10.v z = B1.v z := by
    intro z a b
    have n22 : z ≠ 22 := by intro h; subst h; exact absurd b (by decide)
    have n23 : z ≠ 23 := by intro h; subst h; exact absurd b (by decide)
    have n40 : z ≠ 40 := by intro h; subst h; exact absurd b (by decide)
    simp only [hB10, ISt.setv_v, n22, n23, n40, if_false]; exact w7 z a b
  have v10_40 : B10.v 40 = cmV nd.rt (snkOf nd κ) off (snkOf nd κ) := by
    simp only [hB10, ISt.setv_v, ISt.setv_a, if_true, show (23 : Fin NV) ≠ 22 by decide, if_false,
      v13, Int.toNat_natCast, a729]
    exact m4 _ snkK
  have v10_0 : B10.v 0 = 1 := by
    simp only [hB10, ISt.setv_v, show (0 : Fin NV) ≠ 40 by decide, show (0 : Fin NV) ≠ 23 by decide,
      show (0 : Fin NV) ≠ 22 by decide, if_false]
    rw [f7 0 (by decide), b6v 0 (by decide) (by decide), w4 0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), v0]
  have v10_1 : B10.v 1 = U := by
    simp only [hB10, ISt.setv_v, show (1 : Fin NV) ≠ 40 by decide, show (1 : Fin NV) ≠ 23 by decide,
      show (1 : Fin NV) ≠ 22 by decide, if_false]
    rw [f7 1 (by decide), b6v 1 (by decide) (by decide), w4 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), v1]
  have v10_5 : B10.v 5 = ((w + 3 * nd.arcs.length : ℕ) : ℤ) := by
    simp only [hB10, ISt.setv_v, show (5 : Fin NV) ≠ 40 by decide, show (5 : Fin NV) ≠ 23 by decide,
      show (5 : Fin NV) ≠ 22 by decide, if_false]; exact r5
  have hN10 : NodeAtI B10 p nd := by
    apply spx_nodeAt_mono hNB6; intro a ha; simp only [hB10, ISt.setv_e]; exact r4 a (Or.inl (by omega))
  obtain ⟨t11, B11, E11, ht11, s5, s3, s4, f11, a11⟩ := spx_hLoop (O := O) K hK B10 p κ
    (w + 3 * nd.arcs.length) off (nIOf nd κ) U nd v10_0 v10_1 v10_5
    (spx_hdrOK_congr hH w10) v10_40 hN10 (by omega) (by omega)
    (fun y hy => by simp only [hB10, ISt.setv_a]; rw [a729]; exact m4 y hy)
    (fun t ht => by have := (hc.J t ht).1; unfold nIOf; split_ifs <;> omega) (by omega)
  have w11 : ∀ z : Fin NV, 8 ≤ z.val → z.val ≤ 18 → B11.v z = B1.v z := by
    intro z a b
    have n20 : z ≠ 20 := by intro h; subst h; exact absurd b (by decide)
    have n21 : z ≠ 21 := by intro h; subst h; exact absurd b (by decide)
    have n22 : z ≠ 22 := by intro h; subst h; exact absurd b (by decide)
    have n23 : z ≠ 23 := by intro h; subst h; exact absurd b (by decide)
    have n27 : z ≠ 27 := by intro h; subst h; exact absurd b (by decide)
    have n5 : z ≠ 5 := by intro h; subst h; exact absurd a (by decide)
    rw [f11 z (by simp (config := {decide := true}) [wv, sfor, harcB, seqs, n20, n21, n22, n23, n5, n27]),
      w10 z a b]
  have u6 : B11.v 6 = off := by
    rw [f11 6 (by decide)]
    simp only [hB10, ISt.setv_v, show (6 : Fin NV) ≠ 40 by decide, show (6 : Fin NV) ≠ 23 by decide,
      show (6 : Fin NV) ≠ 22 by decide, if_false]
    rw [f7 6 (by decide), b6v 6 (by decide) (by decide), w4 6 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), v6]
  have u7 : B11.v 7 = Ma := by
    rw [f11 7 (by decide)]
    simp only [hB10, ISt.setv_v, show (7 : Fin NV) ≠ 40 by decide, show (7 : Fin NV) ≠ 23 by decide,
      show (7 : Fin NV) ≠ 22 by decide, if_false]
    rw [f7 7 (by decide), b6v 7 (by decide) (by decide), w4 7 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), v7]
  have u18 : B11.v 18 = nIOf nd κ := by rw [w11 18 (by decide) (by decide), g18]
  have u11 : B11.v 11 = nd.arcs.length := by rw [w11 11 (by decide) (by decide), g11]
  have u17 : B11.v 17 = hnOf κ nd.J.length := by rw [w11 17 (by decide) (by decide), g17]
  have E12 := EX.add (W := W) (O := O) 6 6 18 B11
  have E13 := EX.add (W := W) (O := O) 7 7 11 (B11.setv 6 (B11.v 6 + B11.v 18))
  have E14 := EX.add (W := W) (O := O) 7 7 17 ((B11.setv 6 (B11.v 6 + B11.v 18)).setv 7
    ((B11.setv 6 (B11.v 6 + B11.v 18)).v 7 + (B11.setv 6 (B11.v 6 + B11.v 18)).v 11))
  have EA := EX.seq0 E2 (EX.seq0 E3 (EX.seq0 E4 (EX.seq0 E5 (EX.seq0 E6 (EX.skip (W := W) (O := O) B6)))))
  have EB := EX.seq0 E8 (EX.seq0 E9 (EX.seq0 E10 (EX.skip (W := W) (O := O) B10)))
  have EF := EX.seq0 E1 (EX.seq0 EA (EX.seq0 E7 (EX.seq0 EB (EX.seq0 E11 (EX.seq0 E12
    (EX.seq0 E13 (EX.seq0 E14 (EX.skip (W := W) (O := O) _))))))))
  have Fr := EX.frame EF
  refine ⟨_, _, EF, ?_, ?_⟩
  · have c1 : cC 4 = 6 := by decide
    have c2 : cA 28 ≤ 30 := cA_le 28
    have c3 : cA 29 ≤ 30 := cA_le 29
    have hnI : nd.J.length ≤ nIOf nd κ := by unfold nIOf; split_ifs <;> omega
    unfold wCost; unfold hdrCost at ht1; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Fr.1, Fr.2.1⟩
    · simp [s5]; push_cast; ring
    · simp [u6, u18]
    · simp [u7, u11, u17]
    · simp only [ISt.setv_e]
      rw [spx_mapA_cq]
      apply spx_arcsAt_append
      · refine spx_arcsAt_congr r3 (fun x h1 h2 => ?_)
        simp only [List.length_map] at h2
        rw [s4 x (Or.inl (by omega))]
        simp [hB10]
      · simpa using s3
    · intro b hb
      simp only [ISt.setv_e]
      rw [s4 b (by omega)]
      simp only [hB10, ISt.setv_e]
      rw [r4 b (by omega)]
      simp [B6, hB4e]
    · simp only [ISt.setv_a]
      rw [a11 28 (by decide)]
      simp only [hB10, ISt.setv_a]
      rw [a7 28 (by decide)]
      simp only [B6, ISt.setv_a]
      rw [a4 28 (by decide)]
      simp [B3, B2, v2, v6]
    · intro j hj
      simp only [ISt.setv_a]
      rw [a11 28 (by decide)]
      simp only [hB10, ISt.setv_a]
      rw [a7 28 (by decide)]
      simp only [B6, ISt.setv_a]
      rw [a4 28 (by decide)]
      simp [B3, B2, v2, hj, a1]

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem sfor_runsV (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (hoi : one ≠ i) (hoc : one ≠ c)
    (body : HS) (N : ℕ) (cost : ℕ → ℕ) (Inv : ℕ → ISt → Prop) (A : ISt)
    (hN : A.v lim = N) (hone : A.v one = 1) (hNW : (N : ℤ) < 2 ^ (W - 1))
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w))
    (h0 : Inv 0 A)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k → B.v c = (k : ℤ) - N → B.v one = 1 →
      XN W O body B (cost k)
        (fun B' => Inv (k + 1) B' ∧ B'.v i = k ∧ B'.v c = (k : ℤ) - N ∧ B'.v one = 1)) :
    XN W O (sfor i c lim one body) A ((∑ k ∈ Finset.range N, (cost k + 7)) + 20) (Inv N) := by
  have hb : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  let Inv' : ℕ → ISt → Prop := fun k B =>
    Inv k B ∧ B.v i = k ∧ B.v c = (k : ℤ) - N ∧ B.v one = 1
  have loopR : ∀ j k, k + j = N → ∀ B, Inv' k B →
      XN W O (.loop c (seqs [body, .add i i one, .add c c one])) B ((∑ x ∈ Finset.Ico k N, (cost x + 7)) + 5)
        (Inv N) := by
    intro j
    induction j with
    | zero =>
      intro k hk B hB
      have hkN : k = N := by omega
      subst hkN
      refine ⟨5, B, EX.loopF _ _ _ ?_ ?_, by simp, hB.1⟩
      · rw [hB.2.2.1]; constructor <;> push_cast <;> omega
      · rw [hB.2.2.1]; simp
    | succ j ih =>
      intro k hk B hB
      obtain ⟨hI, hi, hc, ho⟩ := hB
      obtain ⟨t1, B1, E1, ht1, hI1, hi1, hc1, ho1⟩ := hstep k (by omega) B hI hi hc ho
      have E2 := EX.add (W := W) (O := O) i i one B1
      have E3 := EX.add (W := W) (O := O) c c one (B1.setv i (B1.v i + B1.v one))
      have hB3 : Inv' (k + 1) ((B1.setv i (B1.v i + B1.v one)).setv c
          ((B1.setv i (B1.v i + B1.v one)).v c + (B1.setv i (B1.v i + B1.v one)).v one)) := by
        refine ⟨(hInv _ _ _ (hInv _ _ _ hI1).1).2, ?_, ?_, ?_⟩
        · simp [ISt.setv_v, hic, hi1, ho1]
        · simp [ISt.setv_v, Ne.symm hic, hc1, ho1, hoi]; ring
        · simp [ISt.setv_v, hoi, hoc, ho1]
      obtain ⟨t2, B2, E4, ht2, hP⟩ := ih (k + 1) (by omega) _ hB3
      have Eb := EX.seq _ _ _ _ _ _ _ _ _ E1 (EX.seq _ _ _ _ _ _ _ _ _ E2
        (EX.seq _ _ _ _ _ _ _ _ _ E3 (EX.skip _)))
      refine ⟨_ + 5 + t2, B2, EX.loopT c _ B _ B2 _ t2 _ [] ?_ ?_ (by simpa [seqs] using Eb) E4, ?_, hP⟩
      · rw [hc]; constructor <;> push_cast <;> omega
      · rw [hc]; push_cast; omega
      · rw [Finset.sum_eq_sum_Ico_succ_bot (show k < N by omega)]; omega

  have E1 := EX.setc (W := W) (O := O) i 0 A
  have E2 := EX.setc (W := W) (O := O) c 0 (A.setv i 0)
  have E3 := EX.sub (W := W) (O := O) c c lim ((A.setv i 0).setv c 0)
  have hB : Inv' 0 ((((A.setv i 0).setv c 0)).setv c (((A.setv i 0).setv c 0).v c -
      ((A.setv i 0).setv c 0).v lim)) := by
    refine ⟨(hInv _ _ _ (hInv _ _ _ (hInv _ _ _ h0).1).2).2, ?_, ?_, ?_⟩
    · simp [ISt.setv_v, hic]
    · simp [ISt.setv_v, hlc, hli, hN]
    · simp [ISt.setv_v, hoi, hoc, hone]
  obtain ⟨t4, B4, E4, ht4, hP⟩ := loopR N 0 (by omega) _ hB
  refine ⟨_, B4, EX.seq _ _ _ _ _ _ _ _ _ E1 (EX.seq _ _ _ _ _ _ _ _ _ E2
    (EX.seq _ _ _ _ _ _ _ _ _ E3 (EX.seq _ _ _ _ _ _ _ _ _ E4 (EX.skip _)))), ?_, hP⟩
  have : cC 0 = 2 := by decide
  rw [this]; simp at ht4; omega

theorem sfor_frameV (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (hoi : one ≠ i) (hoc : one ≠ c) (body : HS)
    (hbi : i ∉ wv body) (hbc : c ∉ wv body) (hbo : one ∉ wv body) (hbl : lim ∉ wv body)
    (N : ℕ) (cost : ℕ → ℕ) (Inv : ℕ → ISt → Prop) (A : ISt)
    (hN : A.v lim = N) (hone : A.v one = 1) (hNW : (N : ℤ) < 2 ^ (W - 1))
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w))
    (h0 : Inv 0 A)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k →
      (∀ z, z ∉ wv (sfor i c lim one body) → B.v z = A.v z) →
      (∀ t, t ∉ wa body → B.a t = A.a t) →
      XN W O body B (cost k) (Inv (k + 1))) :
    XN W O (sfor i c lim one body) A ((∑ k ∈ Finset.range N, (cost k + 7)) + 20) (fun B => Inv N B ∧
      (∀ z, z ∉ wv (sfor i c lim one body) → B.v z = A.v z) ∧
      (∀ t, t ∉ wa body → B.a t = A.a t) ∧ (we body = false → B.e = A.e)) := by
  have hwv : ∀ z, z ∉ wv (sfor i c lim one body) → z ∉ wv body ∧ z ≠ i ∧ z ≠ c := by
    intro z hz
    simp only [sfor, seqs, wv, List.mem_append, List.mem_singleton, not_or, List.not_mem_nil,
      or_false] at hz
    tauto
  let Inv' : ℕ → ISt → Prop := fun k B => Inv k B ∧
    (∀ z, z ∉ wv (sfor i c lim one body) → B.v z = A.v z) ∧
    (∀ t, t ∉ wa body → B.a t = A.a t) ∧ (we body = false → B.e = A.e)
  have := sfor_runsV (W := W) (O := O) i c lim one hic hli hlc hoi hoc body N cost Inv' A hN hone hNW
    ?_ ⟨h0, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ ?_
  · exact this
  · intro k B w ⟨h1, h2, h3, h4⟩
    refine ⟨⟨(hInv k B w h1).1, fun z hz => ?_, h3, h4⟩, ⟨(hInv k B w h1).2, fun z hz => ?_, h3, h4⟩⟩
    · have := hwv z hz; simp [ISt.setv_v, this.2.1, h2 z hz]
    · have := hwv z hz; simp [ISt.setv_v, this.2.2, h2 z hz]
  · intro k hk B ⟨h1, h2, h3, h4⟩ hi hc ho
    have R := (hstep k hk B h1 hi h2 h3).frame
    refine R.mono le_rfl ?_
    rintro B' ⟨p1, f1, f2, f3⟩
    refine ⟨⟨p1, fun z hz => ?_, fun t ht => ?_, fun hw => ?_⟩, ?_, ?_, ?_⟩
    · rw [f1 z (hwv z hz).1, h2 z hz]
    · rw [f2 t ht, h3 t ht]
    · rw [f3 hw, h4 hw]
    · rw [f1 i hbi, hi]
    · rw [f1 c hbc, hc]
    · rw [f1 one hbo, ho]

theorem spx_sum_range_getD {α : Type} (l : List α) (g : α → ℕ) (d : α) :
    ∀ n, n ≤ l.length → ∑ k ∈ Finset.range n, g (l.getD k d) = ((l.take n).map g).sum := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ, ih (by omega), spx_take_succ l n d (by omega)]
    simp

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def qsOf (U : ℕ) (cs : List (INode × ℕ)) : List IntegerQuery :=
  cs.map (fun p => (compOf p.1 p.2).query U)

def d0 : INode × ℕ := (⟨0, 0, [], [], []⟩, 0)

theorem spx_sum_take_le {α : Type} (l : List α) (f : α → ℕ) (n : ℕ) :
    ((l.take n).map f).sum ≤ (l.map f).sum := by
  have h := List.take_append_drop n l
  have : (l.map f).sum = ((l.take n ++ l.drop n).map f).sum := by rw [h]
  rw [this, List.map_append, List.sum_append]; omega

theorem spx_qs_getD (U : ℕ) (cs : List (INode × ℕ)) (k : ℕ) (hk : k < cs.length) :
    (qsOf U cs).getD k ((compOf d0.1 d0.2).query U) =
      (compOf (cs.getD k d0).1 (cs.getD k d0).2).query U := by
  unfold qsOf
  exact spx_getD_map cs (fun p => (compOf p.1 p.2).query U) k d0 hk

theorem spx_cq_n (nd : INode) (κ U : ℕ) : ((compOf nd κ).query U).graph.n = nIOf nd κ := by
  rw [spx_cq]

theorem spx_cq_m (nd : INode) (κ U : ℕ) :
    ((compOf nd κ).query U).graph.arcs.length = nd.arcs.length + hnOf κ nd.J.length := by
  rw [spx_cq]; simp [spx_Hof_length]

theorem spx_mapA_length (Q : IntegerQuery) (off : ℕ) : (mapA Q off).length = Q.graph.arcs.length := by
  simp [mapA]

def wTot (U : ℕ) (cs : List (INode × ℕ)) : ℕ :=
  ∑ k ∈ Finset.range cs.length, (wCost (cs.getD k d0).1 (cs.getD k d0).2 + 7)

theorem spx_wTot (U : ℕ) (cs : List (INode × ℕ)) :
    wTot U cs = 700 * nsum (qsOf U cs) + 700 * (joinArcs (qsOf U cs) 2).length + 707 * cs.length := by
  unfold wTot
  rw [spx_sum_range_getD cs (fun p => wCost p.1 p.2 + 7) d0 cs.length le_rfl, List.take_length,
    spx_joinArcs_length]
  unfold nsum qsOf
  simp only [List.map_map]
  induction cs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]
    simp only [Function.comp, wCost, spx_cq_n, spx_cq_m]
    ring

theorem spx_writer (K : ℕ) (hK : KB W K) (A : ISt) (U q : ℕ) (cs : List (INode × ℕ))
    (h0 : A.v 0 = 1) (h1 : A.v 1 = U) (h5 : A.v 5 = ((q + 4 : ℕ) : ℤ)) (h6 : A.v 6 = 2)
    (h7 : A.v 7 = 0) (h50 : A.v 50 = cs.length)
    (hcs : ∀ i < cs.length, 0 ≤ A.a 26 i ∧ (A.a 26 i).toNat + nodeSz (cs.getD i d0).1 ≤ q ∧
      NodeAtI A (A.a 26 i).toNat (cs.getD i d0).1 ∧ A.a 27 i = (cs.getD i d0).2)
    (hcw : ∀ i < cs.length, CW (cs.getD i d0).1 (cs.getD i d0).2)
    (hKq : q + 4 * (joinN (qsOf U cs) + (joinArcs (qsOf U cs) 2).length + cs.length + 2) ≤ K) :
    XN W O (sfor 2 3 50 0 wbody) A (wTot U cs + 20) (fun B =>
      B.v 5 = ((q + 4 + 3 * (joinArcs (qsOf U cs) 2).length : ℕ) : ℤ) ∧
      B.v 6 = (joinN (qsOf U cs) : ℤ) ∧ B.v 7 = ((joinArcs (qsOf U cs) 2).length : ℤ) ∧
      ArcsAt B.e (q + 4) (joinArcs (qsOf U cs) 2) ∧
      (∀ b, (b < q + 4 ∨ q + 4 + 3 * (joinArcs (qsOf U cs) 2).length ≤ b) → B.e b = A.e b) ∧
      (∀ j < cs.length, B.a 28 j = ((2 + nsum ((qsOf U cs).take j) : ℕ) : ℤ)) ∧
      (∀ z, z ∉ wv (sfor 2 3 50 0 wbody) → B.v z = A.v z) ∧
      (∀ t, t ∉ wa wbody → B.a t = A.a t)) := by
  set qs := qsOf U cs with hqs
  have hlen : qs.length = cs.length := by simp [hqs, qsOf]
  have hMle : ∀ k, (joinArcs (qs.take k) 2).length ≤ (joinArcs qs 2).length := by
    intro k; rw [spx_joinArcs_length, spx_joinArcs_length]
    exact spx_sum_take_le _ _ _
  have hNle : ∀ k, nsum (qs.take k) ≤ nsum qs := fun k => spx_nsum_le qs k
  have hJN : joinN qs = 2 + nsum qs := rfl
  have L := sfor_frameV (W := W) (O := O) 2 3 50 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) wbody (by decide) (by decide) (by decide) (by decide) cs.length
    (fun k => wCost (cs.getD k d0).1 (cs.getD k d0).2)
    (fun k B => B.v 5 = ((q + 4 + 3 * (joinArcs (qs.take k) 2).length : ℕ) : ℤ) ∧
      B.v 6 = ((2 + nsum (qs.take k) : ℕ) : ℤ) ∧ B.v 7 = ((joinArcs (qs.take k) 2).length : ℤ) ∧
      ArcsAt B.e (q + 4) (joinArcs (qs.take k) 2) ∧
      (∀ b, (b < q + 4 ∨ q + 4 + 3 * (joinArcs (qs.take k) 2).length ≤ b) → B.e b = A.e b) ∧
      (∀ j < k, B.a 28 j = ((2 + nsum (qs.take j) : ℕ) : ℤ))) A h50 h0
    (kb_lt hK (by push_cast; omega))
    (fun k B w h => ⟨by simpa using h, by simpa using h⟩)
    ⟨by simpa [joinArcs] using h5, by simpa [nsum] using h6, by simpa [joinArcs] using h7,
      by intro j hj; simp [joinArcs] at hj, fun b _ => rfl, fun j hj => absurd hj (by omega)⟩ ?_
  · refine L.mono (by unfold wTot; omega) ?_
    rintro B ⟨⟨b5, b6, b7, b3, b4, b28⟩, f1, f2, f3⟩
    rw [← hlen, List.take_length] at b5 b6 b7 b3 b4
    exact ⟨b5, by rw [b6]; rfl, b7, b3, b4, b28, f1, f2⟩
  · intro k hk B ⟨c5, c6, c7, c3, c4, c28⟩ hBk hBf hBa
    obtain ⟨hp0, hpsz, hpN, hpk⟩ := hcs k hk
    have hc := hcw k hk
    set nd := (cs.getD k d0).1
    set κ := (cs.getD k d0).2
    set p := (A.a 26 k).toNat
    have hqk : qs.getD k ((compOf d0.1 d0.2).query U) = (compOf nd κ).query U :=
      spx_qs_getD U cs k hk
    have hJ1 := spx_joinArcs_take_succ qs k (by omega) ((compOf d0.1 d0.2).query U) 2
    have hN1 := spx_nsum_take_succ qs k (by omega) ((compOf d0.1 d0.2).query U)
    rw [hqk] at hJ1 hN1
    have hlenA := spx_mapA_length ((compOf nd κ).query U) (2 + nsum (qs.take k))
    rw [spx_cq_m] at hlenA
    have hMk := hMle (k + 1)
    have hNk := hNle (k + 1)
    rw [hJ1, List.length_append, hlenA] at hMk
    rw [hN1, spx_cq_n] at hNk
    have R := spx_wbody (O := O) K hK B k p κ (2 + nsum (qs.take k))
      (q + 4 + 3 * (joinArcs (qs.take k) 2).length) (joinArcs (qs.take k) 2).length U nd
      (by rw [hBf 0 (by decide), h0]) (by rw [hBf 1 (by decide), h1]) hBk c5 c6 c7
      (by rw [hBa 26 (by decide)]; simp [p]; omega) (by rw [hBa 27 (by decide), hpk])
      (spx_nodeAt_mono hpN (fun a ha => c4 a (Or.inl (by omega)))) (by omega) (by omega) hc
      (by omega) (by omega) (by omega)
    refine R.mono le_rfl ?_
    rintro B' ⟨d5, d6, d7, d3, d4, d28, d28', df, da⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [d5, hJ1, List.length_append, hlenA]; push_cast; ring
    · rw [d6, hN1, spx_cq_n]; push_cast; ring
    · rw [d7, hJ1, List.length_append, hlenA]; push_cast; ring
    · rw [hJ1]
      apply spx_arcsAt_append
      · exact spx_arcsAt_congr c3 (fun x h1 h2 => d4 x (Or.inl h2))
      · exact d3
    · intro b hb
      rw [hJ1, List.length_append, hlenA] at hb
      rw [d4 b (by omega), c4 b (by omega)]
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; rw [d28]
      · rw [d28' j hjk, c28 j (by omega)]

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spx_joinArcs_cap (qs : List IntegerQuery) (off : ℕ) (e : IntegerArc)
    (he : e ∈ joinArcs qs off) : ∃ Q ∈ qs, ∃ a ∈ Q.graph.arcs, e.capacity = a.capacity := by
  induction qs generalizing off with
  | nil => simp [joinArcs] at he
  | cons Q l ih =>
    simp only [joinArcs, List.mem_append, List.mem_map] at he
    rcases he with ⟨a, ha, rfl⟩ | he
    · exact ⟨Q, by simp, a, ha, rfl⟩
    · obtain ⟨Q', hQ', a, ha, h⟩ := ih _ he
      exact ⟨Q', by simp [hQ'], a, ha, h⟩

theorem spx_readEI_eq (e : ℕ → ℤ) (q N : ℕ) (l : List IntegerArc) (hN : e q = N)
    (hM : e (q + 1) = l.length) (h2 : e (q + 2) = 0) (h3 : e (q + 3) = 1)
    (hA : ArcsAt e (q + 4) l) : readEI e q = ⟨⟨N, l⟩, 0, 1⟩ := by
  simp only [readEI, hN, hM, h2, h3, Int.toNat_natCast]
  simp only [show (0 : ℤ).toNat = 0 by rfl, show (1 : ℤ).toNat = 1 by rfl]
  congr 2
  apply List.ext_getElem (by simp)
  intro i h1 h2'
  simp only [List.getElem_map, List.getElem_range]
  simp only [List.length_map, List.length_range] at h1
  obtain ⟨a1, a2, a3⟩ := hA i h1
  rw [show q + 5 + 3 * i = q + 4 + 3 * i + 1 by omega, show q + 6 + 3 * i = q + 4 + 3 * i + 2 by omega,
    a1, a2, a3]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem spx_arcsAt_bound {e : ℕ → ℤ} {b : ℕ} {l : List IntegerArc} (K : ℕ) (hA : ArcsAt e b l)
    (hl : ∀ a ∈ l, a.tail ≤ K ∧ a.head ≤ K ∧ a.capacity ≤ K) :
    ∀ j, b ≤ j → j < b + 3 * l.length → 0 ≤ e j ∧ e j ≤ K := by
  intro j h1 h2
  obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 3 ∧ j = b + 3 * i + r := ⟨(j - b) / 3, (j - b) % 3, by omega, by omega⟩
  have hi : i < l.length := by omega
  obtain ⟨a1, a2, a3⟩ := hA i hi
  have hm : l.getD i default ∈ l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
  obtain ⟨b1, b2, b3⟩ := hl _ hm
  interval_cases r
  · rw [show b + 3 * i + 0 = b + 3 * i by omega, a1]; constructor <;> push_cast <;> omega
  · rw [a2]; constructor <;> push_cast <;> omega
  · rw [a3]; constructor <;> push_cast <;> omega

def FrontPost (A : ISt) (U q : ℕ) (cs : List (INode × ℕ)) (X : Finset ℕ) (Bf : ISt) : Prop :=
  Bf.v 0 = 1 ∧ Bf.v 1 = U ∧ Bf.v 6 = (joinN (qsOf U cs) : ℤ) ∧
  Bf.v 7 = ((joinArcs (qsOf U cs) 2).length : ℤ) ∧
  Bf.v 33 = ((q + 4 + 4 * (joinArcs (qsOf U cs) 2).length : ℕ) : ℤ) ∧
  Bf.v 56 = ((q + 4 + 4 * (joinArcs (qsOf U cs) 2).length + joinN (qsOf U cs) : ℕ) : ℤ) ∧
  (∀ z : Fin NV, 50 ≤ z.val → z ≠ 56 → Bf.v z = A.v z) ∧
  (∀ t, t ≠ 28 → t ≠ 29 → Bf.a t = A.a t) ∧
  (∀ j < cs.length, Bf.a 28 j = ((2 + nsum ((qsOf U cs).take j) : ℕ) : ℤ)) ∧
  (∀ b < q, Bf.e b = A.e b) ∧
  (∀ x < joinN (qsOf U cs), Bf.e (q + 4 + 4 * (joinArcs (qsOf U cs) 2).length + x) =
    if x ∈ X then 1 else 0) ∧
  (∀ b, q + 4 + 4 * (joinArcs (qsOf U cs) 2).length + joinN (qsOf U cs) ≤ b → Bf.e b = A.e b)

theorem spx_preW (A : ISt) (q L : ℕ) (hq : A.v 56 = q) (hL : A.v 59 = L) :
    swp W preW (fun A1 => A1.v 0 = 1 ∧ A1.v 1 = ((2 * L : ℕ) : ℤ) ∧ A1.v 4 = q ∧
      A1.v 5 = ((q + 4 : ℕ) : ℤ) ∧ A1.v 6 = 2 ∧ A1.v 7 = 0 ∧
      (∀ z, z ∉ wv preW → A1.v z = A.v z) ∧ A1.a = A.a ∧ A1.e = A.e) A := by
  simp (config := {decide := true}) only [preW, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ↓reduceIte, hq, hL]
  repeat' (first | apply And.intro | intro)
  all_goals first
    | trivial
    | (push_cast; ring)
    | skip
  rename_i z hz
  simp (config := {decide := true}) only [wv, preW, seqs, List.mem_cons, List.mem_append,
    List.not_mem_nil, not_or, List.nil_append, List.append_nil] at hz
  simp [hz]

theorem spx_headW (K : ℕ) (hK : KB W K) (A : ISt) (q N M : ℕ) (h0 : A.v 0 = 1) (h4 : A.v 4 = q)
    (h5 : A.v 5 = ((q + 4 + 3 * M : ℕ) : ℤ)) (h6 : A.v 6 = N) (h7 : A.v 7 = M) (hq : q + 4 ≤ K) :
    swp W headW (fun A1 => A1.e q = N ∧ A1.e (q + 1) = M ∧ A1.e (q + 2) = 0 ∧ A1.e (q + 3) = 1 ∧
      (∀ b, (b < q ∨ q + 4 ≤ b) → A1.e b = A.e b) ∧ A1.v 32 = ((q + 4 + 3 * M : ℕ) : ℤ) ∧
      A1.v 4 = q ∧ (∀ z, z ∉ wv headW → A1.v z = A.v z) ∧ A1.a = A.a) A := by
  simp (config := {decide := true}) only [headW, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ISt.sete_v, ISt.sete_a, ISt.sete_e, ↓reduceIte, h0, h4, h5, h6, h7, Int.toNat_natCast, spx_tn1,
    spx_tn2, spx_tn3]
  unfold KB at hK
  generalize (2 : ℤ) ^ (W - 1) = P at *
  repeat' (first | apply And.intro | intro)
  all_goals first
    | trivial
    | omega
    | (simp; done)
    | skip
  rename_i z hz
  simp (config := {decide := true}) only [wv, headW, seqs, List.mem_cons, List.mem_append,
    List.not_mem_nil, not_or, List.nil_append, List.append_nil] at hz
  simp [hz]

theorem spx_hi_preW : ∀ z : Fin NV, 50 ≤ z.val → z ∉ wv preW := by decide
theorem spx_hi_wr : ∀ z : Fin NV, 50 ≤ z.val → z ∉ wv (sfor 2 3 50 0 wbody) := by decide
theorem spx_hi_headW : ∀ z : Fin NV, 50 ≤ z.val → z ∉ wv headW := by decide
theorem spx_wa_wbody : ∀ t : Fin NA, t ≠ 28 → t ≠ 29 → t ∉ wa wbody := by decide

def frontCost (U : ℕ) (cs : List (INode × ℕ)) : ℕ :=
  wTot U cs + 300 + flowCost (joinQ (qsOf U cs))

theorem spx_front (K : ℕ) (hK : KB W K) (A : ISt) (L q : ℕ) (cs : List (INode × ℕ))
    (hq : A.v 56 = q) (hL : A.v 59 = L) (h50 : A.v 50 = cs.length)
    (hcs : ∀ i < cs.length, 0 ≤ A.a 26 i ∧ (A.a 26 i).toNat + nodeSz (cs.getD i d0).1 ≤ q ∧
      NodeAtI A (A.a 26 i).toNat (cs.getD i d0).1 ∧ A.a 27 i = (cs.getD i d0).2)
    (hcw : ∀ i < cs.length, CW (cs.getD i d0).1 (cs.getD i d0).2)
    (hval : ∀ Q ∈ qsOf (2 * L) cs, Q.Valid)
    (hcap : ∀ Q ∈ qsOf (2 * L) cs, ∀ a ∈ Q.graph.arcs, a.capacity ≤ K)
    (hKq : q + 4 * (joinN (qsOf (2 * L) cs) + (joinArcs (qsOf (2 * L) cs) 2).length + cs.length + 2) ≤ K)
    (c2 : ℕ) (P : ISt → Prop)
    (hcont : ∀ Bf, FrontPost A (2 * L) q cs (O (joinQ (qsOf (2 * L) cs))).shore Bf →
      XN W O (sfor 2 3 50 0 dbody) Bf c2 P) :
    ∃ t B', EX W O blockProg A t [joinQ (qsOf (2 * L) cs)] B' ∧
      t ≤ frontCost (2 * L) cs + c2 ∧ P B' := by
  set U := 2 * L
  set qs := qsOf U cs with hqs
  set M := (joinArcs qs 2).length
  set N := joinN qs
  have hNN : 2 ≤ N := by simp [N, joinN]

  obtain ⟨t1, A1, E1, ht1, a0, a1, a4, a5, a6, a7, af, aa, ae⟩ :=
    swp_ok (O := O) _ _ _ (spx_preW (W := W) A q L hq hL)
  have hA1 : ∀ z : Fin NV, 50 ≤ z.val → A1.v z = A.v z := fun z hz => af z (spx_hi_preW z hz)

  obtain ⟨t2, A2, E2, ht2, b5, b6, b7, b3, b4, b28, bf, ba⟩ := spx_writer (O := O) K hK A1 U q cs a0
    a1 a5 a6 a7 (by rw [hA1 50 (by decide), h50])
    (fun i hi => by
      obtain ⟨c1, c2, c3, c4⟩ := hcs i hi
      rw [aa]; exact ⟨c1, c2, spx_nodeAt_mono c3 (fun a _ => by rw [ae]), c4⟩) hcw hKq
  have hA2 : ∀ z : Fin NV, 50 ≤ z.val → A2.v z = A.v z := fun z hz => by
    rw [bf z (spx_hi_wr z hz), hA1 z hz]
  have d0' : A2.v 0 = 1 := by rw [bf 0 (by decide), a0]
  have d4 : A2.v 4 = q := by rw [bf 4 (by decide), a4]

  obtain ⟨t3, A3, E3, ht3, g0, g1, g2, g3, g4, g32, g4', gf, ga⟩ := swp_ok (O := O) _ _ _
    (spx_headW (W := W) K hK A2 q N M d0' d4 b5 b6 b7 (by omega))
  have hA3e : ArcsAt A3.e (q + 4) (joinArcs qs 2) :=
    spx_arcsAt_congr b3 (fun x h1 h2 => g4 x (Or.inr h1))
  have hR : readEI A3.e q = joinQ qs := by
    rw [spx_readEI_eq A3.e q N (joinArcs qs 2) g0 g1 g2 g3 hA3e]; rfl
  have hJV := spx_joinQ_valid qs hval
  have hcapJ : ∀ a ∈ joinArcs qs 2, a.tail ≤ K ∧ a.head ≤ K ∧ a.capacity ≤ K := by
    intro a ha
    have h1 := hJV.1.2 a ha
    obtain ⟨Q, hQ, a', ha', hc⟩ := spx_joinArcs_cap qs 2 a ha
    have := hcap Q hQ a' ha'
    simp only [joinQ] at h1
    refine ⟨by omega, by omega, by omega⟩
  have hreq : ReqOK W A3.e (A3.v 4).toNat := by
    rw [g4', Int.toNat_natCast]
    intro j h1 h2
    rw [g1, Int.toNat_natCast] at h2
    have hKl := kb_lt hK (z := (K : ℤ)) le_rfl
    by_cases hj : j < q + 4
    · have : j = q ∨ j = q + 1 ∨ j = q + 2 ∨ j = q + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [g0]; constructor <;> push_cast <;> omega
      · rw [g1]; constructor <;> push_cast <;> omega
      · rw [g2]; constructor <;> omega
      · rw [g3]; constructor <;> omega
    · obtain ⟨c1, c2⟩ := spx_arcsAt_bound K hA3e hcapJ j (by omega) (by omega)
      exact ⟨c1, by omega⟩

  have E4 := EX.flow (W := W) (O := O) 4 32 A3 (by rw [g4']; omega) (kb_lt hK (by rw [g4']; push_cast; omega))
    (by rw [g32]; omega) (kb_lt hK (by rw [g32]; push_cast; omega)) hreq
    (by rw [g4', Int.toNat_natCast, hR]; exact hJV)
  set A4 := flowSt O A3 4 32

  have E5 := EX.add (W := W) (O := O) 33 32 7 A4
  have E6 := EX.add (W := W) (O := O) 27 33 6 (A4.setv 33 (A4.v 32 + A4.v 7))
  have E7 := EX.mov (W := W) (O := O) 56 27 ((A4.setv 33 (A4.v 32 + A4.v 7)).setv 27
    ((A4.setv 33 (A4.v 32 + A4.v 7)).v 33 + (A4.setv 33 (A4.v 32 + A4.v 7)).v 6))
  set Bf := ((A4.setv 33 (A4.v 32 + A4.v 7)).setv 27
    ((A4.setv 33 (A4.v 32 + A4.v 7)).v 33 + (A4.setv 33 (A4.v 32 + A4.v 7)).v 6)).setv 56
    (((A4.setv 33 (A4.v 32 + A4.v 7)).setv 27
    ((A4.setv 33 (A4.v 32 + A4.v 7)).v 33 + (A4.setv 33 (A4.v 32 + A4.v 7)).v 6)).v 27) with hBf
  have hA3v : ∀ z, z ∉ wv headW → z ∉ wv (sfor 2 3 50 0 wbody) → z ∉ wv preW → A3.v z = A.v z :=
    fun z h1 h2 h3 => by rw [gf z h1, bf z h2, af z h3]
  have v7 : A3.v 7 = M := by rw [gf 7 (by decide), b7]
  have v6 : A3.v 6 = N := by rw [gf 6 (by decide), b6]
  have hA4e : A4.e = writeEI A3.e (q + 4 + 3 * M) (joinQ qs) (O (joinQ qs)) := by
    simp only [A4, flowSt, g32, g4', Int.toNat_natCast, hR]
  have eN : N = joinN (qsOf U cs) := rfl
  have eM : M = (joinArcs (qsOf U cs) 2).length := rfl
  have hFP : FrontPost A U q cs (O (joinQ qs)).shore Bf := by
    have e1 : ∀ b, (b < q + 4 + 3 * M ∨ q + 4 + 3 * M + M + N ≤ b) → Bf.e b = A3.e b := by
      intro b hb
      simp only [hBf, ISt.setv_e, hA4e, writeEI]
      have hl : (joinQ qs).graph.arcs.length = M := rfl
      have hn : (joinQ qs).graph.n = N := rfl
      rw [hl, hn, if_neg (by omega), if_neg (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hBf, A4, flowSt, gf 0 (by decide), d0']
    · simp [hBf, A4, flowSt, gf 1 (by decide), bf 1 (by decide), a1, U]
    · simp [hBf, A4, flowSt, v6]; rfl
    · simp [hBf, A4, flowSt, v7]; rfl
    · simp [hBf, A4, flowSt, v7, g32]; push_cast; ring
    · simp [hBf, A4, flowSt, v7, v6, g32]; push_cast; ring
    · intro z hz hz56
      have h33 : z ≠ 33 := by intro h; subst h; exact absurd hz (by decide)
      have h27 : z ≠ 27 := by intro h; subst h; exact absurd hz (by decide)
      simp only [hBf, ISt.setv_v, hz56, h33, h27, if_false, A4, flowSt]
      rw [gf z (spx_hi_headW z hz), hA2 z hz]
    · intro t h1 h2
      simp only [hBf, ISt.setv_a, A4, flowSt]
      rw [ga, ba t (spx_wa_wbody t h1 h2), aa]
    · intro j hj
      simp only [hBf, ISt.setv_a, A4, flowSt]
      rw [ga]; exact b28 j hj
    · intro b hb
      rw [e1 b (Or.inl (by omega)), g4 b (Or.inl hb), b4 b (Or.inl (by omega)), ae]
    · intro x hx
      simp only [hBf, ISt.setv_e, hA4e, writeEI]
      have hl : (joinQ qs).graph.arcs.length = M := rfl
      have hn : (joinQ qs).graph.n = N := rfl
      rw [hl, hn, if_neg (by omega), if_pos (by omega),
        show q + 4 + 4 * M + x - (q + 4 + 3 * M) - M = x by omega]
    · intro b hb
      rw [e1 b (Or.inr (by omega)), g4 b (Or.inr (by omega)), b4 b (Or.inr (by omega)), ae]
  obtain ⟨t8, B8, E8, ht8, hP⟩ := hcont Bf hFP
  have E57 := EX.seq0 E5 (EX.seq0 E6 (EX.seq0 E7 (EX.skip (W := W) (O := O) Bf)))
  have EF := EX.seq _ _ _ _ _ _ _ _ _ E1 (EX.seq _ _ _ _ _ _ _ _ _ E2 (EX.seq _ _ _ _ _ _ _ _ _ E3
    (EX.seq _ _ _ _ _ _ _ _ _ E4 (EX.seq _ _ _ _ _ _ _ _ _ E57 (EX.seq _ _ _ _ _ _ _ _ _ E8
    (EX.skip (W := W) (O := O) B8))))))
  refine ⟨_, B8, by simpa [blockProg, seqs, postF, hR, g4'] using EF, ?_, hP⟩
  have c1 : scost preW ≤ 60 := by decide
  have c3 : scost headW ≤ 60 := by decide
  show _ ≤ wTot U cs + 300 + flowCost (joinQ qs) + c2
  omega

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spx_insB (K : ℕ) (hK : KB W K) (C : ISt) (x bb cm cnt bit : ℕ) (h20 : C.v 20 = x)
    (h33 : C.v 33 = bb) (h34 : C.v 34 = cnt) (hcm : C.a 29 x = cm) (hb : C.e (bb + cm) = bit)
    (hx : x ≤ K) (hbb : bb + cm ≤ K) :
    XN W O insB C 100 (fun C' => C'.v 34 = ((cnt + bit : ℕ) : ℤ) ∧ C'.a 22 x = bit ∧
      C'.a 23 x = cnt ∧ (∀ y, y ≠ x → C'.a 22 y = C.a 22 y ∧ C'.a 23 y = C.a 23 y)) := by
  have wx := kb_win hK hx
  refine (swp_ok (O := O) _ _ _ ?_).mono (by decide) (fun _ h => h)
  have hb' : C.e ((bb : ℤ) + (cm : ℤ)).toNat = bit := by
    rw [show ((bb : ℤ) + (cm : ℤ)).toNat = bb + cm by omega, hb]
  simp (config := {decide := true}) only [insB, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ISt.seta_v, ISt.seta_a, ISt.seta_e, ↓reduceIte, h20, h33, h34, hcm, Int.toNat_natCast, hb']
  unfold KB at hK
  generalize (2 : ℤ) ^ (W - 1) = P at *
  repeat' (first | apply And.intro | intro)
  all_goals first
    | trivial
    | omega
    | (push_cast; ring)
    | (simp_all; done)

theorem spx_insLoop (K : ℕ) (hK : KB W K) (A : ISt) (k bb : ℕ) (cmv : ℕ → ℕ) (S : Finset ℕ)
    (h0 : A.v 0 = 1) (h10 : A.v 10 = k) (h33 : A.v 33 = bb) (h34 : A.v 34 = 0)
    (hcm : ∀ x < k, A.a 29 x = cmv x)
    (hbit : ∀ x < k, A.e (bb + cmv x) = if x ∈ S then 1 else 0)
    (hk : k ≤ K) (hbb : ∀ x < k, bb + cmv x ≤ K) :
    XN W O (sfor 20 21 10 0 insB) A (k * 107 + 20) (fun B =>
      B.v 34 = (rankI S k : ℤ) ∧
      (∀ y < k, B.a 22 y = (if y ∈ S then 1 else 0) ∧ B.a 23 y = (rankI S y : ℤ)) ∧
      (∀ z, z ∉ wv (sfor 20 21 10 0 insB) → B.v z = A.v z) ∧
      (∀ t, t ≠ 22 → t ≠ 23 → B.a t = A.a t) ∧ B.e = A.e) := by
  have L := sfor_frame (W := W) (O := O) 20 21 10 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) insB (by decide) (by decide) (by decide) (by decide) k 100
    (fun x C => C.v 34 = (rankI S x : ℤ) ∧ C.e = A.e ∧
      ∀ y < x, C.a 22 y = (if y ∈ S then 1 else 0) ∧ C.a 23 y = (rankI S y : ℤ)) A h10 h0
    (kb_lt hK (by push_cast; omega))
    (fun x C w h => ⟨by simpa using h, by simpa using h⟩)
    ⟨by simp [h34, rankI], rfl, fun y hy => absurd hy (by omega)⟩ ?_
  · refine L.mono le_rfl ?_
    rintro B ⟨⟨b1, be, b2⟩, f1, f2, f3⟩
    exact ⟨b1, b2, f1, fun t h1 h2 => f2 t (by simp (config := {decide := true}) [wa, insB, seqs, h1, h2]),
      be⟩
  · intro x hx C ⟨c34, ce, cy⟩ hCi hCf hCa
    have R := (spx_insB (O := O) K hK C x bb (cmv x) (rankI S x) (if x ∈ S then 1 else 0) hCi
      (by rw [hCf 33 (by decide), h33]) c34 (by rw [hCa 29 (by decide), hcm x hx])
      (by rw [ce, hbit x hx]; split_ifs <;> simp) (by omega) (hbb x hx)).frame
    refine R.mono le_rfl ?_
    rintro C' ⟨⟨d34, d22, d23, dy⟩, -, -, de⟩
    refine ⟨by rw [d34, spx_rank_succ], by rw [de (by decide), ce], fun y hy => ?_⟩
    by_cases hyx : y = x
    · subst hyx; rw [d22, d23]; simp
    · rw [(dy y hyx).1, (dy y hyx).2]; exact cy y (by omega)

end ChenCapacityTerminals.Exact.SPI.SPX


end


