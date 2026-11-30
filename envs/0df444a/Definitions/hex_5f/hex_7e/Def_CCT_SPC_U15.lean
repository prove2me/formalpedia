-- Prove2me | Definitions.hex_5f.hex_7e.Def_CCT_SPC_U15
-- name    : CCT_SPC_U15
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:55:05.517323+00:00
-- url     : https://prove2.me/theorems/5f7e941b-1de2-521f-9f77-cb65b189f46e
-- title:
--   Schedule-and-packing word program, support unit 15
-- statement:
--   Support unit 15 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPX13`, `SPX14`, `SPX15`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_b1.hex_cb.Def_CCT_SPC_U14

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spx_lvB (K : ℕ) (hK : KB W K) (C : ISt) (ap val : ℕ) (a : IntegerArc) (bt bh : ℕ)
    (h0 : C.v 0 = 1) (h26 : C.v 26 = ap) (h35 : C.v 35 = val) (et : C.e ap = a.tail)
    (eh : C.e (ap + 1) = a.head) (ec : C.e (ap + 2) = a.capacity) (mt : C.a 22 a.tail = bt)
    (mh : C.a 22 a.head = bh) (hbt : bt ≤ 1) (hbh : bh ≤ 1) (hap : ap + 3 ≤ K) (ht : a.tail ≤ K)
    (hh : a.head ≤ K) (hv : val + a.capacity ≤ K) :
    XN W O lvB C 200 (fun C' => C'.v 26 = ((ap + 3 : ℕ) : ℤ) ∧
      C'.v 35 = ((val + if bt = 0 ∧ bh = 1 then a.capacity else 0 : ℕ) : ℤ)) := by
  have wt := kb_win hK ht
  have wh := kb_win hK hh
  refine (swp_ok (O := O) _ _ _ ?_).mono (by decide) (fun _ h => h)
  simp (config := {decide := true}) only [lvB, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ↓reduceIte, h0, h26, h35, Int.toNat_natCast, spx_tn1, spx_tn2, spx_tn3, et, eh, ec, mt, mh,
    show ap + 1 + 1 = ap + 2 by omega]
  unfold KB at hK
  simp only [ChenCapacityTerminals.Exact.SPI.InR]
  generalize (2 : ℤ) ^ (W - 1) = P at *
  repeat' (first | apply And.intro | intro)
  all_goals first
    | trivial
    | omega
    | (split_ifs with hh1 <;> omega)
    | (push_cast; ring)

theorem spx_valLoop (K : ℕ) (hK : KB W K) (A : ISt) (p : ℕ) (nd : INode) (S : Finset ℕ)
    (h0 : A.v 0 = 1) (h11 : A.v 11 = nd.arcs.length) (h26 : A.v 26 = ((p + 4 : ℕ) : ℤ))
    (h35 : A.v 35 = 0) (hN : NodeAtI A p nd)
    (hbits : ∀ y < nd.k, A.a 22 y = if y ∈ S then 1 else 0)
    (hend : ∀ e ∈ nd.arcs, e.tail < nd.k ∧ e.head < nd.k)
    (hcap : ∀ e ∈ nd.arcs, e.capacity ≤ K / (nd.arcs.length + 1))
    (hpK : p + nodeSz nd ≤ K) :
    XN W O (sfor 20 21 11 0 lvB) A (nd.arcs.length * 207 + 20) (fun B =>
      B.v 35 = (icut nd.arcs S : ℤ) ∧
      (∀ z, z ∉ wv (sfor 20 21 11 0 lvB) → B.v z = A.v z) ∧ B.a = A.a ∧ B.e = A.e) := by
  have hsz := hpK; unfold nodeSz at hsz
  have L := sfor_frame (W := W) (O := O) 20 21 11 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) lvB (by decide) (by decide) (by decide) (by decide) nd.arcs.length 200
    (fun j C => C.v 26 = ((p + 4 + 3 * j : ℕ) : ℤ) ∧ C.v 35 = (icut (nd.arcs.take j) S : ℤ) ∧
      C.e = A.e ∧ icut (nd.arcs.take j) S ≤ j * (K / (nd.arcs.length + 1))) A h11 h0
    (kb_lt hK (by push_cast; omega))
    (fun j C w h => ⟨by simpa using h, by simpa using h⟩)
    ⟨by simpa using h26, by simp [h35, icut], rfl, by simp [icut]⟩ ?_
  · refine L.mono le_rfl ?_
    rintro B ⟨⟨b26, b35, be, -⟩, f1, f2, f3⟩
    refine ⟨by rw [b35, List.take_of_length_le le_rfl], f1, funext fun t => f2 t (by simp [wa, lvB, seqs]), be⟩
  · intro j hj C ⟨c26, c35, ce, cb⟩ hCi hCf hCa
    have ha := hN.harc j hj
    have hmem : nd.arcs.getD j default ∈ nd.arcs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp
    have hte := hend _ hmem
    have hc := hcap _ hmem
    have hKd : (j + 1) * (K / (nd.arcs.length + 1)) ≤ K := by
      calc (j + 1) * (K / (nd.arcs.length + 1)) ≤ (nd.arcs.length + 1) * (K / (nd.arcs.length + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ K := Nat.mul_div_le K (nd.arcs.length + 1)
    have R := (spx_lvB (O := O) K hK C (p + 4 + 3 * j) (icut (nd.arcs.take j) S) (nd.arcs.getD j default)
      (if (nd.arcs.getD j default).tail ∈ S then 1 else 0)
      (if (nd.arcs.getD j default).head ∈ S then 1 else 0)
      (by rw [hCf 0 (by decide), h0]) c26 c35
      (by rw [ce, ha.1])
      (by rw [ce, show p + 4 + 3 * j + 1 = p + 5 + 3 * j by omega, ha.2.1])
      (by rw [ce, show p + 4 + 3 * j + 2 = p + 6 + 3 * j by omega, ha.2.2])
      (by rw [hCa 22 (by decide), hbits _ hte.1]; split_ifs <;> simp)
      (by rw [hCa 22 (by decide), hbits _ hte.2]; split_ifs <;> simp)
      (by split_ifs <;> simp) (by split_ifs <;> simp) (by nlinarith) (by omega) (by omega)
      (by nlinarith)).frame
    refine R.mono le_rfl ?_
    rintro C' ⟨⟨d26, d35⟩, -, -, de⟩
    have hic := spx_icut_take_succ nd.arcs S j hj
    refine ⟨by rw [d26]; push_cast; ring, ?_, by rw [de (by decide), ce], ?_⟩
    · rw [d35, hic]; congr 2
      by_cases h1 : (nd.arcs.getD j default).tail ∈ S <;>
        by_cases h2 : (nd.arcs.getD j default).head ∈ S <;> simp [h1, h2]
    · rw [hic]
      have : (if (nd.arcs.getD j default).tail ∉ S ∧ (nd.arcs.getD j default).head ∈ S then
        (nd.arcs.getD j default).capacity else 0) ≤ K / (nd.arcs.length + 1) := by
        split_ifs <;> omega
      nlinarith

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spx_wlB (K : ℕ) (hK : KB W K) (C : ISt) (x pb f ph : ℕ) (inS : Prop) [Decidable inS]
    (h0 : C.v 0 = 1) (h20 : C.v 20 = x) (h29 : C.v 29 = pb) (h56 : C.v 56 = f)
    (hb : C.a 22 x = if inS then 1 else 0) (hph : C.e (pb + x) = ph) (hx : x ≤ K)
    (hpb : pb + x ≤ K) (hf : f + 1 ≤ K) :
    XN W O wlB C 100 (fun C' => C'.v 56 = ((f + if inS then 1 else 0 : ℕ) : ℤ) ∧
      (inS → C'.e f = ph) ∧ (∀ b, b ≠ f → C'.e b = C.e b) ∧ (¬ inS → C'.e = C.e)) := by
  have wx := kb_win hK hx
  refine (swp_ok (O := O) _ _ _ ?_).mono (by decide) (fun _ h => h)
  have hph' : C.e ((pb : ℤ) + (x : ℤ)).toNat = ph := by
    rw [show ((pb : ℤ) + (x : ℤ)).toNat = pb + x by omega, hph]
  simp (config := {decide := true}) only [wlB, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ISt.sete_v, ISt.sete_a, ISt.sete_e, ↓reduceIte, h0, h20, h29, h56, Int.toNat_natCast, hb, hph']
  unfold KB at hK
  simp only [ChenCapacityTerminals.Exact.SPI.InR]
  generalize (2 : ℤ) ^ (W - 1) = P at *
  by_cases hs : inS <;> simp only [hs, if_true, if_false] <;>
    repeat' (first | apply And.intro | intro)
  all_goals first
    | trivial
    | omega
    | (exfalso; omega)
    | (push_cast; ring)
    | (simp_all; done)
    | skip

def plOf (S : Finset ℕ) (phv : ℕ → ℕ) (x : ℕ) : List ℕ := ((List.range x).filter (· ∈ S)).map phv

theorem spx_pl_succ (S : Finset ℕ) (phv : ℕ → ℕ) (x : ℕ) :
    plOf S phv (x + 1) = plOf S phv x ++ (if x ∈ S then [phv x] else []) := by
  unfold plOf; rw [spx_filter_range_succ, List.map_append]
  by_cases hx : x ∈ S <;> simp [hx]

theorem spx_pl_length (S : Finset ℕ) (phv : ℕ → ℕ) (x : ℕ) : (plOf S phv x).length = rankI S x := by
  simp [plOf, rankI]

theorem spx_wlLoop (K : ℕ) (hK : KB W K) (A : ISt) (k pb F : ℕ) (S : Finset ℕ) (phv : ℕ → ℕ)
    (h0 : A.v 0 = 1) (h10 : A.v 10 = k) (h29 : A.v 29 = pb) (h56 : A.v 56 = F)
    (hbits : ∀ y < k, A.a 22 y = if y ∈ S then 1 else 0)
    (hph : ∀ y < k, A.e (pb + y) = phv y)
    (hpF : pb + k ≤ F) (hFK : F + k + 1 ≤ K) :
    XN W O (sfor 20 21 10 0 wlB) A (k * 107 + 20) (fun B =>
      B.v 56 = ((F + rankI S k : ℕ) : ℤ) ∧
      (∀ j < rankI S k, B.e (F + j) = (((plOf S phv k).getD j 0 : ℕ) : ℤ)) ∧
      (∀ b, (b < F ∨ F + rankI S k ≤ b) → B.e b = A.e b) ∧
      (∀ z, z ∉ wv (sfor 20 21 10 0 wlB) → B.v z = A.v z) ∧ B.a = A.a) := by
  have L := sfor_frame (W := W) (O := O) 20 21 10 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) wlB (by decide) (by decide) (by decide) (by decide) k 100
    (fun x C => C.v 56 = ((F + rankI S x : ℕ) : ℤ) ∧
      (∀ j < rankI S x, C.e (F + j) = (((plOf S phv x).getD j 0 : ℕ) : ℤ)) ∧
      (∀ b, (b < F ∨ F + rankI S x ≤ b) → C.e b = A.e b)) A h10 h0
    (kb_lt hK (by push_cast; omega))
    (fun x C w h => ⟨by simpa using h, by simpa using h⟩)
    ⟨by simp [h56, rankI], fun j hj => absurd hj (by simp [rankI]), fun b _ => rfl⟩ ?_
  · refine L.mono le_rfl ?_
    rintro B ⟨⟨b1, b2, b3⟩, f1, f2, f3⟩
    exact ⟨b1, b2, b3, f1, funext fun t => f2 t (by simp [wa, wlB, seqs])⟩
  · intro x hx C ⟨c56, cl, cf⟩ hCi hCf hCa
    have hrx := spx_rank_le S x
    have R := spx_wlB (O := O) K hK C x pb (F + rankI S x) (phv x) (x ∈ S)
      (by rw [hCf 0 (by decide), h0]) hCi (by rw [hCf 29 (by decide), h29]) c56
      (by rw [hCa 22 (by simp [wa, wlB, seqs]), hbits x hx])
      (by rw [cf _ (Or.inl (by omega)), hph x hx]) (by omega) (by omega) (by omega)
    refine R.mono le_rfl ?_
    rintro C' ⟨d56, dS, dne, dn⟩
    have hrs := spx_rank_succ S x
    refine ⟨by rw [d56, hrs]; push_cast; ring, fun j hj => ?_, fun b hb => ?_⟩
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

theorem spx_wrl (K : ℕ) (hK : KB W K) (E : ISt) (k pb0 nJ F val : ℕ) (S : Finset ℕ)
    (phv : ℕ → ℕ) (h0 : E.v 0 = 1) (h10 : E.v 10 = k) (h14 : E.v 14 = pb0) (h15 : E.v 15 = nJ)
    (h35 : E.v 35 = val) (h56 : E.v 56 = F) (h34 : E.v 34 = (rankI S k : ℤ))
    (hbits : ∀ y < k, E.a 22 y = if y ∈ S then 1 else 0)
    (hph : ∀ y < k, E.e (pb0 + nJ + y) = phv y)
    (hpF : pb0 + nJ + k ≤ F) (hFK : F + k + 1 ≤ K) :
    XN W O wrl E (k * 107 + 30) (fun B =>
      B.v 61 = val ∧ B.v 62 = F ∧ B.v 63 = (rankI S k : ℤ) ∧ B.v 56 = ((F + rankI S k : ℕ) : ℤ) ∧
      (∀ j < rankI S k, B.e (F + j) = (((plOf S phv k).getD j 0 : ℕ) : ℤ)) ∧
      (∀ b, (b < F ∨ F + rankI S k ≤ b) → B.e b = E.e b) ∧
      (∀ z, z ∉ wv wrl → B.v z = E.v z) ∧ B.a = E.a) := by
  set E1 := E.setv 61 (E.v 35)
  set E2 := E1.setv 62 (E1.v 56)
  set E3 := E2.setv 63 (E2.v 34)
  set E4 := E3.setv 29 (E3.v 14 + E3.v 15)
  have g : ∀ z : Fin NV, z ≠ 61 → z ≠ 62 → z ≠ 63 → z ≠ 29 → E4.v z = E.v z := by
    intro z a b c d; simp [E4, E3, E2, E1, a, b, c, d]
  have L := spx_wlLoop (O := O) K hK E4 k (pb0 + nJ) F S phv
    (by rw [g 0 (by decide) (by decide) (by decide) (by decide), h0])
    (by rw [g 10 (by decide) (by decide) (by decide) (by decide), h10])
    (by simp [E4, E3, E2, E1, h14, h15])
    (by rw [g 56 (by decide) (by decide) (by decide) (by decide), h56])
    (by simpa [E4, E3, E2, E1] using hbits) (by simpa [E4, E3, E2, E1] using hph) hpF hFK
  have T : XN W O wrl E (2 + (2 + (2 + (1 + ((k * 107 + 20) + 0))))) _ :=
    XN.seq (swp_ok (O := O) (W := W) (.mov 61 35) (fun C => C = E1) E rfl) (fun C1 h1 => by
      subst h1
      exact XN.seq (swp_ok (O := O) (W := W) (.mov 62 56) (fun C => C = E2) E1 rfl) (fun C2 h2 => by
        subst h2
        exact XN.seq (swp_ok (O := O) (W := W) (.mov 63 34) (fun C => C = E3) E2 rfl) (fun C3 h3 => by
          subst h3
          exact XN.seq (swp_ok (O := O) (W := W) (.add 29 14 15) (fun C => C = E4) E3 rfl)
            (fun C4 h4 => by
              subst h4
              exact XN.seq L (fun C5 h5 => swp_ok (O := O) (W := W) .skip _ C5 h5)))))
  refine T.mono (by omega) ?_
  rintro B ⟨b56, bl, bf, bv, ba⟩
  have w : ∀ z : Fin NV, z ∉ wv (sfor 20 21 10 0 wlB) → z ≠ 61 → z ≠ 62 → z ≠ 63 → z ≠ 29 →
      B.v z = E.v z := by
    intro z a b c d e; rw [bv z a, g z b c d e]
  have v61 : B.v 61 = val := by
    rw [bv 61 (by decide)]; simp [E4, E3, E2, E1, h35]
  have v62 : B.v 62 = F := by
    rw [bv 62 (by decide)]; simp [E4, E3, E2, E1, h56]
  have v63 : B.v 63 = (rankI S k : ℤ) := by
    rw [bv 63 (by decide)]; simp [E4, E3, E2, E1, h34]
  refine ⟨v61, v62, v63, b56, bl, fun b hb => by rw [bf b hb]; rfl, fun z hz => ?_, by rw [ba]; rfl⟩
  simp (config := {decide := true}) only [wv, wrl, sfor, wlB, seqs, List.mem_cons, List.mem_append,
    List.not_mem_nil, not_or, List.nil_append, List.append_nil] at hz
  apply w z
  · simp (config := {decide := true}) only [wv, sfor, wlB, seqs, List.mem_cons, List.mem_append,
      List.not_mem_nil, not_or, List.nil_append, List.append_nil]; tauto
  all_goals tauto

def LeafQ (D : ISt) (F k : ℕ) (c' : ℕ × List ℕ) (B : ISt) : Prop :=
  IncAt B c' ∧ 0 ≤ B.v 56 ∧ F ≤ fpOf B ∧ fpOf B ≤ F + k ∧ (∀ b, (b < F ∨ fpOf B ≤ b) → B.e b = D.e b)

theorem spx_leafB (K : ℕ) (hK : KB W K) (D : ISt) (k pb0 nJ F U val : ℕ) (S : Finset ℕ)
    (phv : ℕ → ℕ) (c : ℕ × List ℕ) (h0 : D.v 0 = 1) (h1 : D.v 1 = U) (h10 : D.v 10 = k)
    (h14 : D.v 14 = pb0) (h15 : D.v 15 = nJ)
    (h35 : D.v 35 = val) (h56 : D.v 56 = F) (h34 : D.v 34 = (rankI S k : ℤ)) (hinc : IncAt D c)
    (hbits : ∀ y < k, D.a 22 y = if y ∈ S then 1 else 0)
    (hph : ∀ y < k, D.e (pb0 + nJ + y) = phv y)
    (hpF : pb0 + nJ + k ≤ F) (hFK : F + k + 1 ≤ K) (hv : val ≤ K) (hU : U ≤ K) (hc : c.1 ≤ K) :
    XN W O leafB D (k * 107 + 60) (LeafQ D F k
      (if val < U ∧ val < c.1 then (val, plOf S phv k) else c)) := by
  have hfp : fpOf D = F := by simp [fpOf, gFP, h56]
  have h61 : D.v 61 = c.1 := hinc.1
  have hKP : (200 : ℤ) * ((K : ℤ) + 1) ≤ 2 ^ (W - 1) := hK
  set D5 := D.setv 27 (D.v 35 - D.v 1)
  have keep : ∀ B : ISt, B = D5 → LeafQ D F k c B := by
    intro B hB; subst hB
    refine ⟨spx_incAt_mono hinc ⟨by simp [D5, gBV], by simp [D5, gBP], by simp [D5, gBL]⟩
      (by simp [fpOf, gFP, D5]) (fun a _ => by simp [D5]), by simp [D5, h56], ?_, ?_, ?_⟩
    · simp [fpOf, gFP, D5, h56]
    · simp [fpOf, gFP, D5, h56]
    · intro b _; simp [D5]
  have TB : ¬ D5.v 27 < 0 → XN W O .skip D5 0
      (LeafQ D F k (if val < U ∧ val < c.1 then (val, plOf S phv k) else c)) := by
    intro hge
    have hvU : ¬ val < U := by simp [D5, h35, h1] at hge; omega
    rw [if_neg (by tauto)]
    exact swp_ok (O := O) (W := W) .skip (LeafQ D F k c) D5 (keep D5 rfl)
  have TA : D5.v 27 < 0 → XN W O (seqs [.sub 27 35 61, .ite 27 wrl .skip]) D5 (k * 107 + 40)
      (LeafQ D F k (if val < U ∧ val < c.1 then (val, plOf S phv k) else c)) := by
    intro hlt
    have hvU : val < U := by simp [D5, h35, h1] at hlt; omega
    set D6 := D5.setv 27 (D5.v 35 - D5.v 61)
    have g : ∀ z : Fin NV, z ≠ 27 → D6.v z = D.v z := by intro z hz; simp [D6, D5, hz]
    have TA2 : D6.v 27 < 0 → XN W O wrl D6 (k * 107 + 30)
        (LeafQ D F k (if val < U ∧ val < c.1 then (val, plOf S phv k) else c)) := by
      intro hlt2
      have hvc : val < c.1 := by simp [D6, D5, h35, h61] at hlt2; omega
      have W1 := spx_wrl (O := O) K hK D6 k pb0 nJ F val S phv
        (by rw [g 0 (by decide), h0]) (by rw [g 10 (by decide), h10]) (by rw [g 14 (by decide), h14])
        (by rw [g 15 (by decide), h15]) (by rw [g 35 (by decide), h35]) (by rw [g 56 (by decide), h56])
        (by rw [g 34 (by decide), h34]) (by simpa [D6, D5] using hbits)
        (by simpa [D6, D5] using hph) hpF hFK
      refine W1.mono le_rfl ?_
      rintro B ⟨b61, b62, b63, b56, bl, bf, -, -⟩
      rw [if_pos ⟨hvU, hvc⟩]
      have fB : fpOf B = F + rankI S k := by simp only [fpOf, gFP, b56]; omega
      have hrk := spx_rank_le S k
      refine ⟨⟨by simp [gBV, b61], by simp [gBL, b63, spx_pl_length], by simp [gBP, b62],
        by simp [gBP, b62, fB, spx_pl_length], fun j hj => ?_⟩, by rw [b56]; omega,
        by omega, by omega, fun b hb => by rw [bf b (by omega)]; simp [D6, D5]⟩
      simp only [gBP, b62, Int.toNat_natCast]
      rw [spx_pl_length] at hj
      exact bl j hj
    have TB2 : ¬ D6.v 27 < 0 → XN W O .skip D6 0
        (LeafQ D F k (if val < U ∧ val < c.1 then (val, plOf S phv k) else c)) := by
      intro hge2
      have hvc : ¬ val < c.1 := by simp [D6, D5, h35, h61] at hge2; omega
      rw [if_neg (by tauto)]
      refine swp_ok (O := O) (W := W) .skip _ _ ?_
      simp only [swp]
      have := keep D5 rfl
      refine ⟨spx_incAt_mono this.1 ⟨by simp [D6, gBV], by simp [D6, gBP], by simp [D6, gBL]⟩
        (by simp [fpOf, gFP, D6]) (fun a _ => by simp [D6]), by simp [D6, D5, h56], ?_, ?_, ?_⟩
      · simp [fpOf, gFP, D6, D5, h56]
      · simp [fpOf, gFP, D6, D5, h56]
      · intro b _; simp [D6, D5]
    have hc6 : ChenCapacityTerminals.Exact.SPI.InR W (D6.v 27) := by
      simp only [D6, D5, ISt.setv_v]; simp [h35, h61]; exact kb_inr hK (by omega) (by omega)
    have T2 := XN.seq (swp_ok (O := O) (W := W) (.sub 27 35 61) (fun C => C = D6) D5 rfl)
      (fun C2 e2 => by
        subst e2
        exact XN.seq (XN.ite hc6 TA2 TB2) (fun B hB => swp_ok (O := O) (W := W) .skip _ B hB))
    exact T2.mono (by simp [scost]; omega) (fun _ h => h)
  have hc5 : ChenCapacityTerminals.Exact.SPI.InR W (D5.v 27) := by
    simp only [D5, ISt.setv_v]; simp [h35, h1]; exact kb_inr hK (by omega) (by omega)
  have T := XN.seq (swp_ok (O := O) (W := W) (.sub 27 35 1) (fun C => C = D5) D rfl)
    (fun C1 e1 => by
      subst e1
      exact XN.seq (XN.ite hc5 TA TB) (fun B hB => swp_ok (O := O) (W := W) .skip _ B hB))
  exact T.mono (by simp [scost]; omega) (fun _ h => h)

theorem spx_bestOf_leaf (c : ℕ × List ℕ) (U : ℕ) (nd : INode) (t : ℕ) (S : Finset ℕ) :
    bestOf c (compRes U (.leaf nd t) S).1 =
      if icut nd.arcs S < U ∧ icut nd.arcs S < c.1 then (icut nd.arcs S, plOf S nd.ph nd.k) else c := by
  simp only [compRes, leafVal, shoreList, plOf]
  by_cases h1 : icut nd.arcs S < U
  · by_cases h2 : icut nd.arcs S < c.1
    · simp [h1, h2, bestOf]
    · simp [h1, h2, bestOf]
  · simp [h1, bestOf]

theorem spx_leafP (K : ℕ) (hK : KB W K) (D : ISt) (p F U t : ℕ) (nd : INode) (S : Finset ℕ)
    (c : ℕ × List ℕ) (h0 : D.v 0 = 1) (h1 : D.v 1 = U) (hH : HdrOK D p 0 nd)
    (h56 : D.v 56 = F) (h34 : D.v 34 = (rankI S nd.k : ℤ)) (hinc : IncAt D c)
    (hbits : ∀ y < nd.k, D.a 22 y = if y ∈ S then 1 else 0) (hN : NodeAtI D p nd)
    (hpF : p + nodeSz nd ≤ F) (hFK : F + nd.k + 1 ≤ K)
    (hend : ∀ e ∈ nd.arcs, e.tail < nd.k ∧ e.head < nd.k)
    (hcap : ∀ e ∈ nd.arcs, e.capacity ≤ K / (nd.arcs.length + 1)) (hU : U ≤ K) (hc : c.1 ≤ K) :
    XN W O leafP D (nd.arcs.length * 207 + nd.k * 107 + 150) (fun B =>
      LeafQ D F nd.k (bestOf c (compRes U (.leaf nd t) S).1) B ∧
      (∀ z, z ∉ wv leafP → B.v z = D.v z) ∧ B.a = D.a) := by
  obtain ⟨g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩ := hH
  have hsz := hpF; unfold nodeSz at hsz
  have hval : icut nd.arcs S ≤ K := by
    have := spx_icut_le nd.arcs S _ hcap
    have h2 : nd.arcs.length * (K / (nd.arcs.length + 1)) ≤ K := by
      calc nd.arcs.length * (K / (nd.arcs.length + 1)) ≤ (nd.arcs.length + 1) * (K / (nd.arcs.length + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ K := Nat.mul_div_le K _
    omega
  set D1 := D.setv 35 0
  set D2 := D1.setv 27 4
  set D3 := D2.setv 26 (D2.v 8 + D2.v 27)
  have g3 : ∀ z : Fin NV, z ≠ 35 → z ≠ 27 → z ≠ 26 → D3.v z = D.v z := by
    intro z a b c; simp [D3, D2, D1, a, b, c]
  have L := spx_valLoop (O := O) K hK D3 p nd S (by rw [g3 0 (by decide) (by decide) (by decide), h0])
    (by rw [g3 11 (by decide) (by decide) (by decide), g11])
    (by simp [D3, D2, D1, g8]) (by simp [D3, D2, D1])
    (spx_nodeAt_mono hN (fun a _ => by simp [D3, D2, D1])) (by simpa [D3, D2, D1] using hbits)
    hend hcap (by unfold nodeSz; omega)
  have TB : ∀ D4 : ISt, (D4.v 35 = (icut nd.arcs S : ℤ) ∧
      (∀ z, z ∉ wv (sfor 20 21 11 0 lvB) → D4.v z = D3.v z) ∧ D4.a = D3.a ∧ D4.e = D3.e) →
      XN W O (seqs [leafB]) D4 (nd.k * 107 + 60)
        (LeafQ D F nd.k (bestOf c (compRes U (.leaf nd t) S).1)) := by
    rintro D4 ⟨d35, df, da, de⟩
    have hwl : ∀ z : Fin NV, z ≠ 20 → z ≠ 21 → z ≠ 22 → z ≠ 23 → z ≠ 24 → z ≠ 25 → z ≠ 26 →
        z ≠ 27 → z ≠ 28 → z ≠ 35 → D4.v z = D.v z := by
      intro z a b c d e f g h i j
      rw [df z (by simp (config := {decide := true}) [wv, sfor, lvB, seqs, a, b, c, d, e, f, g, h, i, j]),
        g3 z j h g]
    have hDe : D4.e = D.e := by rw [de]; simp [D3, D2, D1]
    have R := spx_leafB (O := O) K hK D4 nd.k (p + 5 + 3 * nd.arcs.length) nd.J.length F U
      (icut nd.arcs S) S nd.ph c
      (by rw [hwl 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h0])
      (by rw [hwl 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h1])
      (by rw [hwl 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), g10])
      (by rw [hwl 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), g14])
      (by rw [hwl 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), g15])
      d35
      (by rw [hwl 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h56])
      (by rw [hwl 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h34])
      (spx_incAt_mono hinc ⟨hwl 61 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        hwl 62 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        hwl 63 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
        (by simp only [fpOf, gFP]; rw [hwl 56 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
        (fun a _ => by rw [hDe]))
      (by rw [da]; simpa [D3, D2, D1] using hbits)
      (fun y hy => by rw [hDe]; exact hN.hph y hy) (by omega) hFK hval hU hc
    rw [spx_bestOf_leaf]
    have R2 := XN.seq R (fun B hB => swp_ok (O := O) (W := W) .skip _ B hB)
    refine R2.mono (by simp [scost]) ?_
    rintro B ⟨q1, q2, q3, q4, q5⟩
    exact ⟨q1, q2, q3, q4, fun b hb => by rw [q5 b hb, hDe]⟩
  have TA := XN.seq (swp_ok (O := O) (W := W) (.setc 35 0) (fun C => C = D1) D rfl) (fun C1 e1 => by
    subst e1
    exact XN.seq (swp_ok (O := O) (W := W) (.setc 27 4) (fun C => C = D2) D1 rfl) (fun C2 e2 => by
      subst e2
      exact XN.seq (swp_ok (O := O) (W := W) (.add 26 8 27) (fun C => C = D3) D2 rfl) (fun C3 e3 => by
        subst e3
        exact XN.seq L (fun B hB => swp_ok (O := O) (W := W) .skip _ B hB))))
  have T := (XN.seq TA TB).frame
  have c4 : cC 4 ≤ 20 := by decide
  refine T.mono (by simp [scost, cC_0]; omega) ?_
  rintro B ⟨hq, hv, ha, -⟩
  exact ⟨hq, hv, funext fun t => ha t (by simp [wa, leafP, leafA, leafB, wrl, lvB, wlB, sfor, seqs])⟩

end ChenCapacityTerminals.Exact.SPI.SPX


end

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spx_caB (K : ℕ) (hK : KB W K) (C : ISt) (w ap tv hv cap bsz cnt rtv rhv : ℕ)
    (tl hd : Prop) [Decidable tl] [Decidable hd]
    (h0 : C.v 0 = 1) (h5 : C.v 5 = w) (h26 : C.v 26 = ap) (h34 : C.v 34 = bsz) (h37 : C.v 37 = cnt)
    (et : C.e ap = tv) (eh : C.e (ap + 1) = hv) (ec : C.e (ap + 2) = cap)
    (bt : C.a 22 tv = if tl then 1 else 0) (bh : C.a 22 hv = if hd then 1 else 0)
    (rt : C.a 23 tv = rtv) (rh : C.a 23 hv = rhv)
    (hw : w + 3 ≤ K) (htv : tv ≤ K) (hhv : hv ≤ K) (hap : ap + 3 ≤ K) (hcnt : cnt + 1 ≤ K) :
    XN W O caB C 200 (fun C' => C'.v 26 = ((ap + 3 : ℕ) : ℤ) ∧
      C'.v 5 = ((w + if hd then 3 else 0 : ℕ) : ℤ) ∧ C'.v 37 = ((cnt + if hd then 1 else 0 : ℕ) : ℤ) ∧
      (hd → C'.e w = (if tl then rtv else bsz : ℕ) ∧ C'.e (w + 1) = rhv ∧ C'.e (w + 2) = cap) ∧
      (∀ b, (b < w ∨ w + 3 ≤ b) → C'.e b = C.e b) ∧ (¬ hd → C'.e = C.e)) := by
  have wt := kb_win hK htv
  have wh := kb_win hK hhv
  refine (swp_ok (O := O) _ _ _ ?_).mono (by decide) (fun _ h => h)
  have et' : C.e ((ap : ℤ)).toNat = tv := by simpa using et
  simp (config := {decide := true}) only [caB, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ISt.sete_v, ISt.sete_a, ISt.sete_e, ↓reduceIte, h0, h5, h26, h34, h37, Int.toNat_natCast, spx_tn1,
    spx_tn2, spx_tn3, et, eh, ec, bt, bh, rt, rh, if_false]
  unfold KB at hK
  simp only [ChenCapacityTerminals.Exact.SPI.InR]
  generalize (2 : ℤ) ^ (W - 1) = P at *
  by_cases hs : hd <;> by_cases ht : tl <;> simp only [hs, ht, if_true, if_false] <;>
    repeat' (first | apply And.intro | intro)
  all_goals first
    | trivial
    | omega
    | (exfalso; omega)
    | (push_cast; ring)
    | (simp_all; done)
    | skip

theorem spx_cjB (K : ℕ) (hK : KB W K) (C : ISt) (x hb w tv rtv cnt : ℕ) (inS : Prop) [Decidable inS]
    (h0 : C.v 0 = 1) (h16 : C.v 16 = hb) (h20 : C.v 20 = x) (h5 : C.v 5 = w) (h39 : C.v 39 = cnt)
    (et : C.e (hb + x) = tv) (bt : C.a 22 tv = if inS then 1 else 0) (rt : C.a 23 tv = rtv)
    (hx : hb + x ≤ K) (htv : tv ≤ K) (hw : w + 1 ≤ K) (hcnt : cnt + 1 ≤ K) :
    XN W O cjB C 100 (fun C' => C'.v 5 = ((w + if inS then 1 else 0 : ℕ) : ℤ) ∧
      C'.v 39 = ((cnt + if inS then 1 else 0 : ℕ) : ℤ) ∧
      (inS → C'.e w = rtv) ∧ (∀ b, b ≠ w → C'.e b = C.e b) ∧ (¬ inS → C'.e = C.e)) := by
  have wt := kb_win hK htv
  refine (swp_ok (O := O) _ _ _ ?_).mono (by decide) (fun _ h => h)
  have et' : C.e ((hb : ℤ) + (x : ℤ)).toNat = tv := by
    rw [show ((hb : ℤ) + (x : ℤ)).toNat = hb + x by omega, et]
  simp (config := {decide := true}) only [cjB, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ISt.sete_v, ISt.sete_a, ISt.sete_e, ↓reduceIte, h0, h16, h20, h5, h39, Int.toNat_natCast, et', bt, rt]
  unfold KB at hK
  simp only [ChenCapacityTerminals.Exact.SPI.InR]
  generalize (2 : ℤ) ^ (W - 1) = P at *
  by_cases hs : inS <;> simp only [hs, if_true, if_false] <;>
    repeat' (first | apply And.intro | intro)
  all_goals first
    | trivial
    | omega
    | (exfalso; omega)
    | (push_cast; ring)
    | (simp_all; done)
    | skip

theorem spx_cpB (K : ℕ) (hK : KB W K) (C : ISt) (x pb w ph : ℕ) (inS : Prop) [Decidable inS]
    (h0 : C.v 0 = 1) (h20 : C.v 20 = x) (h29 : C.v 29 = pb) (h5 : C.v 5 = w)
    (hb : C.a 22 x = if inS then 1 else 0) (hph : C.e (pb + x) = ph) (hx : x ≤ K)
    (hpb : pb + x ≤ K) (hw : w + 1 ≤ K) :
    XN W O cpB C 100 (fun C' => C'.v 5 = ((w + if inS then 1 else 0 : ℕ) : ℤ) ∧
      (inS → C'.e w = ph) ∧ (∀ b, b ≠ w → C'.e b = C.e b) ∧ (¬ inS → C'.e = C.e)) := by
  have wx := kb_win hK hx
  refine (swp_ok (O := O) _ _ _ ?_).mono (by decide) (fun _ h => h)
  have hph' : C.e ((pb : ℤ) + (x : ℤ)).toNat = ph := by
    rw [show ((pb : ℤ) + (x : ℤ)).toNat = pb + x by omega, hph]
  simp (config := {decide := true}) only [cpB, seqs, swp, ISt.setv_v, ISt.setv_a, ISt.setv_e,
    ISt.sete_v, ISt.sete_a, ISt.sete_e, ↓reduceIte, h0, h20, h29, h5, Int.toNat_natCast, hb, hph']
  unfold KB at hK
  simp only [ChenCapacityTerminals.Exact.SPI.InR]
  generalize (2 : ℤ) ^ (W - 1) = P at *
  by_cases hs : inS <;> simp only [hs, if_true, if_false] <;>
    repeat' (first | apply And.intro | intro)
  all_goals first
    | trivial
    | omega
    | (exfalso; omega)
    | (push_cast; ring)
    | (simp_all; done)
    | skip

end ChenCapacityTerminals.Exact.SPI.SPX


end


