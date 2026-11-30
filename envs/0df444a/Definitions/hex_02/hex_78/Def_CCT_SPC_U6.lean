-- Prove2me | Definitions.hex_02.hex_78.Def_CCT_SPC_U6
-- name    : CCT_SPC_U6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:53:17.767992+00:00
-- url     : https://prove2.me/theorems/0278f285-37a8-4d2c-8b1f-be9b72108c5f
-- title:
--   Schedule-and-packing word program, support unit 6
-- statement:
--   Support unit 6 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPQ9`, `SPQ`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_51.hex_ed.Def_CCT_SPC_U5

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPQ

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def pSet : HS := .seq (.setc 0 0) (.seq (.mov 1 gN) (.sub 2 0 1))

def probeProg : HS := .seq pSet (.loop 2 oBody)

def ProbeSpecQ (probe : HS) : Prop :=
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

theorem spq_sum_ite (T : Finset ℕ) (a : ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (if k ∈ T then a else 0) = (listOf n T).length * a := by
  induction n with
  | zero => simp [listOf]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, spq_listOf_succ, List.length_append]
    split_ifs <;> simp [Nat.add_mul]

theorem spq_core_init (G : IntegerInput) (r : ℕ) (A : ISt) (c0 : ℕ × List ℕ) (T : Finset ℕ)
    (hF : Fresh A) (hI : IncAt A c0) (hc : c0.1 ≤ tcap G) (z : ℤ) :
    Core O G r A c0 T 0 [] ((A.setv 0 z).setv 1 G.n) := by
  have hv : ∀ y : Fin NV, 56 ≤ y.val → ((A.setv 0 z).setv 1 G.n).v y = A.v y := by
    intro y hy
    rw [ISt.setv_v, if_neg (fun e => by subst e; simp at hy), ISt.setv_v,
      if_neg (fun e => by subst e; simp at hy)]
  have hfp : fpOf ((A.setv 0 z).setv 1 G.n) = fpOf A := by unfold fpOf; rw [hv gFP (by decide)]
  obtain ⟨f1, f2⟩ := hF
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI
  refine ⟨by simp [listOf], rfl, by simp, fun y hy => hv y (by omega),
    ⟨by rw [hv gFP (by decide)]; exact f1, fun j hj => f2 j (by rw [hfp] at hj; exact hj)⟩,
    by rw [hfp], by simp [listOf, hfp], fun _ _ => rfl, ?_, by simpa [listOf, bestOf] using hc⟩
  simp only [listOf, List.range_zero, List.filter_nil, List.map_nil, bestOf, List.foldl_nil]
  exact ⟨by rw [hv gBV (by decide)]; exact i1, by rw [hv gBL (by decide)]; exact i2,
      by rw [hv gBP (by decide)]; exact i3, by rw [hv gBP (by decide), hfp]; exact i4,
      by rw [hv gBP (by decide)]; exact i5⟩

theorem spq_probe_final : ProbeSpecQ probeProg := by
  refine ⟨2000, ?_⟩
  intro W O G r T c0 A hG hr _ _ hGp hF hI hc hT hMem hInR hV
  have hB := spq_valB hV
  have hW : 1 ≤ W := spq_W1 (by omega)
  have hmsz : msz (prepG G r) + 1 = G.n + (prepG G r).arcs.length + 1 := by simp [msz, prepG]
  rw [hmsz] at hB ⊢
  generalize hX : G.n + (prepG G r).arcs.length + 1 = X at hB ⊢
  generalize hlen : (listOf G.n T).length = len at hB ⊢
  have hX1 : 1 ≤ X := by omega
  have hP1 : (4 * len + 8) * X ≤ 2000 * (len + 1) * X := Nat.mul_le_mul_right _ (by omega)
  have hP2 : X ≤ 2000 * (len + 1) * X := by nlinarith
  have hB' : 200 + 64 * (fpOf A + (4 * len + 8) * X) + 64 * tcap G < 2 ^ (W - 1) := by
    generalize (4 * len + 8) * X = Z at hP1 ⊢
    generalize 2000 * (len + 1) * X = Y at hP1 hP2 hB
    omega
  have hnX : G.n < X := by omega
  have hX2 : 200 + 64 * X < 2 ^ (W - 1) := by
    generalize 2000 * (len + 1) * X = Y at hP2 hB
    omega
  unfold probeProg
  refine spq_mono (c := scost pSet + ((∑ k ∈ Finset.range G.n,
      ((scost (.aget 3 aTF 0) + (((130 + (if k ∈ T then 1000 * X else 0)) + 5) + scost oTail)) + 5))
      + 5)) ?_ ?_ (fun _ _ h => h)
  · apply spq_seq
    have hgN : A.v 57 = G.n := hGp.hn
    unfold pSet
    apply spq_seqS; apply spq_setc (by decide)
    apply spq_seqS; apply spq_mov
    apply spq_sub
    apply spq_xr_gen
    intro S0 hS0
    have hInv : InvO O G r A c0 T 0 [] S0 := by
      rw [hS0]
      have h1 := spq_core_init (O := O) G r A c0 T hF hI hc 0
      rw [show (A.setv 0 0).v gN = G.n by simp [gN, hgN]]
      refine ⟨spq_core_setv h1 2 (by decide) _, by simp, by simp⟩
    clear hS0
    refine spq_mono (spq_loop hW 2 oBody G.n (fun k => scost (.aget 3 aTF 0) +
      (((130 + (if k ∈ T then 1000 * X else 0)) + 5) + scost oTail)) (InvO O G r A c0 T)
      (by exact_mod_cast (by omega : G.n ≤ 2 ^ (W - 1)))
      (fun k tr S _ h => h.2.2)
      (fun k tr S hk h => by
        have := spq_ostep G hG r hr A c0 T hT hMem hInR hGp (by rw [hlen, hX]; exact hB') k tr S hk h
        rw [hX] at this; exact this) S0 hInv) le_rfl ?_
    rintro tr A' ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, -, -⟩
    rw [hX, hlen] at c7
    have h4 : 4 * X * len ≤ 2000 * (len + 1) * X := by nlinarith
    refine ⟨by simp [c1], ⟨c6, fun t _ => by rw [c2], fun s _ => by rw [c2],
      c4 gN (by decide), c4 gR (by decide), c4 gL (by decide), c4 gD (by decide),
      by rw [c2], by rw [c2]⟩, c5, by omega, c8, by rw [c2], c9⟩
  · have hs : ∀ k, scost (.aget 3 aTF 0) + (((130 + (if k ∈ T then 1000 * X else 0)) + 5) +
        scost oTail) + 5 = 260 + (if k ∈ T then 1000 * X else 0) := by
      intro k; simp only [scost, oTail]; split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun k _ => hs k), Finset.sum_add_distrib, spq_sum_ite, hlen]
    simp only [scost, pSet, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

end ChenCapacityTerminals.Exact.SPI.SPQ


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPQ

open ChenCapacityTerminals.Exact.SPI

theorem spq_axioms_check : FinalSpec finProg ∧ ProbeSpecQ probeProg :=
  ⟨spq_fin_final, spq_probe_final⟩

end ChenCapacityTerminals.Exact.SPI.SPQ


end


