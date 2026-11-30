-- Prove2me | Definitions.hex_51.hex_ed.Def_CCT_SPC_U5
-- name    : CCT_SPC_U5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:48:09.44324+00:00
-- url     : https://prove2.me/theorems/51ed9b26-61c4-5b02-974c-0f4be0481520
-- title:
--   Schedule-and-packing word program, support unit 5
-- statement:
--   Support unit 5 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPQ1`, `SPQ2`, `SPQ3`, `SPQ4`, `SPQ5`, `SPQ6` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_cd.hex_37.Def_CCT_SPC_U2

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPQ

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def scost : HS → ℕ
  | .seq a b => scost a + scost b
  | .ite _ a b => scost a + scost b + 5
  | .loop _ _ => 0
  | .flow _ _ => 0
  | .skip => 0
  | _ => 30

theorem spq_mono {s : HS} {A : ISt} {c c' : ℕ} {P P' : List IntegerQuery → ISt → Prop}
    (h : XR W O s A c P) (hc : c ≤ c') (hP : ∀ tr A', P tr A' → P' tr A') : XR W O s A c' P' := by
  obtain ⟨t, tr, A', E, ht, p⟩ := h
  exact ⟨t, tr, A', E, le_trans ht hc, hP _ _ p⟩

theorem spq_seq {a b : HS} {A : ISt} {c1 c2 : ℕ} {P : List IntegerQuery → ISt → Prop}
    (h : XR W O a A c1 (fun tr1 A1 => XR W O b A1 c2 (fun tr2 A2 => P (tr1 ++ tr2) A2))) :
    XR W O (.seq a b) A (c1 + c2) P := by
  obtain ⟨t1, tr1, A1, E1, ht1, t2, tr2, A2, E2, ht2, p⟩ := h
  exact ⟨t1 + t2, tr1 ++ tr2, A2, spi_hseq E1 E2, by omega, p⟩

theorem spq_seqS {a b : HS} {A : ISt} {P : List IntegerQuery → ISt → Prop}
    (h : XR W O a A (scost a) (fun tr1 A1 => XR W O b A1 (scost b)
      (fun tr2 A2 => P (tr1 ++ tr2) A2))) :
    XR W O (.seq a b) A (scost (.seq a b)) P := spq_seq h

theorem spq_skip {A : ISt} {c : ℕ} {P : List IntegerQuery → ISt → Prop} (h : P [] A) :
    XR W O .skip A c P := ⟨0, [], A, spi_hskip A, Nat.zero_le _, h⟩

theorem spq_setc {x : Fin NV} {z : ℤ} {A : ISt} {P : List IntegerQuery → ISt → Prop}
    (hc : cC z ≤ 30) (h : P [] (A.setv x z)) : XR W O (.setc x z) A (scost (.setc x z)) P :=
  ⟨_, [], _, spi_hsetc x z A, hc, h⟩

theorem spq_mov {x y : Fin NV} {A : ISt} {P : List IntegerQuery → ISt → Prop}
    (h : P [] (A.setv x (A.v y))) : XR W O (.mov x y) A (scost (.mov x y)) P :=
  ⟨_, [], _, spi_hmov x y A, by simp [scost], h⟩

theorem spq_add {x y z : Fin NV} {A : ISt} {P : List IntegerQuery → ISt → Prop}
    (h : P [] (A.setv x (A.v y + A.v z))) : XR W O (.add x y z) A (scost (.add x y z)) P :=
  ⟨_, [], _, spi_hadd x y z A, by simp [scost], h⟩

theorem spq_sub {x y z : Fin NV} {A : ISt} {P : List IntegerQuery → ISt → Prop}
    (h : P [] (A.setv x (A.v y - A.v z))) : XR W O (.sub x y z) A (scost (.sub x y z)) P :=
  ⟨_, [], _, spi_hsub x y z A, by simp [scost], h⟩

theorem spq_aget {x : Fin NV} {t : Fin NA} {i : Fin NV} {A : ISt}
    {P : List IntegerQuery → ISt → Prop} (h0 : 0 ≤ A.v i) (hw : Win W (A.v i).toNat)
    (h : P [] (A.setv x (A.a t (A.v i).toNat))) : XR W O (.aget x t i) A (scost (.aget x t i)) P :=
  ⟨_, [], _, spi_haget x t i A h0 hw, cA_le t, h⟩

theorem spq_aset {t : Fin NA} {i y : Fin NV} {A : ISt}
    {P : List IntegerQuery → ISt → Prop} (h0 : 0 ≤ A.v i) (hw : Win W (A.v i).toNat)
    (h : P [] (A.seta t (A.v i).toNat (A.v y))) : XR W O (.aset t i y) A (scost (.aset t i y)) P :=
  ⟨_, [], _, spi_haset t i y A h0 hw, cA_le t, h⟩

theorem spq_eget {x p : Fin NV} {A : ISt} {P : List IntegerQuery → ISt → Prop}
    (h0 : 0 ≤ A.v p) (h1 : A.v p < 2 ^ (W - 1))
    (h : P [] (A.setv x (A.e (A.v p).toNat))) : XR W O (.eget x p) A (scost (.eget x p)) P :=
  ⟨_, [], _, spi_heget x p A h0 h1, by simp [scost], h⟩

theorem spq_eset {p y : Fin NV} {A : ISt} {P : List IntegerQuery → ISt → Prop}
    (h0 : 0 ≤ A.v p) (h1 : A.v p < 2 ^ (W - 1))
    (h : P [] (A.sete (A.v p).toNat (A.v y))) : XR W O (.eset p y) A (scost (.eset p y)) P :=
  ⟨_, [], _, spi_heset p y A h0 h1, by simp [scost], h⟩

theorem spq_ite (hW : 1 ≤ W) {c : Fin NV} {a b : HS} {A : ISt} {k : ℕ}
    {P : List IntegerQuery → ISt → Prop} (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c))
    (ha : A.v c < 0 → XR W O a A k P) (hb : ¬ A.v c < 0 → XR W O b A k P) :
    XR W O (.ite c a b) A (k + 5) P := by
  by_cases h : A.v c < 0
  · obtain ⟨t, tr, A', E, ht, p⟩ := ha h
    exact ⟨t + 1, tr, A', spi_hiteT hW hc h E, by omega, p⟩
  · obtain ⟨t, tr, A', E, ht, p⟩ := hb h
    exact ⟨t + 5, tr, A', spi_hiteF hc h E, by omega, p⟩

theorem spq_iteS (hW : 1 ≤ W) {c : Fin NV} {a b : HS} {A : ISt}
    {P : List IntegerQuery → ISt → Prop} (hc : ChenCapacityTerminals.Exact.SPI.InR W (A.v c))
    (ha : A.v c < 0 → XR W O a A (scost a) P) (hb : ¬ A.v c < 0 → XR W O b A (scost b) P) :
    XR W O (.ite c a b) A (scost (.ite c a b)) P :=
  spq_ite hW hc (fun h => spq_mono (ha h) (by omega) (fun _ _ x => x))
    (fun h => spq_mono (hb h) (by omega) (fun _ _ x => x))

theorem spq_flow {q r : Fin NV} {A : ISt} {P : List IntegerQuery → ISt → Prop}
    (hq0 : 0 ≤ A.v q) (hq1 : A.v q < 2 ^ (W - 1)) (hr0 : 0 ≤ A.v r) (hr1 : A.v r < 2 ^ (W - 1))
    (hreq : ReqOK W A.e (A.v q).toNat) (hval : (readEI A.e (A.v q).toNat).Valid)
    (h : P [readEI A.e (A.v q).toNat] (flowSt O A q r)) :
    XR W O (.flow q r) A (flowCost (readEI A.e (A.v q).toNat)) P :=
  ⟨_, _, _, spi_hflow q r A hq0 hq1 hr0 hr1 hreq hval, le_rfl, h⟩

theorem spq_loop (hW : 1 ≤ W) (c : Fin NV) (body : HS) (N : ℕ) (cost : ℕ → ℕ)
    (Inv : ℕ → List IntegerQuery → ISt → Prop) (hN : (N : ℤ) ≤ 2 ^ (W - 1))
    (hc : ∀ k tr A, k ≤ N → Inv k tr A → A.v c = (k : ℤ) - N)
    (hstep : ∀ k tr A, k < N → Inv k tr A →
      XR W O body A (cost k) (fun tr' A' => Inv (k + 1) (tr ++ tr') A')) :
    ∀ A, Inv 0 [] A → XR W O (.loop c body) A ((∑ k ∈ Finset.range N, (cost k + 5)) + 5)
      (fun tr A' => Inv N tr A') := by
  have hR : ∀ k : ℕ, k ≤ N → ChenCapacityTerminals.Exact.SPI.InR W ((k : ℤ) - N) := fun k hk => by
    have : (0:ℤ) < 2 ^ (W - 1) := by positivity
    constructor <;> omega
  suffices H : ∀ j k tr A, k + j = N → Inv k tr A →
      XR W O (.loop c body) A ((∑ i ∈ Finset.Ico k N, (cost i + 5)) + 5)
        (fun tr' A' => Inv N (tr ++ tr') A') by
    intro A h
    have := H N 0 [] A (by omega) h
    rw [Finset.range_eq_Ico]; simpa using this
  intro j
  induction j with
  | zero =>
    intro k tr A hk h
    have hkN : k = N := by omega
    subst hkN
    have e := hc k tr A le_rfl h
    refine ⟨5, [], A, spi_hloopF (by rw [e]; exact hR k le_rfl) (by rw [e]; simp), by simp, ?_⟩
    simpa using h
  | succ j ih =>
    intro k tr A hk h
    have hlt : k < N := by omega
    have e := hc k tr A hlt.le h
    obtain ⟨t1, tr1, A1, E1, ht1, p1⟩ := hstep k tr A hlt h
    obtain ⟨t2, tr2, A2, E2, ht2, p2⟩ := ih (k + 1) (tr ++ tr1) A1 (by omega) p1
    refine ⟨t1 + 5 + t2, tr1 ++ tr2, A2,
      spi_hloopT hW (by rw [e]; exact hR k hlt.le) (by rw [e]; omega) E1 E2, ?_, by simpa using p2⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]; omega

theorem spq_loopU (hW : 1 ≤ W) (c : Fin NV) (body : HS) (N cost : ℕ)
    (Inv : ℕ → List IntegerQuery → ISt → Prop) (hN : (N : ℤ) ≤ 2 ^ (W - 1))
    (hc : ∀ k tr A, k ≤ N → Inv k tr A → A.v c = (k : ℤ) - N)
    (hstep : ∀ k tr A, k < N → Inv k tr A →
      XR W O body A cost (fun tr' A' => Inv (k + 1) (tr ++ tr') A')) :
    ∀ A, Inv 0 [] A → XR W O (.loop c body) A (N * (cost + 5) + 5)
      (fun tr A' => Inv N tr A') := by
  intro A h
  have := spq_loop (O := O) hW c body N (fun _ => cost) Inv hN hc hstep A h
  simpa [Finset.sum_const, Finset.card_range] using this

theorem spq_valB {G : IntegerInput} {F : ℕ} (h : ValB W G F) :
    200 + 64 * F + 64 * tcap G < 2 ^ (W - 1) := by
  unfold ValB at h
  set X := G.n + G.arcs.length + tcap G + 2 with hX
  have h1 : X ≤ X ^ 6 := Nat.le_self_pow (by norm_num) X
  have h2 : (F + 1) * X ≤ (F + 1) * X ^ 6 := Nat.mul_le_mul_left _ h1
  have h3 : tcap G + 2 ≤ X := by omega
  have h4 : (F + 1) * (tcap G + 2) ≤ (F + 1) * X := Nat.mul_le_mul_left _ h3
  have h5 : F + tcap G + 2 ≤ (F + 1) * (tcap G + 2) := by nlinarith
  have h6 : 2 ^ 20 * ((F + 1) * X ^ 6) = 2 ^ 20 * (F + 1) * X ^ 6 := by ring
  omega

theorem spq_W1 (h : 200 < 2 ^ (W - 1)) : 1 ≤ W := by
  by_contra hc; push Not at hc
  have : W = 0 := by omega
  subst this; simp at h

end ChenCapacityTerminals.Exact.SPI.SPQ


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPQ

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def fCopy : HS :=
  .seq (.eget 6 2) (.seq (.aset aJ 4 6) (.seq (.add 2 2 3) (.seq (.add 4 4 3) (.sub 5 4 gBL))))

def fMark : HS :=
  .seq (.aget 6 aJ 4) (.seq (.add 7 1 6) (.seq (.eset 7 3) (.seq (.add 4 4 3) (.sub 5 4 gBL))))

def fPre : HS :=
  .seq (.setc 0 5) (.seq (.aget 1 aG 0) (.seq (.mov 2 gBP) (.seq (.setc 3 1)
    (.seq (.setc 4 0) (.sub 5 4 gBL)))))

def fMid : HS := .seq (.setc 4 0) (.sub 5 4 gBL)

def finProg : HS := .seq fPre (.seq (.loop 5 fCopy) (.seq fMid (.loop 5 fMark)))

def InvC (A : ISt) (l : List ℕ) (L0 : ℕ) (k : ℕ) (tr : List IntegerQuery) (A' : ISt) : Prop :=
  tr = [] ∧ A'.v 1 = L0 ∧ A'.v 2 = A.v gBP + k ∧ A'.v 3 = 1 ∧ A'.v 4 = k ∧
  A'.v 5 = (k : ℤ) - l.length ∧ A'.v gBL = A.v gBL ∧ A'.e = A.e ∧
  ∀ j < k, A'.a aJ j = l.getD j 0

def InvM (A : ISt) (l : List ℕ) (L0 n : ℕ) (k : ℕ) (tr : List IntegerQuery) (A' : ISt) : Prop :=
  tr = [] ∧ A'.v 1 = L0 ∧ A'.v 3 = 1 ∧ A'.v 4 = k ∧
  A'.v 5 = (k : ℤ) - l.length ∧ A'.v gBL = A.v gBL ∧ (∀ j < l.length, A'.a aJ j = l.getD j 0) ∧
  ∀ j, A'.e j = if L0 ≤ j ∧ j < L0 + n ∧ j - L0 ∈ l.take k then 1 else A.e j

theorem spq_fin_copy (A : ISt) (l : List ℕ) (L0 F : ℕ) (hB : 200 + 64 * F < 2 ^ (W - 1))
    (hbp : 0 ≤ A.v gBP) (hbl0 : A.v gBL = l.length) (hlen : (A.v gBP).toNat + l.length ≤ F)
    (hl : ∀ j < l.length, A.e ((A.v gBP).toNat + j) = l.getD j 0)
    (k : ℕ) (tr : List IntegerQuery) (A1 : ISt) (hk : k < l.length) (hI : InvC A l L0 k tr A1) :
    XR W O fCopy A1 (scost fCopy) (fun tr' A' => InvC A l L0 (k + 1) (tr ++ tr') A') := by
  obtain ⟨htr, h1, h2, h3, h4, h5, hbl, he, ha⟩ := hI
  have hBz : (200 : ℤ) + 64 * F < 2 ^ (W - 1) := by exact_mod_cast hB
  unfold fCopy
  apply spq_seqS; apply spq_eget (by rw [h2]; omega) (by rw [h2]; omega)
  apply spq_seqS; apply spq_aset (by simp [h4]) (by simp [h4]; unfold Win; omega)
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_add
  apply spq_sub
  have hbl' : A1.v 63 = l.length := by rw [show (63 : Fin NV) = gBL from rfl, hbl, hbl0]
  have hbl2 : A.v 63 = l.length := hbl0
  refine ⟨by simp [htr], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 7
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      have : (A.v gBP + (j : ℤ)).toNat = (A.v gBP).toNat + j := by omega
      simp [aJ, h2, h4, he, this, hl j hk]
    · have := ha j (by omega)
      simp only [aJ, List.getD_eq_getElem?_getD] at this
      simp [aJ, h4, hjk, this]
  all_goals simp [gBL, aJ, h1, h2, h3, h4, he, hbl', hbl2]
  all_goals ring

theorem spq_fin_mark (A : ISt) (l : List ℕ) (L0 n F : ℕ) (hB : 200 + 64 * F < 2 ^ (W - 1))
    (hbl0 : A.v gBL = l.length) (hlen : l.length ≤ F) (hL : L0 + n ≤ F) (hx : ∀ v ∈ l, v < n)
    (k : ℕ) (tr : List IntegerQuery) (A1 : ISt) (hk : k < l.length)
    (hI : InvM A l L0 n k tr A1) :
    XR W O fMark A1 (scost fMark) (fun tr' A' => InvM A l L0 n (k + 1) (tr ++ tr') A') := by
  obtain ⟨htr, h1, h3, h4, h5, hbl, ha, he⟩ := hI
  have hBz : (200 : ℤ) + 64 * F < 2 ^ (W - 1) := by exact_mod_cast hB
  have hxk : l.getD k 0 < n := by
    rw [List.getD_eq_getElem _ _ hk]; exact hx _ (List.getElem_mem hk)
  have haK : A1.a 22 k = (l[k] : ℕ) := by rw [← List.getD_eq_getElem _ 0 hk]; exact ha k hk
  rw [List.getD_eq_getElem _ _ hk] at hxk
  unfold fMark
  apply spq_seqS; apply spq_aget (by simp [h4]) (by simp [h4]; unfold Win; omega)
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_eset (by simp [h1, h4, aJ, haK]; omega) (by simp [h1, h4, aJ, haK]; omega)
  apply spq_seqS; apply spq_add
  apply spq_sub
  have hbl' : A1.v 63 = l.length := by rw [show (63 : Fin NV) = gBL from rfl, hbl, hbl0]
  have hbl2 : A.v 63 = l.length := hbl0
  refine ⟨by simp [htr], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 5
  · intro j hj; simpa [aJ] using ha j hj
  · intro j
    have hv : ((L0 : ℤ) + (l[k] : ℤ)).toNat = L0 + l[k] := by omega
    simp [h1, h3, h4, aJ, haK, hv]
    rw [he j, List.take_add_one, List.getElem?_eq_getElem hk]
    by_cases hj : j = L0 + l[k]
    · subst hj
      have hm : l[k] ∈ l.take (k + 1) := by
        rw [List.mem_take_iff_getElem]; exact ⟨k, by omega, rfl⟩
      rw [if_pos rfl, if_pos ⟨by omega, by omega, by simpa using hm⟩]
    · rw [if_neg hj]
      simp only [List.mem_append, Option.toList_some, List.mem_singleton]
      by_cases h : L0 ≤ j ∧ j < L0 + n ∧ j - L0 ∈ List.take k l
      · rw [if_pos h, if_pos ⟨h.1, h.2.1, Or.inl h.2.2⟩]
      · rw [if_neg h, if_neg]
        rintro ⟨a, b, c | c⟩
        · exact h ⟨a, b, c⟩
        · omega
  all_goals simp [gBL, aJ, h1, h3, h4, hbl', hbl2]

theorem spq_fin_pre (A : ISt) (l : List ℕ) (L0 : ℕ) (hL0 : A.a aG 5 = L0)
    (hbl0 : A.v gBL = l.length) (hB : 300 < 2 ^ (W - 1)) :
    XR W O fPre A (scost fPre) (fun tr A' => InvC A l L0 0 tr A') := by
  have hbl2 : A.v 63 = l.length := hbl0
  have hL : A.a 31 5 = L0 := hL0
  unfold fPre
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_seqS; apply spq_aget (by simp) (by simp; unfold Win; omega)
  apply spq_seqS; apply spq_mov
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_sub
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [gBL, gBP, aG, hL, hbl2]

theorem spq_fin_mid (A : ISt) (l : List ℕ) (L0 n : ℕ) (hbl0 : A.v gBL = l.length)
    (tr : List IntegerQuery) (A1 : ISt) (hI : InvC A l L0 l.length tr A1) :
    XR W O fMid A1 (scost fMid) (fun tr' A' => InvM A l L0 n 0 tr' A') := by
  obtain ⟨htr, h1, h2, h3, h4, h5, hbl, he, ha⟩ := hI
  have hbl' : A1.v 63 = l.length := by rw [show (63 : Fin NV) = gBL from rfl, hbl, hbl0]
  have hbl2 : A.v 63 = l.length := hbl0
  unfold fMid
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_sub
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 5
  · intro j hj; simpa [aJ] using ha j hj
  · intro j; simp [he]
  all_goals simp [gBL, h1, h3, hbl', hbl2]

theorem spq_fin_final : FinalSpec finProg := by
  refine ⟨400, ?_⟩
  intro W O G r c0 A hG hr hGp hF hOZ hInc hl hV
  obtain ⟨hbv, hbl, hbp, hlen, hlist⟩ := hInc
  have hB := spq_valB hV
  have hW := spq_W1 (W := W) (by omega)
  have hOZ1 := hOZ.1
  have hB' : 200 + 64 * fpOf A < 2 ^ (W - 1) := by omega
  have hBz : (200 : ℤ) + 64 * (fpOf A : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hB'
  have hN : ((c0.2.length : ℕ) : ℤ) ≤ 2 ^ (W - 1) := by
    have : ((c0.2.length : ℕ) : ℤ) ≤ fpOf A := by exact_mod_cast (by omega : c0.2.length ≤ fpOf A)
    omega
  have hL0 : A.a aG 5 = (inLen G : ℕ) := hGp.hL0
  have h3L : 3 ≤ inLen G := by unfold inLen; omega
  unfold finProg
  refine spq_mono (c := scost fPre + ((c0.2.length * (scost fCopy + 5) + 5) +
    (scost fMid + (c0.2.length * (scost fMark + 5) + 5)))) ?_ ?_ (fun _ _ h => h)
  · apply spq_seq
    refine spq_mono (spq_fin_pre A c0.2 (inLen G) hL0 hbl (by omega)) le_rfl ?_
    intro tr1 A1 h1
    obtain rfl := h1.1
    apply spq_seq
    refine spq_mono (spq_loopU hW 5 fCopy c0.2.length (scost fCopy) (InvC A c0.2 (inLen G)) hN
      (fun k tr A' _ h => h.2.2.2.2.2.1)
      (fun k tr A' hk h => spq_fin_copy A c0.2 (inLen G) (fpOf A) hB' hbp hbl hlen hlist k tr A' hk h)
      A1 h1) le_rfl ?_
    intro tr2 A2 h2
    apply spq_seq
    refine spq_mono (spq_fin_mid (n := G.n) A c0.2 (inLen G) hbl tr2 A2 h2) le_rfl ?_
    intro tr3 A3 h3
    obtain rfl := h3.1
    refine spq_mono (spq_loopU hW 5 fMark c0.2.length (scost fMark) (InvM A c0.2 (inLen G) G.n) hN
      (fun k tr A' _ h => h.2.2.2.2.1)
      (fun k tr A' hk h => spq_fin_mark A c0.2 (inLen G) G.n (fpOf A) hB' hbl (by omega) hOZ1 hl
        k tr A' hk h) A3 h3) le_rfl ?_
    intro tr4 A4 h4
    obtain ⟨htr4, -, -, -, -, -, -, he4⟩ := h4
    refine ⟨by simp [h2.1, htr4], fun j => ?_⟩
    rw [he4 j, List.take_length]
    by_cases hj : inLen G ≤ j ∧ j < inLen G + G.n
    · rw [if_pos hj]
      by_cases hm : j - inLen G ∈ c0.2
      · rw [if_pos ⟨hj.1, hj.2, hm⟩, if_pos (List.mem_toFinset.2 hm)]
      · rw [if_neg (fun h => hm h.2.2), if_neg (fun h => hm (List.mem_toFinset.1 h))]
        have := hOZ.2 (j - inLen G) (by omega)
        rwa [show inLen G + (j - inLen G) = j by omega] at this
    · rw [if_neg (fun h => hj ⟨h.1, h.2.1⟩), if_neg hj]
  · simp only [scost, fPre, fCopy, fMid, fMark]
    nlinarith

end ChenCapacityTerminals.Exact.SPI.SPQ


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPQ

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def Frm (A A' : ISt) : Prop := ∀ y : Fin NV, (y.val < 7 ∨ 56 ≤ y.val) → A'.v y = A.v y

theorem spq_frm_refl (A : ISt) : Frm A A := fun _ _ => rfl

theorem spq_frm_setv {A A' : ISt} {x : Fin NV} {z : ℤ} (h : Frm A A')
    (hx : 7 ≤ x.val ∧ x.val < 56) : Frm A (A'.setv x z) := by
  intro y hy
  rw [ISt.setv_v, if_neg (fun e => by subst e; omega)]
  exact h y hy

theorem spq_frm_sete {A A' : ISt} {p : ℕ} {z : ℤ} (h : Frm A A') : Frm A (A'.sete p z) := h

theorem spq_frm_trans {A A1 A2 : ISt} (h1 : Frm A A1) (h2 : Frm A1 A2) : Frm A A2 :=
  fun y hy => (h2 y hy).trans (h1 y hy)

def qc (Gp : IntegerInput) (r v : ℕ) (o : ℕ) : ℤ :=
  if o = 0 then Gp.n else if o = 1 then Gp.arcs.length else if o = 2 then r else
  if o = 3 then v else
  if (o - 4) % 3 = 0 then (Gp.arcs.getD ((o - 4) / 3) default).tail
  else if (o - 4) % 3 = 1 then (Gp.arcs.getD ((o - 4) / 3) default).head
  else (Gp.arcs.getD ((o - 4) / 3) default).capacity

theorem spq_qc0 (Gp : IntegerInput) (r v k : ℕ) :
    qc Gp r v (4 + 3 * k) = (Gp.arcs.getD k default).tail := by
  unfold qc
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), show (4 + 3 * k - 4) / 3 = k by omega]

theorem spq_qc1 (Gp : IntegerInput) (r v k : ℕ) :
    qc Gp r v (5 + 3 * k) = (Gp.arcs.getD k default).head := by
  unfold qc
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega), show (5 + 3 * k - 4) / 3 = k by omega]

theorem spq_qc2 (Gp : IntegerInput) (r v k : ℕ) :
    qc Gp r v (6 + 3 * k) = (Gp.arcs.getD k default).capacity := by
  unfold qc
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), show (6 + 3 * k - 4) / 3 = k by omega]

theorem spq_cap_le (Gp : IntegerInput) (k : ℕ) :
    (Gp.arcs.getD k default).capacity ≤ tcap Gp := by
  by_cases hk : k < Gp.arcs.length
  · rw [List.getD_eq_getElem _ _ hk]; unfold tcap
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hk))
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem spq_qc_bnd (G : IntegerInput) (hG : G.Valid) (r v : ℕ) (hr : r < G.n) (hv : v < G.n)
    (o : ℕ) (ho : o < 4 + 3 * (prepG G r).arcs.length) :
    0 ≤ qc (prepG G r) r v o ∧
      qc (prepG G r) r v o ≤ G.n + (prepG G r).arcs.length + tcap G := by
  have hT := SP.SPP.spp_tcap G r
  by_cases h4 : o < 4
  · unfold qc
    interval_cases o <;> simp [prepG] <;> omega
  have hk : (o - 4) / 3 < (prepG G r).arcs.length := by omega
  have hmem : (prepG G r).arcs.getD ((o - 4) / 3) default ∈ prepArcs G r := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have hp := SP.SPP.spp_prep_props G hG r _ hmem
  have hc := spq_cap_le (prepG G r) ((o - 4) / 3)
  unfold qc
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  generalize (prepG G r).arcs.getD ((o - 4) / 3) default = a at hp hc ⊢
  have hn' : (prepG G r).n = G.n := rfl
  obtain ⟨p1, p2, -⟩ := hp
  split_ifs
  · constructor <;> omega
  · constructor <;> omega
  · constructor <;> omega

theorem spq_qch (Gp : IntegerInput) (r v : ℕ) :
    qc Gp r v 0 = Gp.n ∧ qc Gp r v 1 = Gp.arcs.length ∧ qc Gp r v 2 = r ∧ qc Gp r v 3 = v := by
  simp [qc]

theorem spq_readQ (Gp : IntegerInput) (r v b : ℕ) (E : ℕ → ℤ) :
    readEI (fun j => if b ≤ j ∧ j < b + 4 + 3 * Gp.arcs.length then qc Gp r v (j - b) else E j) b
      = probeQ Gp r v := by
  have h3 : ∀ i, i < Gp.arcs.length → b ≤ b + 4 + 3 * i ∧ b + 6 + 3 * i < b + 4 + 3 * Gp.arcs.length :=
    fun i hi => ⟨by omega, by omega⟩
  unfold readEI probeQ
  simp only [show b ≤ b ∧ b < b + 4 + 3 * Gp.arcs.length from ⟨le_rfl, by omega⟩,
    show b ≤ b + 1 ∧ b + 1 < b + 4 + 3 * Gp.arcs.length from ⟨by omega, by omega⟩,
    show b ≤ b + 2 ∧ b + 2 < b + 4 + 3 * Gp.arcs.length from ⟨by omega, by omega⟩,
    show b ≤ b + 3 ∧ b + 3 < b + 4 + 3 * Gp.arcs.length from ⟨by omega, by omega⟩, if_true,
    Nat.sub_self, show b + 1 - b = 1 by omega, show b + 2 - b = 2 by omega,
    show b + 3 - b = 3 by omega]
  obtain ⟨c0, c1, c2, c3⟩ := spq_qch Gp r v
  rw [c0, c1, c2, c3]
  congr 2
  obtain ⟨n, arcs⟩ := Gp
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < arcs.length := by simpa using h1
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩,
    show b + 4 + 3 * i - b = 4 + 3 * i by omega, show b + 5 + 3 * i - b = 5 + 3 * i by omega,
    show b + 6 + 3 * i - b = 6 + 3 * i by omega, spq_qc0, spq_qc1, spq_qc2]
  simp only [Int.toNat_natCast, List.getD_eq_getElem _ _ hi]

theorem spq_reqOK (G : IntegerInput) (hG : G.Valid) (r v b : ℕ) (hr : r < G.n) (hv : v < G.n)
    (E : ℕ → ℤ) (hB : ((G.n + (prepG G r).arcs.length + tcap G : ℕ) : ℤ) < 2 ^ (W - 1)) :
    ReqOK W (fun j => if b ≤ j ∧ j < b + 4 + 3 * (prepG G r).arcs.length then
      qc (prepG G r) r v (j - b) else E j) b := by
  intro j h1 h2
  have c1 := (spq_qch (prepG G r) r v).2.1
  simp only [show b ≤ b + 1 ∧ b + 1 < b + 4 + 3 * (prepG G r).arcs.length from
    ⟨by omega, by omega⟩, show b + 1 - b = 1 by omega, c1, and_self, if_true,
    Int.toNat_natCast] at h2
  simp only [if_pos (show b ≤ j ∧ j < b + 4 + 3 * (prepG G r).arcs.length from ⟨h1, h2⟩)]
  have := spq_qc_bnd G hG r v hr hv (j - b) (by omega)
  push_cast at hB
  constructor <;> omega

theorem spq_valid (G : IntegerInput) (hG : G.Valid) (r v : ℕ) (hr : r < G.n) (hv : v < G.n)
    (hvr : v ≠ r) : (probeQ (prepG G r) r v).Valid := by
  refine ⟨⟨hG.1, fun e he => ?_⟩, hr, hv, fun h => hvr h.symm⟩
  have := SP.SPP.spp_prep_props G hG r e he
  exact ⟨this.1, this.2.1⟩

end ChenCapacityTerminals.Exact.SPI.SPQ


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPQ

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def pQ1 : HS :=
  .seq (.mov 7 gFP) (.seq (.mov 8 gFP) (.seq (.setc 21 0) (.seq (.aget 9 aG 21) (.seq (.setc 22 1)
  (.seq (.eset 8 gN) (.seq (.add 8 8 22) (.seq (.eset 8 9) (.seq (.add 8 8 22) (.seq (.eset 8 gR)
  (.seq (.add 8 8 22) (.seq (.eset 8 0) (.seq (.add 8 8 22) (.seq (.setc 10 0) (.sub 11 10 9))))))))))))))

def pQB : HS :=
  .seq (.aget 12 aPT 10) (.seq (.eset 8 12) (.seq (.add 8 8 22) (.seq (.aget 12 aPH 10)
  (.seq (.eset 8 12) (.seq (.add 8 8 22) (.seq (.aget 12 aPC 10) (.seq (.eset 8 12)
  (.seq (.add 8 8 22) (.seq (.add 10 10 22) (.sub 11 10 9))))))))))

def InvQ (A : ISt) (Gp : IntegerInput) (r v b : ℕ) (k : ℕ) (tr : List IntegerQuery) (A' : ISt) :
    Prop :=
  tr = [] ∧ Frm A A' ∧ A'.a = A.a ∧ A'.v 7 = b ∧ A'.v 8 = (b + 4 + 3 * k : ℕ) ∧
  A'.v 9 = Gp.arcs.length ∧ A'.v 10 = k ∧ A'.v 11 = (k : ℤ) - Gp.arcs.length ∧ A'.v 22 = 1 ∧
  ∀ j, A'.e j = if b ≤ j ∧ j < b + 4 + 3 * k then qc Gp r v (j - b) else A.e j

theorem spq_pQ1 (A : ISt) (Gp : IntegerInput) (r v b : ℕ) (hv : A.v 0 = v) (hn : A.v gN = Gp.n)
    (hr : A.v gR = r) (hm : A.a aG 0 = Gp.arcs.length) (hb : A.v gFP = b)
    (hB : 200 + 64 * b < 2 ^ (W - 1)) :
    XR W O pQ1 A (scost pQ1) (fun tr A' => InvQ A Gp r v b 0 tr A') := by
  have hBz : (200 : ℤ) + 64 * b < 2 ^ (W - 1) := by exact_mod_cast hB
  have hb' : A.v 56 = b := hb
  have hn' : A.v 57 = Gp.n := hn
  have hr' : A.v 58 = r := hr
  have hm' : A.a 31 0 = Gp.arcs.length := hm
  unfold pQ1
  apply spq_seqS; apply spq_mov
  apply spq_seqS; apply spq_mov
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_seqS; apply spq_aget (by simp) (by simp; unfold Win; omega)
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_seqS; apply spq_eset (by simp [gFP, hb']) (by simp [gFP, hb']; omega)
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_eset (by simp [gFP, hb']; omega) (by simp [gFP, hb']; omega)
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_eset (by simp [gFP, hb']; omega) (by simp [gFP, hb']; omega)
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_eset (by simp [gFP, hb']; omega) (by simp [gFP, hb']; omega)
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_sub
  refine ⟨rfl, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat (first | exact spq_frm_refl A | apply spq_frm_sete | refine spq_frm_setv ?_ (by decide))
  rotate_left 6
  · intro j
    have e1 : ((b : ℤ) + 1).toNat = b + 1 := by omega
    have e2 : ((b : ℤ) + 1 + 1).toNat = b + 2 := by omega
    have e3 : ((b : ℤ) + 1 + 1 + 1).toNat = b + 3 := by omega
    obtain ⟨c0, c1, c2, c3⟩ := spq_qch Gp r v
    simp [gFP, gN, gR, aG, hb', hn', hr', hm', hv, e1, e2, e3]
    rcases (show j = b ∨ j = b + 1 ∨ j = b + 2 ∨ j = b + 3 ∨ (j < b ∨ b + 4 ≤ j) by omega)
      with h | h | h | h | h
    · subst h; simp [c0]
    · subst h; simp [c1]
    · subst h; simp [c2]
    · subst h; simp [c3]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
  all_goals simp [gFP, hb', hm]
  all_goals ring

theorem spq_pQB (A : ISt) (Gp : IntegerInput) (r v b : ℕ)
    (harc : ∀ j < Gp.arcs.length,
      A.a aPT j = (Gp.arcs.getD j default).tail ∧ A.a aPH j = (Gp.arcs.getD j default).head ∧
      A.a aPC j = (Gp.arcs.getD j default).capacity)
    (hB : 200 + 64 * (b + 4 + 3 * Gp.arcs.length) < 2 ^ (W - 1))
    (k : ℕ) (tr : List IntegerQuery) (A1 : ISt) (hk : k < Gp.arcs.length)
    (hI : InvQ A Gp r v b k tr A1) :
    XR W O pQB A1 (scost pQB) (fun tr' A' => InvQ A Gp r v b (k + 1) (tr ++ tr') A') := by
  obtain ⟨htr, hfr, ha, h7, h8, h9, h10, h11, h22, he⟩ := hI
  have hBz : (200 : ℤ) + 64 * (b + 4 + 3 * Gp.arcs.length : ℕ) < 2 ^ (W - 1) := by
    exact_mod_cast hB
  push_cast at hBz
  obtain ⟨t1, t2, t3⟩ := harc k hk
  have t1' : A1.a 17 k = (Gp.arcs.getD k default).tail := by rw [ha]; exact t1
  have t2' : A1.a 18 k = (Gp.arcs.getD k default).head := by rw [ha]; exact t2
  have t3' : A1.a 19 k = (Gp.arcs.getD k default).capacity := by rw [ha]; exact t3
  push_cast at h8
  unfold pQB
  apply spq_seqS; apply spq_aget (by simp [h10]) (by simp [h10]; unfold Win; omega)
  apply spq_seqS; apply spq_eset (by simp [h8]; omega) (by simp [h8]; omega)
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_aget (by simp [h10]) (by simp [h10]; unfold Win; omega)
  apply spq_seqS; apply spq_eset (by simp [h8, h22]; omega) (by simp [h8, h22]; omega)
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_aget (by simp [h10]) (by simp [h10]; unfold Win; omega)
  apply spq_seqS; apply spq_eset (by simp [h8, h22]; omega) (by simp [h8, h22]; omega)
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_add
  apply spq_sub
  refine ⟨by simp [htr], ?_, by simp [ha], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat (first | exact hfr | apply spq_frm_sete | refine spq_frm_setv ?_ (by decide))
  rotate_left 6
  · intro j
    have e1 : ((b : ℤ) + 4 + 3 * k).toNat = b + 4 + 3 * k := by omega
    have e2 : ((b : ℤ) + 4 + 3 * k + 1).toNat = b + 5 + 3 * k := by omega
    have e3 : ((b : ℤ) + 4 + 3 * k + 1 + 1).toNat = b + 6 + 3 * k := by omega
    simp [aPT, aPH, aPC, h8, h10, h22, t1', t2', t3', he]
    rw [e1, e2, e3]
    rcases (show j = b + 4 + 3 * k ∨ j = b + 5 + 3 * k ∨ j = b + 6 + 3 * k ∨
      (j < b + 4 + 3 * k ∨ b + 7 + 3 * k ≤ j) by omega) with h | h | h | h
    · subst h
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos ⟨by omega, by omega⟩,
        show b + 4 + 3 * k - b = 4 + 3 * k by omega, spq_qc0]; simp
    · subst h
      rw [if_neg (by omega), if_pos rfl, if_pos ⟨by omega, by omega⟩,
        show b + 5 + 3 * k - b = 5 + 3 * k by omega, spq_qc1]; simp
    · subst h
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩,
        show b + 6 + 3 * k - b = 6 + 3 * k by omega, spq_qc2]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      by_cases hj : b ≤ j ∧ j < b + 4 + 3 * k
      · rw [if_pos hj, if_pos ⟨hj.1, by omega⟩]
      · rw [if_neg hj, if_neg (by omega)]
  all_goals simp [h7, h8, h9, h10, h22]
  all_goals ring

def qMem (A : ISt) (Gp : IntegerInput) (r v b : ℕ) : ℕ → ℤ :=
  fun j => if b ≤ j ∧ j < b + 4 + 3 * Gp.arcs.length then qc Gp r v (j - b) else A.e j

def pQF : HS := .seq pQ1 (.seq (.loop 11 pQB) (.flow 7 8))

theorem spq_pQF (G : IntegerInput) (hG : G.Valid) (r v b : ℕ) (hr : r < G.n) (hv : v < G.n)
    (hvr : v ≠ r) (A : ISt) (h0 : A.v 0 = v) (hn : A.v gN = G.n)
    (hrr : A.v gR = r) (hm : A.a aG 0 = (prepG G r).arcs.length) (hb : A.v gFP = b)
    (harc : ∀ j < (prepG G r).arcs.length,
      A.a aPT j = ((prepG G r).arcs.getD j default).tail ∧
      A.a aPH j = ((prepG G r).arcs.getD j default).head ∧
      A.a aPC j = ((prepG G r).arcs.getD j default).capacity)
    (hB : 200 + 64 * (b + 4 + 3 * (prepG G r).arcs.length + G.n + tcap G) < 2 ^ (W - 1)) :
    XR W O pQF A (scost pQ1 + (((prepG G r).arcs.length * (scost pQB + 5) + 5) +
      (4 + 4 * (prepG G r).arcs.length + 2 * G.n))) (fun tr A' =>
      tr = [probeQ (prepG G r) r v] ∧ Frm A A' ∧ A'.a = A.a ∧
      A'.v 8 = (b + 4 + 3 * (prepG G r).arcs.length : ℕ) ∧ A'.v 9 = (prepG G r).arcs.length ∧
      A'.v 22 = 1 ∧
      A'.e = writeEI (qMem A (prepG G r) r v b) (b + 4 + 3 * (prepG G r).arcs.length)
        (probeQ (prepG G r) r v) (O (probeQ (prepG G r) r v))) := by
  have hW : 1 ≤ W := spq_W1 (by omega)
  unfold pQF
  apply spq_seq
  refine spq_mono (spq_pQ1 A (prepG G r) r v b h0 hn hrr hm hb (by omega)) le_rfl ?_
  intro tr1 A1 h1
  apply spq_seq
  refine spq_mono (spq_loopU hW 11 pQB (prepG G r).arcs.length (scost pQB) (InvQ A (prepG G r) r v b)
    (by have : ((prepG G r).arcs.length : ℤ) ≤ 2 ^ (W - 1) := by exact_mod_cast (by omega : (prepG G r).arcs.length ≤ 2 ^ (W - 1))
        exact this)
    (fun k tr A' _ h => h.2.2.2.2.2.2.2.1)
    (fun k tr A' hk h => spq_pQB A (prepG G r) r v b harc (by omega) k tr A' hk h) A1
    (by obtain rfl := h1.1; exact h1)) le_rfl ?_
  intro tr2 A2 h2
  obtain ⟨htr2, hfr, ha, h7, h8, h9, -, -, h22, he⟩ := h2
  have hE : A2.e = qMem A (prepG G r) r v b := funext he
  have hQ : readEI A2.e (A2.v 7).toNat = probeQ (prepG G r) r v := by
    rw [h7, Int.toNat_natCast, hE]; exact spq_readQ (prepG G r) r v b A.e
  have hBz : (200 : ℤ) + 64 * (b + 4 + 3 * (prepG G r).arcs.length + G.n + tcap G : ℕ) < 2 ^ (W - 1) := by
    exact_mod_cast hB
  push_cast at hBz
  refine spq_mono (spq_flow (P := fun tr A' => tr = [probeQ (prepG G r) r v] ∧ Frm A A' ∧ A'.a = A.a ∧
      A'.v 8 = (b + 4 + 3 * (prepG G r).arcs.length : ℕ) ∧ A'.v 9 = (prepG G r).arcs.length ∧ A'.v 22 = 1 ∧
      A'.e = writeEI (qMem A (prepG G r) r v b) (b + 4 + 3 * (prepG G r).arcs.length) (probeQ (prepG G r) r v) (O (probeQ (prepG G r) r v)))
    (by rw [h7]; omega) (by rw [h7]; omega) (by rw [h8]; omega)
    (by rw [h8]; push_cast; omega) ?_ ?_ ?_) ?_ ?_
  · rw [h7, Int.toNat_natCast, hE]
    have hR : G.n + (prepG G r).arcs.length + tcap G < 2 ^ (W - 1) := by omega
    exact spq_reqOK G hG r v b hr hv A.e (by exact_mod_cast hR)
  · rw [hQ]; exact spq_valid G hG r v hr hv hvr
  · refine ⟨by rw [hQ], hfr, ha, h8, h9, h22, ?_⟩
    simp only [flowSt, h8, Int.toNat_natCast]
    rw [hQ, hE]
  · rw [hQ]; simp only [flowCost, probeQ, prepG]; rfl
  · intro tr A' h
    simp only [htr2, List.nil_append] at h ⊢
    obtain rfl := h1.1
    simpa using h

end ChenCapacityTerminals.Exact.SPI.SPQ


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPQ

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spq_icut_succ (arcs : List IntegerArc) (X : Finset ℕ) (k : ℕ) (hk : k < arcs.length) :
    icut (arcs.take (k + 1)) X = icut (arcs.take k) X +
      (if (arcs.getD k default).tail ∉ X ∧ (arcs.getD k default).head ∈ X then
        (arcs.getD k default).capacity else 0) := by
  unfold icut
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hk,
    List.getD_eq_getElem _ _ hk]
  simp

theorem spq_icut_le (arcs : List IntegerArc) (X : Finset ℕ) :
    icut arcs X ≤ (arcs.map IntegerArc.capacity).sum := by
  unfold icut
  induction arcs with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega

def pC1 : HS := .seq (.add 13 8 9) (.seq (.setc 14 0) (.seq (.setc 10 0) (.sub 11 10 9)))

def pCB : HS :=
  .seq (.aget 12 aPT 10) (.seq (.add 15 13 12) (.seq (.eget 16 15) (.seq (.aget 12 aPH 10)
  (.seq (.add 15 13 12) (.seq (.eget 17 15) (.seq (.sub 24 16 17)
  (.seq (.ite 24 (.seq (.aget 12 aPC 10) (.add 14 14 12)) .skip)
  (.seq (.add 10 10 22) (.sub 11 10 9)))))))))

def InvK (A : ISt) (Gp : IntegerInput) (X : Finset ℕ) (sb : ℕ) (k : ℕ) (tr : List IntegerQuery)
    (A' : ISt) : Prop :=
  tr = [] ∧ Frm A A' ∧ A'.a = A.a ∧ A'.e = A.e ∧ A'.v 9 = Gp.arcs.length ∧ A'.v 13 = sb ∧
  A'.v 22 = 1 ∧ A'.v 10 = k ∧ A'.v 11 = (k : ℤ) - Gp.arcs.length ∧
  A'.v 14 = icut (Gp.arcs.take k) X

theorem spq_pC1 (A : ISt) (Gp : IntegerInput) (X : Finset ℕ) (rb : ℕ)
    (h8 : A.v 8 = rb) (h9 : A.v 9 = Gp.arcs.length) (h22 : A.v 22 = 1) :
    XR W O pC1 A (scost pC1) (fun tr A' =>
      InvK A Gp X (rb + Gp.arcs.length) 0 tr A') := by
  unfold pC1
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_sub
  refine ⟨rfl, ?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat (first | exact spq_frm_refl A | refine spq_frm_setv ?_ (by decide))
  all_goals simp [h8, h9, h22, icut]

theorem spq_pCB (A : ISt) (Gp : IntegerInput) (X : Finset ℕ) (sb : ℕ)
    (harc : ∀ j < Gp.arcs.length,
      A.a aPT j = (Gp.arcs.getD j default).tail ∧ A.a aPH j = (Gp.arcs.getD j default).head ∧
      A.a aPC j = (Gp.arcs.getD j default).capacity)
    (hin : ∀ a ∈ Gp.arcs, a.tail < Gp.n ∧ a.head < Gp.n)
    (hX : ∀ u < Gp.n, A.e (sb + u) = if u ∈ X then 1 else 0)
    (hB : 200 + 64 * (sb + Gp.n + Gp.arcs.length) < 2 ^ (W - 1))
    (k : ℕ) (tr : List IntegerQuery) (A1 : ISt) (hk : k < Gp.arcs.length)
    (hI : InvK A Gp X sb k tr A1) :
    XR W O pCB A1 (scost pCB) (fun tr' A' => InvK A Gp X sb (k + 1) (tr ++ tr') A') := by
  have hW : 1 ≤ W := spq_W1 (by omega)
  obtain ⟨htr, hfr, ha, he, h9, h13, h22, h10, h11, h14⟩ := hI
  have hBz : (200 : ℤ) + 64 * (sb + Gp.n + Gp.arcs.length : ℕ) < 2 ^ (W - 1) := by
    exact_mod_cast hB
  push_cast at hBz
  obtain ⟨t1, t2, t3⟩ := harc k hk
  have hmem : Gp.arcs.getD k default ∈ Gp.arcs := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  obtain ⟨ht, hh⟩ := hin _ hmem
  obtain ⟨a, hae⟩ : ∃ a, Gp.arcs.getD k default = a := ⟨_, rfl⟩
  rw [hae] at t1 t2 t3 ht hh
  have t1' : A1.a 17 k = a.tail := by rw [ha]; exact t1
  have t2' : A1.a 18 k = a.head := by rw [ha]; exact t2
  have t3' : A1.a 19 k = a.capacity := by rw [ha]; exact t3
  have bt : A1.e (sb + a.tail) = if a.tail ∈ X then 1 else 0 := by rw [he]; exact hX _ ht
  have bh : A1.e (sb + a.head) = if a.head ∈ X then 1 else 0 := by rw [he]; exact hX _ hh
  have et : ((sb : ℤ) + a.tail).toNat = sb + a.tail := by omega
  have eh : ((sb : ℤ) + a.head).toNat = sb + a.head := by omega
  unfold pCB
  apply spq_seqS; apply spq_aget (by simp [h10]) (by simp [h10]; unfold Win; omega)
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_eget (by simp [h10, h13, aPT, t1']; omega) (by simp [h10, h13, aPT, t1']; omega)
  apply spq_seqS; apply spq_aget (by simp [h10]) (by simp [h10]; unfold Win; omega)
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_eget (by simp [h10, h13, aPH, t2']; omega) (by simp [h10, h13, aPH, t2']; omega)
  apply spq_seqS; apply spq_sub
  simp only [ISt.setv_v, ISt.setv_a, ISt.setv_e, Fin.reduceEq, ↓reduceIte, h10, h13,
    Int.toNat_natCast, aPT, aPH, t1', t2', et, eh, bt, bh]
  have hic := spq_icut_succ Gp.arcs X k hk
  rw [hae] at hic
  apply spq_seqS
  apply spq_iteS hW (by
    simp only [ISt.setv_v, ↓reduceIte]
    unfold ChenCapacityTerminals.Exact.SPI.InR; split_ifs <;> constructor <;> omega)
  · intro hlt
    simp only [ISt.setv_v, ↓reduceIte] at hlt
    have hc : a.tail ∉ X ∧ a.head ∈ X := by
      constructor
      · intro h; simp only [h, if_true] at hlt; split_ifs at hlt <;> omega
      · by_contra h; simp only [h, if_false] at hlt; split_ifs at hlt <;> omega
    apply spq_seqS; apply spq_aget (by simp [h10]) (by simp [h10]; unfold Win; omega)
    apply spq_add
    apply spq_seqS; apply spq_add
    apply spq_sub
    refine ⟨by simp [htr], ?_, by simp [ha], by simp [he], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat (first | exact hfr | refine spq_frm_setv ?_ (by decide))
    rotate_left 5
    · simp only [ISt.setv_v, ISt.setv_a, Fin.reduceEq, ↓reduceIte, h10, h14, Int.toNat_natCast]
      rw [hic, if_pos hc]
      have : A1.a aPC k = a.capacity := t3'
      rw [this]; push_cast; ring
    all_goals simp [h9, h10, h13, h22]
    all_goals ring
  · intro hlt
    simp only [ISt.setv_v, ↓reduceIte] at hlt
    have hc : ¬ (a.tail ∉ X ∧ a.head ∈ X) := by
      rintro ⟨h1, h2⟩; simp only [h1, h2, if_true, if_false] at hlt; omega
    apply spq_skip
    apply spq_seqS; apply spq_add
    apply spq_sub
    refine ⟨by simp [htr], ?_, by simp [ha], by simp [he], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat (first | exact hfr | refine spq_frm_setv ?_ (by decide))
    rotate_left 5
    · simp only [ISt.setv_v, Fin.reduceEq, ↓reduceIte, h14]
      rw [hic, if_neg hc]; simp
    all_goals simp [h9, h10, h13, h22]
    all_goals ring

def pCut : HS := .seq pC1 (.loop 11 pCB)

theorem spq_pCut (A : ISt) (Gp : IntegerInput) (X : Finset ℕ) (rb : ℕ)
    (h8 : A.v 8 = rb) (h9 : A.v 9 = Gp.arcs.length) (h22 : A.v 22 = 1)
    (harc : ∀ j < Gp.arcs.length,
      A.a aPT j = (Gp.arcs.getD j default).tail ∧ A.a aPH j = (Gp.arcs.getD j default).head ∧
      A.a aPC j = (Gp.arcs.getD j default).capacity)
    (hin : ∀ a ∈ Gp.arcs, a.tail < Gp.n ∧ a.head < Gp.n)
    (hX : ∀ u < Gp.n, A.e (rb + Gp.arcs.length + u) = if u ∈ X then 1 else 0)
    (hB : 200 + 64 * (rb + Gp.arcs.length + Gp.n + Gp.arcs.length) < 2 ^ (W - 1)) :
    XR W O pCut A (scost pC1 + (Gp.arcs.length * (scost pCB + 5) + 5)) (fun tr A' =>
      InvK A Gp X (rb + Gp.arcs.length) Gp.arcs.length tr A') := by
  have hW : 1 ≤ W := spq_W1 (by omega)
  unfold pCut
  apply spq_seq
  refine spq_mono (spq_pC1 A Gp X rb h8 h9 h22) le_rfl ?_
  intro tr1 A1 h1
  obtain rfl := h1.1
  refine spq_mono (spq_loopU hW 11 pCB Gp.arcs.length (scost pCB) (InvK A Gp X (rb + Gp.arcs.length))
    (by have : (Gp.arcs.length : ℤ) ≤ 2 ^ (W - 1) := by
          exact_mod_cast (by omega : Gp.arcs.length ≤ 2 ^ (W - 1))
        exact this)
    (fun k tr A' _ h => h.2.2.2.2.2.2.2.2.1)
    (fun k tr A' hk h => spq_pCB A Gp X (rb + Gp.arcs.length) harc hin hX (by omega) k tr A' hk h)
    A1 h1) le_rfl ?_
  intro tr A' h; simpa using h

end ChenCapacityTerminals.Exact.SPI.SPQ


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPQ

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem spq_listOf_succ (k : ℕ) (X : Finset ℕ) :
    listOf (k + 1) X = listOf k X ++ (if k ∈ X then [k] else []) := by
  unfold listOf
  rw [List.range_succ, List.filter_append]
  by_cases h : k ∈ X <;> simp [h]

theorem spq_listOf_len (k : ℕ) (X : Finset ℕ) : (listOf k X).length ≤ k := by
  unfold listOf
  exact (List.length_filter_le _ _).trans (by simp)

def pL1 : HS :=
  .seq (.add 18 13 gN) (.seq (.mov 19 18) (.seq (.setc 20 0) (.seq (.setc 25 0) (.sub 11 20 gN))))

def pLB : HS :=
  .seq (.add 15 13 20) (.seq (.eget 16 15) (.seq (.sub 24 25 16)
  (.seq (.ite 24 (.seq (.eset 19 20) (.add 19 19 22)) .skip)
  (.seq (.add 20 20 22) (.sub 11 20 gN)))))

def InvL (A : ISt) (X : Finset ℕ) (sb n : ℕ) (k : ℕ) (tr : List IntegerQuery) (A' : ISt) : Prop :=
  tr = [] ∧ Frm A A' ∧ A'.a = A.a ∧ A'.v 13 = sb ∧ A'.v 14 = A.v 14 ∧ A'.v 18 = (sb + n : ℕ) ∧
  A'.v 19 = (sb + n + (listOf k X).length : ℕ) ∧ A'.v 20 = k ∧ A'.v 11 = (k : ℤ) - n ∧
  A'.v 22 = 1 ∧ A'.v 25 = 0 ∧
  ∀ j, A'.e j = if sb + n ≤ j ∧ j < sb + n + (listOf k X).length then
    (((listOf k X).getD (j - (sb + n)) 0 : ℕ) : ℤ) else A.e j

theorem spq_pL1 (A : ISt) (X : Finset ℕ) (sb n : ℕ) (h13 : A.v 13 = sb) (hn : A.v gN = n)
    (h22 : A.v 22 = 1) :
    XR W O pL1 A (scost pL1) (fun tr A' => InvL A X sb n 0 tr A') := by
  have hn' : A.v 57 = n := hn
  unfold pL1
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_mov
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_sub
  refine ⟨rfl, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat (first | exact spq_frm_refl A | refine spq_frm_setv ?_ (by decide))
  rotate_left 8
  · intro j; simp [listOf]
  all_goals simp [gN, h13, hn', h22, listOf]

theorem spq_pLB (A : ISt) (X : Finset ℕ) (sb n : ℕ)
    (hX : ∀ u < n, A.e (sb + u) = if u ∈ X then 1 else 0) (hn : A.v gN = n)
    (hB : 200 + 64 * (sb + n + n) < 2 ^ (W - 1))
    (k : ℕ) (tr : List IntegerQuery) (A1 : ISt) (hk : k < n) (hI : InvL A X sb n k tr A1) :
    XR W O pLB A1 (scost pLB) (fun tr' A' => InvL A X sb n (k + 1) (tr ++ tr') A') := by
  have hW : 1 ≤ W := spq_W1 (by omega)
  obtain ⟨htr, hfr, ha, h13, h14, h18, h19, h20, h11, h22, h25, he⟩ := hI
  have hBz : (200 : ℤ) + 64 * (sb + n + n : ℕ) < 2 ^ (W - 1) := by exact_mod_cast hB
  push_cast at hBz h18 h19
  have hlen := spq_listOf_len k X
  have hn' : A1.v 57 = n := by rw [hfr 57 (by decide)]; exact hn
  have hbit : A1.e (sb + k) = if k ∈ X then 1 else 0 := by
    rw [he, if_neg (by omega)]; exact hX k hk
  have ek : ((sb : ℤ) + k).toNat = sb + k := by omega
  have hls := spq_listOf_succ k X
  unfold pLB
  apply spq_seqS; apply spq_add
  apply spq_seqS; apply spq_eget (by simp [h13, h20]; omega) (by simp [h13, h20]; omega)
  apply spq_seqS; apply spq_sub
  simp only [ISt.setv_v, ISt.setv_a, ISt.setv_e, Fin.reduceEq, ↓reduceIte, h13, h20, h25, ek, hbit]
  apply spq_seqS
  apply spq_iteS hW (by
    simp only [ISt.setv_v, ↓reduceIte]
    unfold ChenCapacityTerminals.Exact.SPI.InR; split_ifs <;> constructor <;> omega)
  · intro hlt
    simp only [ISt.setv_v, ↓reduceIte] at hlt
    have hkX : k ∈ X := by by_contra h; simp [h] at hlt
    rw [if_pos hkX] at hls
    have el : ((sb : ℤ) + n + (listOf k X).length).toNat = sb + n + (listOf k X).length := by
      omega
    apply spq_seqS; apply spq_eset (by simp [h19]; omega) (by simp [h19]; omega)
    apply spq_add
    apply spq_seqS; apply spq_add
    apply spq_sub
    refine ⟨by simp [htr], ?_, by simp [ha], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat (first | exact hfr | apply spq_frm_sete | refine spq_frm_setv ?_ (by decide))
    rotate_left 8
    · intro j
      simp only [ISt.setv_e, ISt.sete_e, ISt.setv_v, Fin.reduceEq, ↓reduceIte, h19, h20, el, hls,
        List.length_append, List.length_singleton]
      by_cases hj : j = sb + n + (listOf k X).length
      · subst hj
        rw [if_pos rfl, if_pos ⟨by omega, by omega⟩, show sb + n + (listOf k X).length - (sb + n) =
          (listOf k X).length by omega]
        simp
      · rw [if_neg hj, he j]
        by_cases hj2 : sb + n ≤ j ∧ j < sb + n + (listOf k X).length
        · rw [if_pos hj2, if_pos ⟨hj2.1, by omega⟩, List.getD_append _ _ _ _ (by omega)]
        · rw [if_neg hj2, if_neg (by omega)]
    all_goals simp [gN, h13, h14, h18, h19, h20, h22, h25, hls, hn']
    all_goals ring
  · intro hlt
    simp only [ISt.setv_v, ↓reduceIte] at hlt
    have hkX : k ∉ X := by intro h; simp [h] at hlt
    rw [if_neg hkX, List.append_nil] at hls
    apply spq_skip
    apply spq_seqS; apply spq_add
    apply spq_sub
    refine ⟨by simp [htr], ?_, by simp [ha], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat (first | exact hfr | apply spq_frm_sete | refine spq_frm_setv ?_ (by decide))
    rotate_left 8
    · intro j
      simp only [ISt.setv_e, hls, he j]
    all_goals simp [gN, h13, h14, h18, h19, h20, h22, h25, hls, hn']
    all_goals ring

def pList : HS := .seq pL1 (.loop 11 pLB)

theorem spq_pList (A : ISt) (X : Finset ℕ) (sb n : ℕ) (h13 : A.v 13 = sb) (hn : A.v gN = n)
    (h22 : A.v 22 = 1) (hX : ∀ u < n, A.e (sb + u) = if u ∈ X then 1 else 0)
    (hB : 200 + 64 * (sb + n + n) < 2 ^ (W - 1)) :
    XR W O pList A (scost pL1 + (n * (scost pLB + 5) + 5)) (fun tr A' =>
      InvL A X sb n n tr A') := by
  have hW : 1 ≤ W := spq_W1 (by omega)
  unfold pList
  apply spq_seq
  refine spq_mono (spq_pL1 A X sb n h13 hn h22) le_rfl ?_
  intro tr1 A1 h1
  obtain rfl := h1.1
  refine spq_mono (spq_loopU hW 11 pLB n (scost pLB) (InvL A X sb n)
    (by have : (n : ℤ) ≤ 2 ^ (W - 1) := by exact_mod_cast (by omega : n ≤ 2 ^ (W - 1))
        exact this)
    (fun k tr A' _ h => h.2.2.2.2.2.2.2.2.1)
    (fun k tr A' hk h => spq_pLB A X sb n hX hn hB k tr A' hk h) A1 h1) le_rfl ?_
  intro tr A' h; simpa using h

end ChenCapacityTerminals.Exact.SPI.SPQ


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPQ

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def pU : HS :=
  .seq (.sub 24 14 gBV) (.seq (.ite 24 (.seq (.mov gBV 14) (.seq (.mov gBP 18) (.sub gBL 19 18)))
    .skip) (.mov gFP 19))

def OutV (y : Fin NV) : Prop := y.val < 7 ∨ (57 ≤ y.val ∧ y.val ≤ 60)

theorem spq_pU (A : ISt) (acc cv lp len T : ℕ) (h14 : A.v 14 = acc) (hbv : A.v gBV = cv)
    (h18 : A.v 18 = lp) (h19 : A.v 19 = (lp + len : ℕ)) (hacc : acc ≤ T) (hcv : cv ≤ T)
    (hB : 200 + 64 * T < 2 ^ (W - 1)) :
    XR W O pU A (scost pU) (fun tr A' => tr = [] ∧ A'.e = A.e ∧ A'.a = A.a ∧
      A'.v gFP = (lp + len : ℕ) ∧ (∀ y, OutV y → A'.v y = A.v y) ∧
      (if acc < cv then A'.v gBV = acc ∧ A'.v gBP = lp ∧ A'.v gBL = len
       else A'.v gBV = A.v gBV ∧ A'.v gBP = A.v gBP ∧ A'.v gBL = A.v gBL)) := by
  have hW : 1 ≤ W := spq_W1 (by omega)
  have hBz : (200 : ℤ) + 64 * (T : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hB
  have hbv' : A.v 61 = cv := hbv
  unfold pU
  apply spq_seqS; apply spq_sub
  apply spq_seqS
  apply spq_iteS hW (by simp [gBV, h14, hbv']; constructor <;> omega)
  · intro hlt
    simp [gBV, h14, hbv'] at hlt
    apply spq_seqS; apply spq_mov
    apply spq_seqS; apply spq_mov
    apply spq_sub
    apply spq_mov
    refine ⟨rfl, by simp, by simp, ?_, ?_, ?_⟩
    · simp [gFP, gBL, gBP, gBV, h19]
    · intro y hy
      have : ¬ (y = 56 ∨ y = 61 ∨ y = 62 ∨ y = 63 ∨ y = 24) := by
        rintro (h | h | h | h | h) <;> subst h <;> unfold OutV at hy <;> revert hy <;> decide
      simp only [ISt.setv_v, gFP, gBL, gBP, gBV]
      rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), if_neg (by tauto),
        if_neg (by tauto)]
    · rw [if_pos (by exact_mod_cast hlt)]
      simp [gFP, gBL, gBP, gBV, h14, h18, h19]
  · intro hlt
    simp [gBV, h14, hbv'] at hlt
    apply spq_skip
    apply spq_mov
    refine ⟨rfl, by simp, by simp, ?_, ?_, ?_⟩
    · simp [gFP, h19]
    · intro y hy
      have : ¬ (y = 56 ∨ y = 24) := by
        rintro (h | h) <;> subst h <;> unfold OutV at hy <;> revert hy <;> decide
      simp only [ISt.setv_v, gFP]
      rw [if_neg (by tauto), if_neg (by tauto)]
    · rw [if_neg (by omega)]
      simp [gFP, gBL, gBP, gBV]

theorem spq_shoreBit (E : ℕ → ℤ) (rb : ℕ) (Q : IntegerQuery) (Ans : IntegerAnswer) (u : ℕ)
    (hu : u < Q.graph.n) :
    writeEI E rb Q Ans (rb + Q.graph.arcs.length + u) = if u ∈ Ans.shore then 1 else 0 := by
  unfold writeEI
  rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩,
    show rb + Q.graph.arcs.length + u - rb - Q.graph.arcs.length = u by omega]

theorem spq_icut_tcap (G : IntegerInput) (r : ℕ) (X : Finset ℕ) :
    icut (prepG G r).arcs X ≤ tcap G :=
  (spq_icut_le _ X).trans (SP.SPP.spp_tcap G r)

def probe : HS := .seq pQF (.seq pCut (.seq pList pU))

theorem spq_probe (G : IntegerInput) (hG : G.Valid) (r v : ℕ) (hr : r < G.n) (hv : v < G.n)
    (hvr : v ≠ r) (A : ISt) (c : ℕ × List ℕ) (h0 : A.v 0 = v) (hn : A.v gN = G.n)
    (hrr : A.v gR = r) (hm : A.a aG 0 = (prepG G r).arcs.length)
    (harc : ∀ j < (prepG G r).arcs.length,
      A.a aPT j = ((prepG G r).arcs.getD j default).tail ∧
      A.a aPH j = ((prepG G r).arcs.getD j default).head ∧
      A.a aPC j = ((prepG G r).arcs.getD j default).capacity)
    (hF : Fresh A) (hI : IncAt A c) (hc : c.1 ≤ tcap G)
    (hB : 200 + 64 * (fpOf A + 8 * (G.n + (prepG G r).arcs.length + 1)) + 64 * tcap G <
      2 ^ (W - 1)) :
    XR W O probe A (1000 * (G.n + (prepG G r).arcs.length + 1)) (fun tr A' =>
      tr = [probeQ (prepG G r) r v] ∧ A'.a = A.a ∧ (∀ y, OutV y → A'.v y = A.v y) ∧ Fresh A' ∧
      fpOf A ≤ fpOf A' ∧ fpOf A' ≤ fpOf A + 4 * (G.n + (prepG G r).arcs.length + 1) ∧
      (∀ j < fpOf A, A'.e j = A.e j) ∧
      IncAt A' (if (probeCand O (prepG G r) r v).1 < c.1 then probeCand O (prepG G r) r v
        else c)) := by
  have hW : 1 ≤ W := spq_W1 (by omega)
  obtain ⟨hF0, hFz⟩ := hF
  have hb : A.v gFP = (fpOf A : ℕ) := by unfold fpOf; omega
  have hin : ∀ a ∈ (prepG G r).arcs, a.tail < (prepG G r).n ∧ a.head < (prepG G r).n := by
    intro a ha; have := SP.SPP.spp_prep_props G hG r a ha; exact ⟨this.1, this.2.1⟩
  have hQn : (probeQ (prepG G r) r v).graph.n = G.n := rfl
  have hQm : (probeQ (prepG G r) r v).graph.arcs.length = (prepG G r).arcs.length := rfl
  unfold probe
  refine spq_mono (c := (scost pQ1 + (((prepG G r).arcs.length * (scost pQB + 5) + 5) +
      (4 + 4 * (prepG G r).arcs.length + 2 * G.n))) + ((scost pC1 +
      ((prepG G r).arcs.length * (scost pCB + 5) + 5)) + ((scost pL1 + (G.n * (scost pLB + 5) + 5))
      + scost pU))) ?_ ?_ (fun _ _ h => h)
  swap
  · simp only [scost, pQ1, pQB, pC1, pCB, pL1, pLB, pU]; omega
  apply spq_seq
  refine spq_mono (spq_pQF G hG r v (fpOf A) hr hv hvr A h0 hn hrr hm hb harc (by omega))
    le_rfl ?_
  rintro tr3 A3 ⟨htr3, hfr3, ha3, h8, h9, h22, he3⟩
  apply spq_seq
  have harc3 : ∀ j < (prepG G r).arcs.length,
      A3.a aPT j = ((prepG G r).arcs.getD j default).tail ∧
      A3.a aPH j = ((prepG G r).arcs.getD j default).head ∧
      A3.a aPC j = ((prepG G r).arcs.getD j default).capacity := by rw [ha3]; exact harc
  have hX3 : ∀ u < (prepG G r).n, A3.e (fpOf A + 4 + 3 * (prepG G r).arcs.length +
      (prepG G r).arcs.length + u) = if u ∈ (O (probeQ (prepG G r) r v)).shore then 1 else 0 := by
    intro u hu; rw [he3, ← hQm]; exact spq_shoreBit _ _ _ _ u hu
  refine spq_mono (spq_pCut A3 (prepG G r) (O (probeQ (prepG G r) r v)).shore
    (fpOf A + 4 + 3 * (prepG G r).arcs.length) h8 h9 h22 harc3 hin hX3 (by
      show 200 + 64 * (fpOf A + 4 + 3 * (prepG G r).arcs.length + (prepG G r).arcs.length + G.n +
        (prepG G r).arcs.length) < 2 ^ (W - 1)
      omega)) le_rfl ?_
  rintro tr4 A4 ⟨htr4, hfr4, ha4, he4, -, h13, h22', -, -, h14⟩
  apply spq_seq
  have hn4 : A4.v gN = G.n := by
    rw [hfr4 gN (by decide), hfr3 gN (by decide)]; exact hn
  have hX4 : ∀ u < G.n, A4.e (fpOf A + 4 + 3 * (prepG G r).arcs.length +
      (prepG G r).arcs.length + u) = if u ∈ (O (probeQ (prepG G r) r v)).shore then 1 else 0 := by
    intro u hu; rw [he4]; exact hX3 u hu
  refine spq_mono (spq_pList A4 (O (probeQ (prepG G r) r v)).shore _ G.n h13 hn4 h22' hX4
    (by omega)) le_rfl ?_
  rintro tr5 A5 ⟨htr5, hfr5, ha5, -, h14', h18, h19, -, -, -, -, he5⟩
  have hbv5 : A5.v gBV = c.1 := by
    rw [hfr5 gBV (by decide), hfr4 gBV (by decide), hfr3 gBV (by decide)]; exact hI.1
  refine spq_mono (spq_pU A5 (icut (prepG G r).arcs (O (probeQ (prepG G r) r v)).shore) c.1 _ _
    (tcap G) (by rw [h14', h14, List.take_length]) hbv5 h18 h19 (spq_icut_tcap G r _) hc
    (by omega)) le_rfl ?_
  rintro tr6 A6 ⟨htr6, he6, ha6, hfp6, hout6, hinc6⟩
  set b := fpOf A with hbdef
  set m := (prepG G r).arcs.length with hmdef
  set X := (O (probeQ (prepG G r) r v)).shore with hXdef
  set L := listOf G.n X with hLdef
  have hlenL : L.length ≤ G.n := spq_listOf_len _ _
  have hfp : fpOf A6 = b + 4 + 3 * m + m + G.n + L.length := by
    unfold fpOf; rw [hfp6, Int.toNat_natCast]
  have hE : ∀ j, A6.e j = if b + 4 + 3 * m + m + G.n ≤ j ∧ j < b + 4 + 3 * m + m + G.n + L.length
      then ((L.getD (j - (b + 4 + 3 * m + m + G.n)) 0 : ℕ) : ℤ)
      else writeEI (qMem A (prepG G r) r v b) (b + 4 + 3 * m) (probeQ (prepG G r) r v)
        (O (probeQ (prepG G r) r v)) j := by
    intro j; rw [he6, he5 j, he4, he3]
  have hlow : ∀ j < b + 4 + 3 * m, writeEI (qMem A (prepG G r) r v b) (b + 4 + 3 * m)
      (probeQ (prepG G r) r v) (O (probeQ (prepG G r) r v)) j = qMem A (prepG G r) r v b j := by
    intro j hj; unfold writeEI; rw [if_neg (by omega), if_neg (by omega)]
  have hhigh : ∀ j, b + 4 + 3 * m + m + G.n ≤ j → writeEI (qMem A (prepG G r) r v b)
      (b + 4 + 3 * m) (probeQ (prepG G r) r v) (O (probeQ (prepG G r) r v)) j = A.e j := by
    intro j hj; unfold writeEI
    rw [if_neg (by rw [hQm]; omega), if_neg (by rw [hQm, hQn]; omega)]
    unfold qMem; rw [if_neg (by omega)]
  have hbelow : ∀ j < b, A6.e j = A.e j := by
    intro j hj
    rw [hE j, if_neg (by omega), hlow j (by omega)]
    unfold qMem; rw [if_neg (by omega)]
  refine ⟨by simp [htr3, htr4, htr5, htr6], by rw [ha6, ha5, ha4, ha3], ?_, ?_, by omega,
    by omega, hbelow, ?_⟩
  · intro y hy
    have hy' : y.val < 7 ∨ 56 ≤ y.val := by unfold OutV at hy; omega
    rw [hout6 y hy, hfr5 y hy', hfr4 y hy', hfr3 y hy']
  · refine ⟨by rw [hfp6]; positivity, fun j hj => ?_⟩
    rw [hE j, if_neg (by omega), hhigh j (by omega)]
    exact hFz j (by omega)
  · have hcand : probeCand O (prepG G r) r v = (icut (prepG G r).arcs X, L) := rfl
    rw [hcand]
    by_cases hlt : icut (prepG G r).arcs X < c.1
    · rw [if_pos hlt] at hinc6 ⊢
      obtain ⟨g1, g2, g3⟩ := hinc6
      refine ⟨g1, g3, by rw [g2]; positivity, ?_, fun j hj => ?_⟩
      · rw [g2, hfp]; simp
      · rw [g2, Int.toNat_natCast, hE, if_pos ⟨by omega, by simp at hj; omega⟩,
          show b + 4 + 3 * m + m + G.n + j - (b + 4 + 3 * m + m + G.n) = j by omega]
    · rw [if_neg hlt] at hinc6 ⊢
      obtain ⟨g1, g2, g3⟩ := hinc6
      have hP : A5.v gBP = A.v gBP := by
        rw [hfr5 gBP (by decide), hfr4 gBP (by decide), hfr3 gBP (by decide)]
      have hL5 : A5.v gBL = A.v gBL := by
        rw [hfr5 gBL (by decide), hfr4 gBL (by decide), hfr3 gBL (by decide)]
      obtain ⟨i1, i2, i3, i4, i5⟩ := hI
      refine ⟨by rw [g1, hbv5], by rw [g3, hL5, i2], by rw [g2, hP]; exact i3, ?_, ?_⟩
      · rw [g2, hP, hfp]; omega
      · intro j hj; rw [g2, hP, hbelow _ (by have := i4; omega)]; exact i5 j hj

end ChenCapacityTerminals.Exact.SPI.SPQ


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPQ

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def Core (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ) (A0 : ISt)
    (c0 : ℕ × List ℕ) (T : Finset ℕ) (kk : ℕ) (tr : List IntegerQuery) (S : ISt) : Prop :=
  tr = (listOf kk T).map (probeQ (prepG G r) r) ∧ S.a = A0.a ∧ S.v 1 = G.n ∧
  (∀ y : Fin NV, 57 ≤ y.val ∧ y.val ≤ 60 → S.v y = A0.v y) ∧ Fresh S ∧ fpOf A0 ≤ fpOf S ∧
  fpOf S ≤ fpOf A0 + 4 * (G.n + (prepG G r).arcs.length + 1) * (listOf kk T).length ∧
  (∀ j < fpOf A0, S.e j = A0.e j) ∧
  IncAt S (bestOf c0 ((listOf kk T).map (probeCand O (prepG G r) r))) ∧
  (bestOf c0 ((listOf kk T).map (probeCand O (prepG G r) r))).1 ≤ tcap G

theorem spq_core_setv {G : IntegerInput} {r : ℕ} {A0 : ISt} {c0 : ℕ × List ℕ} {T : Finset ℕ}
    {kk : ℕ} {tr : List IntegerQuery} {S : ISt} (h : Core O G r A0 c0 T kk tr S) (x : Fin NV)
    (hx : x.val ≠ 1 ∧ x.val < 56) (z : ℤ) : Core O G r A0 c0 T kk tr (S.setv x z) := by
  have hv : ∀ y : Fin NV, (y.val = 1 ∨ 56 ≤ y.val) → (S.setv x z).v y = S.v y := by
    intro y hy; rw [ISt.setv_v, if_neg (fun e => by subst e; omega)]
  have hfp : fpOf (S.setv x z) = fpOf S := by unfold fpOf; rw [hv gFP (by decide)]
  obtain ⟨h1, h2, h3, h4, ⟨f1, f2⟩, h6, h7, h8, ⟨i1, i2, i3, i4, i5⟩, h10⟩ := h
  refine ⟨h1, h2, by rw [hv 1 (by decide)]; exact h3, fun y hy => by rw [hv y (by omega)]; exact h4 y hy,
    ⟨by rw [hv gFP (by decide)]; exact f1, fun j hj => f2 j (by rw [hfp] at hj; exact hj)⟩,
    by rw [hfp]; exact h6, by rw [hfp]; exact h7, h8,
    ⟨by rw [hv gBV (by decide)]; exact i1, by rw [hv gBL (by decide)]; exact i2,
      by rw [hv gBP (by decide)]; exact i3, by rw [hv gBP (by decide), hfp]; exact i4,
      by rw [hv gBP (by decide)]; exact i5⟩, h10⟩

def oTail : HS := .seq (.setc 5 1) (.seq (.add 0 0 5) (.sub 2 0 1))

def InvO (O : IntegerQuery → IntegerAnswer) (G : IntegerInput) (r : ℕ) (A0 : ISt)
    (c0 : ℕ × List ℕ) (T : Finset ℕ) (k : ℕ) (tr : List IntegerQuery) (S : ISt) : Prop :=
  Core O G r A0 c0 T k tr S ∧ S.v 0 = k ∧ S.v 2 = (k : ℤ) - G.n

theorem spq_oTail (G : IntegerInput) (r : ℕ) (A0 : ISt) (c0 : ℕ × List ℕ) (T : Finset ℕ)
    (k : ℕ) (tr : List IntegerQuery) (S : ISt) (h : Core O G r A0 c0 T (k + 1) tr S)
    (h0 : S.v 0 = k) :
    XR W O oTail S (scost oTail) (fun tr' A' => InvO O G r A0 c0 T (k + 1) (tr ++ tr') A') := by
  unfold oTail
  apply spq_seqS; apply spq_setc (by decide)
  apply spq_seqS; apply spq_add
  apply spq_sub
  have h1 := h.2.2.1
  simp only [List.append_nil]
  refine ⟨spq_core_setv (spq_core_setv (spq_core_setv h _ (by decide) _) _ (by decide) _) _
    (by decide) _, ?_, ?_⟩
  · simp [h0]
  · simp [h0, h1]

theorem spq_listOf_mono (T : Finset ℕ) {k n : ℕ} (h : k ≤ n) :
    (listOf k T).length ≤ (listOf n T).length := by
  induction n with
  | zero => have : k = 0 := by omega
            subst this; exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · rw [spq_listOf_succ, List.length_append]; have := ih (by omega); omega
    · have : k = n + 1 := by omega
      subst this; exact le_rfl

theorem spq_bestOf_snoc (c0 c : ℕ × List ℕ) (l : List (ℕ × List ℕ)) :
    bestOf c0 (l ++ [c]) = if c.1 < (bestOf c0 l).1 then c else bestOf c0 l := by
  unfold bestOf; rw [List.foldl_append]; rfl

theorem spq_xr_gen {s : HS} {S : ISt} {c : ℕ} {P : List IntegerQuery → ISt → Prop}
    (h : ∀ S0, S0 = S → XR W O s S0 c P) : XR W O s S c P := h S rfl

def i3 : HS := .ite 4 .skip probe
def i2 : HS := .ite 4 .skip (.seq (.setc 6 0) (.seq (.sub 4 6 4) i3))
def i1 : HS := .ite 3 .skip (.seq (.setc 5 1) (.seq (.sub 4 3 5) i2))
def oBody : HS := .seq (.aget 3 aTF 0) (.seq i1 oTail)

theorem spq_core_skip {G : IntegerInput} {r : ℕ} {A0 : ISt} {c0 : ℕ × List ℕ} {T : Finset ℕ}
    {k : ℕ} {tr : List IntegerQuery} {S : ISt} (h : Core O G r A0 c0 T k tr S) (hk : k ∉ T) :
    Core O G r A0 c0 T (k + 1) tr S := by
  unfold Core; rw [spq_listOf_succ, if_neg hk, List.append_nil]; exact h

theorem spq_ostep (G : IntegerInput) (hG : G.Valid) (r : ℕ) (hr : r < G.n) (A0 : ISt)
    (c0 : ℕ × List ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range G.n \ {r})
    (hMem : MemAt A0 aTF G.n T) (hInR : ∀ v < G.n, ChenCapacityTerminals.Exact.SPI.InR W (A0.a aTF v)) (hGp : GpAt A0 G r)
    (hB : 200 + 64 * (fpOf A0 + (4 * (listOf G.n T).length + 8) *
      (G.n + (prepG G r).arcs.length + 1)) + 64 * tcap G < 2 ^ (W - 1))
    (k : ℕ) (tr : List IntegerQuery) (A1 : ISt) (hk : k < G.n)
    (hI : InvO O G r A0 c0 T k tr A1) :
    XR W O oBody A1 (scost (.aget 3 aTF 0) + (((130 + (if k ∈ T then
      1000 * (G.n + (prepG G r).arcs.length + 1) else 0)) + 5) + scost oTail))
      (fun tr' A' => InvO O G r A0 c0 T (k + 1) (tr ++ tr') A') := by
  have hW : 1 ≤ W := spq_W1 (by omega)
  obtain ⟨hC, h0, h2⟩ := hI
  have ha1 : A1.a = A0.a := hC.2.1
  have hx := hInR k hk
  have hmem := hMem k hk
  have hlk := spq_listOf_mono T hk.le
  generalize hQd : (4 * (listOf G.n T).length + 8) * (G.n + (prepG G r).arcs.length + 1) = Q at hB
  have hQ : G.n + (prepG G r).arcs.length + 1 ≤ Q := by
    rw [← hQd]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hx1 := hx.1
  have hx2 := hx.2
  have hpos : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
  unfold oBody
  apply spq_seq
  apply spq_aget (by rw [h0]; omega) (by rw [h0]; unfold Win; simp; omega)
  rw [h0, Int.toNat_natCast, ha1]
  apply spq_seq
  have hC1 := spq_core_setv hC 3 (by decide) (A0.a aTF k)
  apply spq_ite hW (by simpa using hx)
  · intro hlt
    simp only [ISt.setv_v, ↓reduceIte] at hlt
    have hkT : k ∉ T := fun h => by have := hmem.2 h; omega
    apply spq_skip
    exact spq_mono (spq_oTail G r A0 c0 T k _ _ (spq_core_skip hC1 hkT) (by simp [h0])) le_rfl
      (fun tr' A' h => by simpa using h)
  · intro hge
    simp only [ISt.setv_v, ↓reduceIte] at hge
    refine spq_mono (c := scost (.setc 5 1) + (scost (.sub 4 3 5) + ((65 + (if k ∈ T then
      1000 * (G.n + (prepG G r).arcs.length + 1) else 0)) + 5))) ?_ (by simp [scost]; omega)
      (fun _ _ h => h)
    apply spq_seq; apply spq_setc (by decide)
    apply spq_seq; apply spq_sub
    have hC2 := spq_core_setv (spq_core_setv hC1 5 (by decide) 1) 4 (by decide) (A0.a aTF k - 1)
    apply spq_ite hW (by simp only [ISt.setv_v, ↓reduceIte, Fin.reduceEq]; unfold ChenCapacityTerminals.Exact.SPI.InR; constructor <;> omega)
    · intro hlt
      simp at hlt
      have hkT : k ∉ T := fun h => by have := hmem.2 h; omega
      apply spq_skip
      exact spq_mono (spq_oTail G r A0 c0 T k _ _ (spq_core_skip hC2 hkT) (by simp [h0])) le_rfl
        (fun tr' A' h => by simpa using h)
    · intro hge2
      simp at hge2
      refine spq_mono (c := scost (.setc 6 0) + (scost (.sub 4 6 4) + ((if k ∈ T then
        1000 * (G.n + (prepG G r).arcs.length + 1) else 0) + 5))) ?_ (by simp [scost]; omega)
        (fun _ _ h => h)
      apply spq_seq; apply spq_setc (by decide)
      apply spq_seq; apply spq_sub
      have hC3 := spq_core_setv (spq_core_setv hC2 6 (by decide) 0) 4 (by decide)
        (0 - (A0.a aTF k - 1))
      apply spq_ite hW (by simp only [ISt.setv_v, ↓reduceIte, Fin.reduceEq]; unfold ChenCapacityTerminals.Exact.SPI.InR; constructor <;> omega)
      · intro hlt
        simp at hlt
        have hkT : k ∉ T := fun h => by have := hmem.2 h; omega
        apply spq_skip
        exact spq_mono (spq_oTail G r A0 c0 T k _ _ (spq_core_skip hC3 hkT) (by simp [h0]))
          le_rfl (fun tr' A' h => by simpa using h)
      · intro hge3
        simp at hge3
        have hkT : k ∈ T := hmem.1 (by omega)
        rw [if_pos hkT]
        apply spq_xr_gen
        intro S0 hS0e
        have hC3' : Core O G r A0 c0 T k tr S0 := by rw [hS0e]; exact hC3
        have hS0 : S0.v 0 = k := by rw [hS0e]; simp [h0]
        clear hC3 hS0e
        have hkr : k ≠ r := fun e => by
          have := hT hkT; rw [e] at this; simp at this
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hC3'
        have hl1 := spq_listOf_succ k T
        rw [if_pos hkT] at hl1
        have e1 : 4 * (G.n + (prepG G r).arcs.length + 1) * (listOf k T).length ≤
            4 * (G.n + (prepG G r).arcs.length + 1) * (listOf G.n T).length :=
          Nat.mul_le_mul_left _ hlk
        have e2 : Q = 4 * (G.n + (prepG G r).arcs.length + 1) * (listOf G.n T).length +
            8 * (G.n + (prepG G r).arcs.length + 1) := by rw [← hQd]; ring
        refine spq_mono (spq_probe G hG r k hr hk hkr _ _ hS0
          ((c4 gN (by decide)).trans hGp.hn) ((c4 gR (by decide)).trans hGp.hr)
          (by have := hGp.hm; rw [← c2] at this; exact this)
          (by have := hGp.harc; rw [← c2] at this; exact this) c5 c9 c10 (by omega))
          le_rfl ?_
        rintro tr1 B ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
        have hB0 : B.v 0 = k := by rw [p3 0 (Or.inl (by decide))]; exact hS0
        have hCB : Core O G r A0 c0 T (k + 1) (tr ++ tr1) B := by
          refine ⟨by rw [p1, c1, hl1, List.map_append]; rfl, p2.trans c2,
            by rw [p3 1 (Or.inl (by decide))]; exact c3, fun y hy => by
              rw [p3 y (by unfold OutV; omega)]; exact c4 y hy, p4, c6.trans p5, ?_,
            fun j hj => by rw [p7 j (lt_of_lt_of_le hj c6)]; exact c8 j hj, ?_, ?_⟩
          · rw [hl1, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]; omega
          · rw [hl1, List.map_append, List.map_singleton, spq_bestOf_snoc]; exact p8
          · rw [hl1, List.map_append, List.map_singleton, spq_bestOf_snoc]
            split_ifs
            · exact spq_icut_tcap G r _
            · exact c10
        exact spq_mono (spq_oTail G r A0 c0 T k _ _ hCB hB0) le_rfl
          (fun tr' A' h => by simpa using h)

end ChenCapacityTerminals.Exact.SPI.SPQ


end


