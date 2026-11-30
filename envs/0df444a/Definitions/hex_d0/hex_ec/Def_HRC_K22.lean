-- Prove2me | Definitions.hex_d0.hex_ec.Def_HRC_K22
-- name    : HRC_K22
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:18:44.412929+00:00
-- url     : https://prove2.me/theorems/d0ec4ce7-4e91-5a24-b920-03e4369376a6
-- title:
--   Hypergraph recovery library, part K22 (the k = 2 branch)
-- statement:
--   Part `HRC_K22` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component K2 (the k = 2 branch).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The $k=2$ branch: the certificate as a union of per-sample forests, explicit parameters, bridge recovery from a separator-good certificate (Lemma D.2 and D.3), and the core decoder for $k=2$ with failure probability at most $1/8$.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.K2.Cert`: K2 deliverable 2: the certificate is good with high probability
--
--   - `Solutions.K2.CertParams`: K2 deliverable 2: explicit parameters, certificate failure `≤ 1/32`
--
--   - `Solutions.K2.Dec`: K2 deliverable 3: the `k = 2` core decoder fails with probability `≤ 1/8`
--
--   It builds on the parts `HRC_AGM1`, `HRC_K21`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Appendix D (Theorem D.1, Lemmas D.2, D.3)

import Mathlib
import Definitions.hex_30.hex_bd.Def_HRC_AGM1
import Definitions.hex_29.hex_64.Def_HRC_K21

section
namespace HypRecov.K2
open Finset PunctSketch HypRecov.PR
def wPair {n : ℕ} (E : Finset (Finset (Fin n))) (a b : Fin n) : ℕ :=
  (E.filter (fun e => a ∈ e ∧ b ∈ e)).card
def wMod {n : ℕ} (p : ℕ) (E : Finset (Finset (Fin n))) : ℕ → ℕ → ZMod p :=
  fun u v => if h : u < n ∧ v < n then ((wPair E ⟨u, h.1⟩ ⟨v, h.2⟩ : ℕ) : ZMod p) else 0
theorem wPair_symm {n : ℕ} (E : Finset (Finset (Fin n))) (a b : Fin n) : wPair E a b = wPair E b a := by
  unfold wPair; congr 1; apply Finset.filter_congr; intro e _; exact and_comm
theorem wPair_eq_zero {n : ℕ} (E : Finset (Finset (Fin n))) (a b : Fin n) (hab : a ≠ b)
    (hn : ¬ (twoSection E).Adj a b) : wPair E a b = 0 := by
  unfold wPair
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hh
  exact hn ⟨hab, e, he, hh.1, hh.2⟩
def PrimeGood {n : ℕ} (p : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ a b : Fin n, a ≠ b → (twoSection E).Adj a b → ((wPair E a b : ℕ) : ZMod p) ≠ 0
theorem mem_toLE_iff {n : ℕ} (R : Finset (Fin n)) (x : ℕ) :
    x ∈ FLOW.toLE R ↔ ∃ hx : x < n, (⟨x, hx⟩ : Fin n) ∈ R := by
  rw [FLOW.mem_toLE]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.isLt, ha⟩
  · rintro ⟨hx, h⟩; exact ⟨_, h, rfl⟩
theorem toLE_nodup {n : ℕ} (R : Finset (Fin n)) : (FLOW.toLE R).Nodup := by
  unfold FLOW.toLE
  exact ((List.nodup_finRange n).filter _).map Fin.val_injective
theorem sAdj_iff {n p : ℕ} (E : Finset (Finset (Fin n))) (hg : PrimeGood p E) (R : Finset (Fin n))
    (u v : ℕ) : AGM.sAdj (FLOW.toLE R) (wMod p E) u v ↔
      ∃ hu : u < n, ∃ hv : v < n, (⟨u, hu⟩ : Fin n) ∈ R ∧ (⟨v, hv⟩ : Fin n) ∈ R ∧
        (twoSection E).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold AGM.sAdj
  rw [mem_toLE_iff, mem_toLE_iff]
  constructor
  · rintro ⟨⟨hu, huR⟩, ⟨hv, hvR⟩, hne, hW⟩
    refine ⟨hu, hv, huR, hvR, ?_⟩
    by_contra hadj
    apply hW
    have hab : (⟨u, hu⟩ : Fin n) ≠ ⟨v, hv⟩ := fun h => hne (Fin.ext_iff.1 h)
    have h0 := wPair_eq_zero E _ _ hab hadj
    unfold wMod
    rw [dif_pos ⟨(min_lt_iff.2 (Or.inl hu)), (max_lt hu hv)⟩]
    rcases le_total u v with h | h
    · have e1 : min u v = u := min_eq_left h
      have e2 : max u v = v := max_eq_right h
      simp only [e1, e2, h0, Nat.cast_zero]
    · have e1 : min u v = v := min_eq_right h
      have e2 : max u v = u := max_eq_left h
      simp only [e1, e2, wPair_symm E ⟨v, hv⟩ ⟨u, hu⟩, h0, Nat.cast_zero]
  · rintro ⟨hu, hv, huR, hvR, hadj⟩
    refine ⟨⟨hu, huR⟩, ⟨hv, hvR⟩, fun h => hadj.1 (Fin.ext h), ?_⟩
    have hW := hg _ _ hadj.1 hadj
    unfold wMod
    rw [dif_pos ⟨(min_lt_iff.2 (Or.inl hu)), (max_lt hu hv)⟩]
    rcases le_total u v with h | h
    · have e1 : min u v = u := min_eq_left h
      have e2 : max u v = v := max_eq_right h
      simp only [e1, e2]; exact hW
    · have e1 : min u v = v := min_eq_right h
      have e2 : max u v = u := max_eq_left h
      simp only [e1, e2]; rw [wPair_symm]; exact hW
theorem reach_of_FR {n : ℕ} (F : List (ℕ × ℕ)) (hF : ∀ e ∈ F, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (x y : ℕ) (h : AGM.FR F x y) :
    x = y ∨ ∃ hx : x < n, ∃ hy : y < n, (cGraph n F).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | rel a b hab =>
    obtain ⟨ha, hb, hne⟩ := hF _ hab
    right
    refine ⟨ha, hb, SimpleGraph.Adj.reachable ?_⟩
    show adjB F a b = true
    rw [adjB_iff]; exact ⟨hne, Or.inl hab⟩
  | refl a => left; rfl
  | symm a b _ ih =>
    rcases ih with rfl | ⟨ha, hb, hr⟩
    · left; rfl
    · right; exact ⟨hb, ha, hr.symm⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨ha, hb, hr1⟩
    · exact ih2
    · rcases ih2 with rfl | ⟨hb', hc, hr2⟩
      · right; exact ⟨ha, hb, hr1⟩
      · right; exact ⟨ha, hc, hr1.trans hr2⟩
theorem spanOK_of_forest {n p : ℕ} (E : Finset (Finset (Fin n))) (hg : PrimeGood p E)
    (R : Finset (Fin n)) (F : List (ℕ × ℕ))
    (hF : AGM.IsSpanningForest (AGM.sAdj (FLOW.toLE R) (wMod p E)) (FLOW.toLE R) F) :
    SpanOK (twoSection E) R (cGraph n F) := by
  have hedge : ∀ e ∈ F, ∃ hu : e.1 < n, ∃ hv : e.2 < n, (⟨e.1, hu⟩ : Fin n) ∈ R ∧
      (⟨e.2, hv⟩ : Fin n) ∈ R ∧ (twoSection E).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ :=
    fun e he => (sAdj_iff E hg R _ _).1 (hF.1 e he)
  refine ⟨fun a b hab => ?_, fun a b hab ha hb => ?_⟩
  · have := (adjB_iff F a.val b.val).1 hab
    rcases this.2 with h | h
    · obtain ⟨_, _, h1, h2, h3⟩ := hedge _ h
      exact ⟨h3, h1, h2⟩
    · obtain ⟨_, _, h1, h2, h3⟩ := hedge _ h
      exact ⟨h3.symm, h2, h1⟩
  · have hs : AGM.sAdj (FLOW.toLE R) (wMod p E) a.val b.val :=
      (sAdj_iff E hg R _ _).2 ⟨a.isLt, b.isLt, ha, hb, hab⟩
    have hU : ∀ x : Fin n, x ∈ R → x.val ∈ FLOW.toLE R := fun x hx =>
      (mem_toLE_iff R _).2 ⟨x.isLt, hx⟩
    have hFR := (hF.2.1 _ (hU a ha) _ (hU b hb)).2 (.rel _ _ hs)
    have hwf : ∀ e ∈ F, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he => by
      obtain ⟨hu, hv, -, -, h3⟩ := hedge e he
      exact ⟨hu, hv, fun h => h3.1 (Fin.ext h)⟩
    rcases reach_of_FR F hwf _ _ hFR with h | ⟨_, _, hr⟩
    · exact absurd (Fin.ext h) hab.1
    · exact hr
def colOf {L n h : ℕ} (ω : Fin L → Fin n → Fin h) : List (List ℕ) :=
  List.ofFn fun i => List.ofFn fun a => (ω i a).val
def seedOf {L h m : ℕ} (s : Fin L → Fin h → (Fin m → Fin 2)) : List (List (List Bool)) :=
  List.ofFn fun i => List.ofFn fun c => bitsOf (s i c)
theorem getD_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) (d : α) (i : ℕ) (hi : i < m) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]
theorem getD_map_range {α : Type*} (m : ℕ) (f : ℕ → α) (d : α) (i : ℕ) (hi : i < m) :
    ((List.range m).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]
theorem sampU_colOf {L n h : ℕ} (ω : Fin L → Fin n → Fin h) (i : Fin L) (c : Fin h) :
    sampU n (colOf ω) i.val c.val = FLOW.toLE (colSet ω i c) := by
  unfold sampU FLOW.toLE
  rw [range_filter_eq]
  congr 1
  apply List.filter_congr
  intro x _
  rw [colOf, getD_ofFn _ _ _ i.isLt, getD_ofFn _ _ _ x.isLt]
  simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
theorem sampSeeds_seedOf {L h m : ℕ} (Lφ B S : ℕ) (s : Fin L → Fin h → (Fin m → Fin 2)) (i : Fin L)
    (c : Fin h) : sampSeeds Lφ B S (seedOf s) i.val c.val = AGM.cutSeeds Lφ B S (bitsOf (s i c)) := by
  unfold sampSeeds seedOf
  rw [getD_ofFn _ _ _ i.isLt, getD_ofFn _ _ _ c.isLt]
theorem cGraph_flatMap_adj {n : ℕ} {β : Type*} (l : List β) (f : β → List (ℕ × ℕ)) (a b : Fin n) :
    (cGraph n (l.flatMap f)).Adj a b ↔ ∃ x ∈ l, (cGraph n (f x)).Adj a b := by
  show adjB _ _ _ = true ↔ ∃ x ∈ l, adjB _ _ _ = true
  simp only [adjB_iff, List.mem_flatMap]
  constructor
  · rintro ⟨hne, ⟨x, hx, h⟩ | ⟨x, hx, h⟩⟩
    · exact ⟨x, hx, hne, Or.inl h⟩
    · exact ⟨x, hx, hne, Or.inr h⟩
  · rintro ⟨x, hx, hne, h | h⟩
    · exact ⟨hne, Or.inl ⟨x, hx, h⟩⟩
    · exact ⟨hne, Or.inr ⟨x, hx, h⟩⟩
def decF (p n l Lφ B S : ℕ) {m : ℕ} (W : ℕ → ℕ → ZMod p) (s : Fin m → Fin 2) (R : Finset (Fin n)) :
    SimpleGraph (Fin n) :=
  cGraph n (AGM.forestDecode p n l Lφ B (FLOW.toLE R) (AGM.cutSeeds Lφ B S (bitsOf s))
    ((FLOW.toLE R).map (AGM.vertexRegs p n l Lφ B (FLOW.toLE R) W (AGM.cutSeeds Lφ B S (bitsOf s)))))
theorem cGraph_k2Cert {L n h m : ℕ} (p l Lφ B S : ℕ) (W : ℕ → ℕ → ZMod p)
    (ω : Fin L → Fin n → Fin h) (s : Fin L → Fin h → (Fin m → Fin 2)) :
    cGraph n (k2Cert p n l Lφ B S L h (colOf ω) (seedOf s)
        (k2Regs p n l Lφ B S L h (colOf ω) (seedOf s) W)) =
      certG (fun i c R => decF p n l Lφ B S W (s i c) R) ω := by
  ext a b
  unfold k2Cert certG
  rw [cGraph_flatMap_adj, SimpleGraph.iSup_adj]
  constructor
  · rintro ⟨i, hi, hab⟩
    rw [cGraph_flatMap_adj] at hab
    obtain ⟨c, hc, hab⟩ := hab
    rw [List.mem_range] at hi hc
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [SimpleGraph.iSup_adj]
    refine ⟨⟨c, hc⟩, ?_⟩
    unfold k2Regs at hab
    rw [getD_map_range _ _ _ _ hi, getD_map_range _ _ _ _ hc] at hab
    have e1 := sampU_colOf ω ⟨i, hi⟩ ⟨c, hc⟩
    have e2 := sampSeeds_seedOf Lφ B S s ⟨i, hi⟩ ⟨c, hc⟩
    simp only at e1 e2
    rw [e1, e2] at hab
    exact hab
  · rintro ⟨i, hab⟩
    rw [SimpleGraph.iSup_adj] at hab
    obtain ⟨c, hab⟩ := hab
    refine ⟨i.val, List.mem_range.2 i.isLt, ?_⟩
    rw [cGraph_flatMap_adj]
    refine ⟨c.val, List.mem_range.2 c.isLt, ?_⟩
    unfold k2Regs
    rw [getD_map_range _ _ _ _ i.isLt, getD_map_range _ _ _ _ c.isLt, sampU_colOf ω i c,
      sampSeeds_seedOf Lφ B S s i c]
    exact hab
theorem primeGood_of_goodPrime {n p : ℕ} (E : Finset (Finset (Fin n))) (hp : p.Prime)
    (hg : FIN.GoodPrime n 0 E p) : PrimeGood p E := by
  intro a b hab hadj
  obtain ⟨-, e, he, ha, hb⟩ := hadj
  have hpos : 0 < codeg E a b := Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, ha, hb⟩⟩
  have := hg a b 0 le_rfl (by exact_mod_cast hpos.ne')
  have hNZ : NeZero p := ⟨hp.ne_zero⟩
  intro h0
  apply this
  rw [ZMod.natCast_eq_zero_iff] at h0
  simp only [CharP.cast_eq_zero, sub_zero]
  exact_mod_cast h0
theorem prime_term {n : ℕ} (E : Finset (Finset (Fin n))) (P0 : ℕ) :
    coinProb (fun q : FIN.PCoin (FIN.finP P0 n 0) =>
      ¬ PrimeGood (FIN.finPrime (FIN.finP P0 n 0) q) E) ≤ 1 / 64 := by
  have h := FIN.goodPrime_prob E P0 0
  refine le_trans (coinProb_mono ?_) h
  intro q hq h
  exact hq (primeGood_of_goodPrime E (FIN.finPrime_spec P0 n 0 q).1 h)
theorem not_forest_of_not_spanOK {n p : ℕ} (E : Finset (Finset (Fin n))) (hg : PrimeGood p E)
    (R : Finset (Fin n)) (F : List (ℕ × ℕ)) (h : ¬ SpanOK (twoSection E) R (cGraph n F)) :
    ¬ AGM.IsSpanningForest (AGM.sAdj (FLOW.toLE R) (wMod p E)) (FLOW.toLE R) F :=
  fun hF => h (spanOK_of_forest E hg R F hF)
theorem forest_term {n : ℕ} (E : Finset (Finset (Fin n))) (P p B : ℕ) (hnP : n * n ≤ P)
    (hp : p.Prime) (hPp : P ≤ p) (hp4 : p < 4 * P) (hg : PrimeGood p E)
    (R : Finset (Fin n)) :
    coinProb (fun s : Fin (AGM.agmL n * (B * AGM.seedLen (AGM.agmLevel n)
        (AGM.agmBz (4 * P)))) → Fin 2 =>
      ¬ SpanOK (twoSection E) R (decF p n (AGM.agmLevel n) (AGM.agmL n) B
        (AGM.seedLen (AGM.agmLevel n) (AGM.agmBz (4 * P)))
        (wMod p E) s R)) ≤
      AGM.agmL n * (n * ((13 / 16 : ℝ) ^ B + B * ((GF.d (AGM.agmLevel n) + 1) *
        (2 * (n * n : ℕ) / (P : ℝ))))) := by
  have : Fact p.Prime := ⟨hp⟩
  set U := FLOW.toLE R
  have hU : U.Nodup := toLE_nodup R
  have hUn : ∀ u ∈ U, u < n := fun u hu => ((mem_toLE_iff R u).1 hu).1
  have hlen : U.length ≤ n := AGM.length_le_of_nodup_lt hU hUn
  have hz : p ≤ 2 ^ AGM.agmBz (4 * P) :=
    hp4.le.trans (AGM.le_two_pow_agmBz (4 * P))
  have key := AGM.forest_bad_le_flat n (AGM.agmLevel n) (AGM.agmL n) B (AGM.agmBz (4 * P)) U hU hUn
    (wMod p E) (by omega) (AGM.four_nn_le_agmLevel n) hz (hlen.trans_lt (AGM.lt_two_pow_agmL n))
  refine le_trans (coinProb_mono (fun s hs => not_forest_of_not_spanOK E hg R _ hs)) (le_trans key ?_)
  rcases Nat.eq_zero_or_pos P with hP0 | hPpos'
  · subst hP0; omega
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hPpos'
  have hPp' : (P : ℝ) ≤ p := by exact_mod_cast hPp
  have h1 : (2 * (n * n : ℕ) / (p : ℝ)) ≤ 2 * (n * n : ℕ) / (P : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hPpos hPp'
  have h2 : (U.length : ℝ) ≤ n := by exact_mod_cast hlen
  gcongr
noncomputable def k2rho (n B P : ℕ) : ℝ :=
  AGM.agmL n * (n * ((13 / 16 : ℝ) ^ B + B * ((GF.d (AGM.agmLevel n) + 1) * (2 * (n * n : ℕ) / (P : ℝ)))))
theorem k2rho_nonneg (n B P : ℕ) : 0 ≤ k2rho n B P := by unfold k2rho; positivity
def k2CertOf {n L h : ℕ} {ΩP : Type*} (pr : ΩP → ℕ) (E : Finset (Finset (Fin n))) (B P : ℕ)
    (x : CertΩ n L h ΩP (Fin (k2m n B P) → Fin 2)) : List (ℕ × ℕ) :=
  k2Cert (pr x.2.1) n (AGM.agmLevel n) (AGM.agmL n) B (k2S n P) L h (colOf x.1) (seedOf x.2.2)
    (k2Regs (pr x.2.1) n (AGM.agmLevel n) (AGM.agmL n) B (k2S n P) L h (colOf x.1) (seedOf x.2.2)
      (wMod (pr x.2.1) E))
theorem asBound {n : ℕ} (h Z : ℕ) (hh : 2 ≤ h) (hZ : 1 ≤ Z) (hnZ : n ≤ Z) (G : SimpleGraph (Fin n)) :
    ASBound (AS.asL h Z) h G (1 / (Z : ℝ)) :=
  fun forest hsub hconn => AS.as_cert n h Z hh hZ hnZ G forest hsub hconn
theorem k2cert_prob_gen {n : ℕ} (h Z : ℕ) (hh : 2 ≤ h) (hZ : 1 ≤ Z) (hnZ : n ≤ Z)
    (E : Finset (Finset (Fin n))) {ΩP : Type*} [Fintype ΩP] (pr : ΩP → ℕ) (P B : ℕ)
    (hnP : n * n ≤ P) (hpr : ∀ q, (pr q).Prime ∧ P ≤ pr q ∧ pr q < 4 * P) (ε1 : ℝ)
    (hP : coinProb (fun q => ¬ PrimeGood (pr q) E) ≤ ε1) :
    coinProb (fun x : CertΩ n (AS.asL h Z) h ΩP (Fin (k2m n B P) → Fin 2) =>
      ¬ (cGraph n (k2CertOf pr E B P x) ≤ twoSection E ∧
        SepGood (twoSection E) (cGraph n (k2CertOf pr E B P x)) h)) ≤
      ε1 + (AS.asL h Z * h : ℝ) * k2rho n B P + 1 / (Z : ℝ) := by
  have hcongr := coinProb_congr (Ω := CertΩ n (AS.asL h Z) h ΩP (Fin (k2m n B P) → Fin 2))
    (A := fun x => ¬ (cGraph n (k2CertOf pr E B P x) ≤ twoSection E ∧
        SepGood (twoSection E) (cGraph n (k2CertOf pr E B P x)) h))
    (B := fun x => ¬ (certG (fun i c R => decF (pr x.2.1) n (AGM.agmLevel n) (AGM.agmL n) B (k2S n P)
          (wMod (pr x.2.1) E) (x.2.2 i c) R) x.1 ≤ twoSection E ∧
        SepGood (twoSection E) (certG (fun i c R => decF (pr x.2.1) n (AGM.agmLevel n) (AGM.agmL n) B
          (k2S n P) (wMod (pr x.2.1) E) (x.2.2 i c) R) x.1) h))
    (fun x => by unfold k2CertOf; rw [cGraph_k2Cert])
  rw [hcongr]
  exact cert_glue (twoSection E) (fun q => PrimeGood (pr q) E)
    (fun q s R => decF (pr q) n (AGM.agmLevel n) (AGM.agmL n) B (k2S n P) (wMod (pr q) E) s R)
    ε1 (k2rho n B P) (1 / (Z : ℝ)) hP
    (fun q hq R => forest_term E P (pr q) B hnP (hpr q).1 (hpr q).2.1 (hpr q).2.2 hq R)
    (k2rho_nonneg n B P) (asBound h Z hh hZ hnZ (twoSection E))
end HypRecov.K2

end
section
namespace HypRecov.K2
open Finset PunctSketch HypRecov.PR
theorem k2h_spec (r : ℕ) (hr : 1 ≤ r) : 2 ≤ k2h r ∧ r < k2h r := by
  unfold k2h
  have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (r + 1)
  refine ⟨?_, by omega⟩
  have : 1 ≤ Nat.clog 2 (r + 1) := Nat.clog_pos (by norm_num) (by omega)
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ Nat.clog 2 (r + 1) := Nat.pow_le_pow_right (by norm_num) this
theorem arith_geom (M : ℕ) : (M : ℝ) * (13 / 16 : ℝ) ^ (4 * (Nat.log 2 M + 9)) ≤ 1 / 256 := by
  set j := Nat.log 2 M + 9
  have hM : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hMR : (M : ℝ) * 256 ≤ 2 ^ j := by
    have : M * 256 ≤ 2 ^ j := by
      have e : 2 ^ j = 2 ^ (Nat.log 2 M + 1) * 256 := by
        rw [show j = (Nat.log 2 M + 1) + 8 by omega, pow_add]; norm_num
      rw [e]; exact Nat.mul_le_mul_right _ hM.le
    exact_mod_cast this
  have h4 : (13 / 16 : ℝ) ^ (4 * j) ≤ (1 / 2) ^ j := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  calc (M : ℝ) * (13 / 16 : ℝ) ^ (4 * j) ≤ M * (1 / 2) ^ j :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = M / 2 ^ j := by rw [one_div_pow, mul_one_div]
    _ ≤ 1 / 256 := by
        rw [div_le_iff₀ h2]; linarith
theorem arith_ratio (M B D N P : ℕ) (hP : 512 * M * B * D * N < P) :
    (M : ℝ) * (B * (D * (2 * N / (P : ℝ)))) ≤ 1 / 256 := by
  have hPpos : (0 : ℝ) < P := by
    have : 0 < P := lt_of_le_of_lt (Nat.zero_le _) hP
    exact_mod_cast this
  have hPR : (512 : ℝ) * M * B * D * N ≤ P := by exact_mod_cast hP.le
  have e : (M : ℝ) * (B * (D * (2 * N / (P : ℝ)))) = 2 * (M * B * D * N) / P := by ring
  rw [e, div_le_iff₀ hPpos]
  linarith
theorem k2_total_le (n r : ℕ) :
    (1 / 64 : ℝ) + (k2L n r * k2h r : ℝ) * k2rho n (k2B n r) (k2P n r) + 1 / (k2Z n : ℝ) ≤ 1 / 32 := by
  have hP0 : k2P0 n r < k2P n r := (FIN.finE_bound (k2P0 n r) n 0).2.1
  have hZ : (1 : ℝ) / (k2Z n : ℝ) ≤ 1 / 128 := by
    unfold k2Z
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 := arith_geom (k2M n r)
  have h2 := arith_ratio (k2M n r) (k2B n r) (GF.d (AGM.agmLevel n) + 1) (n * n) (k2P n r)
    (by unfold k2P0 at hP0; omega)
  have e : (k2L n r * k2h r : ℝ) * k2rho n (k2B n r) (k2P n r) =
      (k2M n r : ℝ) * (13 / 16 : ℝ) ^ (k2B n r) +
        (k2M n r : ℝ) * (k2B n r * ((GF.d (AGM.agmLevel n) + 1 : ℕ) * (2 * (n * n : ℕ) / (k2P n r : ℝ)))) := by
    unfold k2rho k2M; push_cast; ring
  have h1' : (k2M n r : ℝ) * (13 / 16 : ℝ) ^ (k2B n r) ≤ 1 / 256 := h1
  rw [e]
  linarith
theorem k2cert_prob (n r : ℕ) (hr : 1 ≤ r) (E : Finset (Finset (Fin n))) :
    coinProb (fun x : CertΩ n (k2L n r) (k2h r) (FIN.PCoin (k2P n r))
        (Fin (k2m n (k2B n r) (k2P n r)) → Fin 2) =>
      ¬ (cGraph n (k2CertOf (FIN.finPrime (k2P n r)) E (k2B n r) (k2P n r) x) ≤ twoSection E ∧
        SepGood (twoSection E)
          (cGraph n (k2CertOf (FIN.finPrime (k2P n r)) E (k2B n r) (k2P n r) x)) (k2h r))) ≤ 1 / 32 := by
  obtain ⟨hh, -⟩ := k2h_spec r hr
  have hP0 : k2P0 n r < k2P n r := (FIN.finE_bound (k2P0 n r) n 0).2.1
  have hnP : n * n ≤ k2P n r := by unfold k2P0 at hP0; omega
  have key := k2cert_prob_gen (k2h r) (k2Z n) hh (by unfold k2Z; omega) (by unfold k2Z; omega) E
    (FIN.finPrime (k2P n r)) (k2P n r) (k2B n r) hnP (fun q => FIN.finPrime_spec (k2P0 n r) n 0 q)
    (1 / 64) (prime_term E (k2P0 n r))
  exact key.trans (k2_total_le n r)
end HypRecov.K2

end
section
namespace HypRecov.K2
open Finset PunctSketch HypRecov.PR
theorem toFS_toLE {n : ℕ} (e : Finset (Fin n)) : ALG.toFS n (FLOW.toLE e) = e := by
  ext x
  simp only [ALG.toFS, Finset.mem_filter, Finset.mem_univ, true_and, FLOW.mem_toLE]
  exact ⟨fun ⟨a, ha, h⟩ => Fin.ext h ▸ ha, fun h => ⟨x, h, rfl⟩⟩
theorem canon_eq_toLE {n : ℕ} (e : Finset (Fin n)) : ALG.canon e = FLOW.toLE e := by
  unfold ALG.canon FLOW.toLE
  rw [range_filter_eq]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [decide_eq_decide]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.isLt, h⟩⟩
theorem goodD_canonBr {n : ℕ} (E : Finset (Finset (Fin n))) : FIN.GoodD E (canonBr E) := by
  refine ⟨fun l hl => ?_, (canonBr_spec E).2.imp (fun h => ne_of_lt h)⟩
  obtain ⟨e, he, rfl⟩ := ((canonBr_spec E).1 l).1 hl
  rw [toFS_toLE, canon_eq_toLE]
  exact ⟨crisp_two_subset E he, rfl⟩
theorem crisp_sub_toFam {n : ℕ} (E : Finset (Finset (Fin n))) :
    crisp E 2 ⊆ ALG.toFam n (canonBr E) := by
  intro e he
  simp only [ALG.toFam, List.mem_toFinset, List.mem_map]
  exact ⟨FLOW.toLE e, ((canonBr_spec E).1 _).2 ⟨e, he, rfl⟩, toFS_toLE e⟩
theorem canonBr_length {n : ℕ} (E : Finset (Finset (Fin n))) : (canonBr E).length ≤ n - 1 := by
  rw [canonBr, List.length_insertionSort, List.length_map, Finset.length_toList]
  exact card_crisp_two_le E
theorem vertexRegs_congr {p : ℕ} (n l L B : ℕ) (U : List ℕ) (hU : ∀ u ∈ U, u < n)
    (W W' : ℕ → ℕ → ZMod p) (seeds : List (List (List Bool)))
    (h : ∀ u v, u < v → v < n → W u v = W' u v) (a : ℕ) :
    AGM.vertexRegs p n l L B U W seeds a = AGM.vertexRegs p n l L B U W' seeds a := by
  have hi : AGM.inc n U W a = AGM.inc n U W' a := by
    funext i; unfold AGM.inc
    split_ifs with h1 <;> try rfl
    all_goals (rw [h _ _ h1.1 (hU _ h1.2.2)])
  unfold AGM.vertexRegs; rw [hi]
theorem k2Regs_congr {p : ℕ} (n l Lφ B S L h : ℕ) (col : List (List ℕ))
    (seedBits : List (List (List Bool))) (W W' : ℕ → ℕ → ZMod p)
    (hW : ∀ u v, u < v → v < n → W u v = W' u v) :
    k2Regs p n l Lφ B S L h col seedBits W = k2Regs p n l Lφ B S L h col seedBits W' := by
  unfold k2Regs
  congr 1; funext i; congr 1; funext c
  congr 1; funext a
  refine vertexRegs_congr n l Lφ B _ (fun u hu => ?_) W W' _ hW a
  simp only [sampU, List.mem_filter, List.mem_range] at hu
  exact hu.1
abbrev K2CΩ (n r : ℕ) := CertΩ n (k2L n r) (k2h r) (FIN.PCoin (k2P n r)) (Fin (k2m n (k2B n r) (k2P n r)) → Fin 2)
abbrev K2FΩ (n r : ℕ) := FIN.PCoin (k2PF n r) × (Fin (k2m n (k2BF n) (k2PF n r)) → Fin 2)
abbrev K2Ω (n r : ℕ) := K2CΩ n r × K2FΩ n r
def k2OutP (n r : ℕ) (y : Finset (Fin n) → ℤ) (col : List (List ℕ)) (seedBits : List (List (List Bool)))
    (pK p0 : ℕ) (sdF : List (List (List Bool))) : List Bool :=
  k2Dec n r col seedBits pK
    (k2Regs pK n (AGM.agmLevel n) (AGM.agmL n) (k2B n r) (k2S n (k2P n r)) (k2L n r) (k2h r) col seedBits
      (FIN.pairW pK r 2 n y))
    p0 sdF (FIN.finRegsY p0 r 2 n (AGM.agmLevel n) (AGM.agmL n) (k2BF n) sdF y)
noncomputable def k2Out (n r : ℕ) (σ : List (Finset (Fin n) × ℤ)) (x : K2Ω n r) : List Bool :=
  k2OutP n r (net σ) (colOf x.1.1) (seedOf x.1.2.2) (FIN.finPrime (k2P n r) x.1.2.1)
    (FIN.finPrime (k2PF n r) x.2.1) (finSd n (k2BF n) (k2PF n r) x.2.2)
def k2CertGood {n : ℕ} (r : ℕ) (E : Finset (Finset (Fin n))) (x1 : K2CΩ n r) : Prop :=
  cGraph n (k2CertOf (FIN.finPrime (k2P n r)) E (k2B n r) (k2P n r) x1) ≤ twoSection E ∧
    SepGood (twoSection E) (cGraph n (k2CertOf (FIN.finPrime (k2P n r)) E (k2B n r) (k2P n r) x1)) (k2h r)
def finOKP {n : ℕ} (r : ℕ) (E : Finset (Finset (Fin n))) (y : Finset (Fin n) → ℤ) (p0 : ℕ)
    (sdF : List (List (List Bool))) : Prop :=
  FIN.finComp n (AGM.agmLevel n) (AGM.agmL n) (k2BF n) p0 sdF
    (FIN.finRegsY p0 r 2 n (AGM.agmLevel n) (AGM.agmL n) (k2BF n) sdF y) (canonBr E) =
    some (FIN.trueLabs n (E \ ALG.toFam n (canonBr E)))
def k2FinOK {n : ℕ} (r : ℕ) (E : Finset (Finset (Fin n))) (σ : List (Finset (Fin n) × ℤ))
    (x2 : K2FΩ n r) : Prop :=
  finOKP r E (net σ) (FIN.finPrime (k2PF n r) x2.1) (finSd n (k2BF n) (k2PF n r) x2.2)
theorem codW_eq_wMod {n : ℕ} (p : ℕ) (E : Finset (Finset (Fin n))) : FIN.codW p E = wMod p E := rfl
theorem k2OutP_eq {n r : ℕ} (hr : 2 ≤ r) (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r)
    (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E 2 σ) (col : List (List ℕ))
    (seedBits : List (List (List Bool))) (pK p0 : ℕ) (sdF : List (List (List Bool)))
    (hp : pK.Prime) (hrp : r < pK)
    (h1 : cGraph n (k2Cert pK n (AGM.agmLevel n) (AGM.agmL n) (k2B n r) (k2S n (k2P n r)) (k2L n r)
        (k2h r) col seedBits (k2Regs pK n (AGM.agmLevel n) (AGM.agmL n) (k2B n r) (k2S n (k2P n r))
          (k2L n r) (k2h r) col seedBits (wMod pK E))) ≤ twoSection E ∧
      SepGood (twoSection E) (cGraph n (k2Cert pK n (AGM.agmLevel n) (AGM.agmL n) (k2B n r)
        (k2S n (k2P n r)) (k2L n r) (k2h r) col seedBits (k2Regs pK n (AGM.agmLevel n) (AGM.agmL n)
          (k2B n r) (k2S n (k2P n r)) (k2L n r) (k2h r) col seedBits (wMod pK E)))) (k2h r))
    (h2 : finOKP r E (net σ) p0 sdF) :
    k2OutP n r (net σ) col seedBits pK p0 sdF = FIN.canonOut E 2 := by
  obtain ⟨-, hrh⟩ := k2h_spec r (by omega)
  have hregs := k2Regs_congr (p := pK) n (AGM.agmLevel n) (AGM.agmL n)
    (k2B n r) (k2S n (k2P n r)) (k2L n r) (k2h r) col seedBits
    (FIN.pairW pK r 2 n (net σ)) (wMod pK E)
    (fun u v huv hv => FIN.pairW_valid hp hrp le_rfl hr E hE σ hσ u v huv hv)
  have hbr := bridges_eq_canonBr E hE (by omega) _ h1.1 hrh h1.2
  unfold k2OutP k2Dec
  simp only
  rw [hregs, hbr]
  unfold finOKP at h2
  rw [h2]
  exact FIN.finalOut_eq E 2 (canonBr E) (goodD_canonBr E) (crisp_sub_toFam E)
theorem k2Out_eq {n r : ℕ} (hr : 2 ≤ r) (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r)
    (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E 2 σ) (x : K2Ω n r)
    (h1 : k2CertGood r E x.1) (h2 : k2FinOK r E σ x.2) : k2Out n r σ x = FIN.canonOut E 2 := by
  obtain ⟨hp, hPp, -⟩ := FIN.finPrime_spec (k2P0 n r) n 0 x.1.2.1
  have hP0 : k2P0 n r < k2P n r := (FIN.finE_bound (k2P0 n r) n 0).2.1
  have hrp : r < FIN.finPrime (k2P n r) x.1.2.1 := by
    have : r ≤ k2P0 n r := by unfold k2P0; omega
    have : k2P n r ≤ FIN.finPrime (k2P n r) x.1.2.1 := hPp
    omega
  exact k2OutP_eq hr E hE σ hσ _ _ _ _ _ hp hrp h1 h2
noncomputable def k2eps2 (n r : ℕ) : ℝ :=
  AGM.agmL n * (n * ((13 / 16 : ℝ) ^ (k2BF n) + (k2BF n) * ((GF.d (AGM.agmLevel n) + 1) *
    (2 * (n * n : ℕ) / (k2PF n r : ℝ)))))
theorem k2eps2_le (n r : ℕ) : k2eps2 n r ≤ 1 / 128 := by
  have hP0 : k2P0F n r < k2PF n r := (FIN.finE_bound (k2P0F n r) n (n - 1)).2.1
  have h1 : (k2MF n : ℝ) * (13 / 16 : ℝ) ^ (k2BF n) ≤ 1 / 256 := arith_geom (k2MF n)
  have h2 := arith_ratio (k2MF n) (k2BF n) (GF.d (AGM.agmLevel n) + 1) (n * n) (k2PF n r)
    (by unfold k2P0F at hP0; omega)
  have e : k2eps2 n r = (k2MF n : ℝ) * (13 / 16 : ℝ) ^ (k2BF n) +
      (k2MF n : ℝ) * (k2BF n * ((GF.d (AGM.agmLevel n) + 1 : ℕ) * (2 * (n * n : ℕ) / (k2PF n r : ℝ)))) := by
    unfold k2eps2 k2MF; push_cast; ring
  rw [e]; linarith
theorem k2eps2_nonneg (n r : ℕ) : 0 ≤ k2eps2 n r := by unfold k2eps2; positivity
theorem fin_term {n r : ℕ} (hr : 2 ≤ r) (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r)
    (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E 2 σ) :
    coinProb (fun x2 : K2FΩ n r => ¬ k2FinOK r E σ x2) ≤ 1 / 64 + k2eps2 n r := by
  have hP0 : k2P0F n r < k2PF n r := (FIN.finE_bound (k2P0F n r) n (n - 1)).2.1
  have hnP : n * n ≤ k2PF n r := by unfold k2P0F at hP0; omega
  have hrP : r < k2P0F n r := by unfold k2P0F; omega
  have key := FIN.finComp_prob_concrete (Ω₂ := Fin (k2m n (k2BF n) (k2PF n r)) → Fin 2)
    (finSd n (k2BF n) (k2PF n r)) (r := r) (q := 2) (l := AGM.agmLevel n) (L := AGM.agmL n)
    (B := k2BF n) (P0 := k2P0F n r) (Fmax := n - 1) E hE le_rfl hr hrP σ hσ (canonBr E)
    (goodD_canonBr E) (canonBr_length E) (k2eps2 n r) (agmSpec_std n (k2BF n) (k2PF n r) hnP)
    (k2eps2_nonneg n r)
  refine le_trans (coinProb_mono ?_) key
  intro x2 hx
  exact hx
theorem k2Dec_prob {n r : ℕ} (hr : 2 ≤ r) (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r)
    (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E 2 σ) :
    coinProb (fun x : K2Ω n r => k2Out n r σ x ≠ FIN.canonOut E 2) ≤ 1 / 8 := by
  have hincl : ∀ x : K2Ω n r, k2Out n r σ x ≠ FIN.canonOut E 2 →
      ¬ k2CertGood r E x.1 ∨ ¬ k2FinOK r E σ x.2 := by
    intro x hx
    by_contra hc
    push Not at hc
    exact hx (k2Out_eq hr E hE σ hσ x hc.1 hc.2)
  have t1 : coinProb (fun x : K2Ω n r => ¬ k2CertGood r E x.1) ≤ 1 / 32 :=
    AGM.coinProb_prod_fiber_snd (Ω₁ := K2CΩ n r) (Ω₂ := K2FΩ n r) (fun a _ => ¬ k2CertGood r E a)
      (1 / 32) (by norm_num) (fun _ => k2cert_prob n r (by omega) E)
  have t2 : coinProb (fun x : K2Ω n r => ¬ k2FinOK r E σ x.2) ≤ 1 / 64 + k2eps2 n r :=
    AGM.coinProb_prod_fiber_fst (Ω₁ := K2CΩ n r) (Ω₂ := K2FΩ n r) (fun _ b => ¬ k2FinOK r E σ b)
      (1 / 64 + k2eps2 n r) (by have := k2eps2_nonneg n r; linarith)
      (fun _ => fin_term hr E hE σ hσ)
  have h3 := k2eps2_le n r
  calc coinProb (fun x : K2Ω n r => k2Out n r σ x ≠ FIN.canonOut E 2)
      ≤ coinProb (fun x : K2Ω n r => ¬ k2CertGood r E x.1 ∨ ¬ k2FinOK r E σ x.2) := coinProb_mono hincl
    _ ≤ coinProb (fun x : K2Ω n r => ¬ k2CertGood r E x.1) +
          coinProb (fun x : K2Ω n r => ¬ k2FinOK r E σ x.2) := coinProb_or_le _ _
    _ ≤ 1 / 32 + (1 / 64 + k2eps2 n r) := add_le_add t1 t2
    _ ≤ 1 / 8 := by linarith
end HypRecov.K2

end


