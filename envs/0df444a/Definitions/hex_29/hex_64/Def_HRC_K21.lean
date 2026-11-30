-- Prove2me | Definitions.hex_29.hex_64.Def_HRC_K21
-- name    : HRC_K21
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:12:28.234216+00:00
-- url     : https://prove2.me/theorems/29646606-2161-4ab4-99ec-d329d6207c64
-- title:
--   Hypergraph recovery library, part K21 (the k = 2 branch)
-- statement:
--   Part `HRC_K21` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component K2 (the k = 2 branch).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The $k=2$ branch: the certificate as a union of per-sample forests, explicit parameters, bridge recovery from a separator-good certificate (Lemma D.2 and D.3), and the core decoder for $k=2$ with failure probability at most $1/8$.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.K2.CertGlue`: K2 deliverable 2 (generic part): certificate = union of per-sample forests
--
--   It builds on the parts `HRC_FLOW1`, `HRC_PR1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Appendix D (Theorem D.1, Lemmas D.2, D.3)

import Mathlib
import Definitions.hex_9c.hex_67.Def_HRC_FLOW1
import Definitions.hex_3f.hex_6a.Def_HRC_PR1

section
namespace HypRecov.K2
open Finset PunctSketch HypRecov.PR
def colSet {L n h : ℕ} (ω : Fin L → Fin n → Fin h) (i : Fin L) (c : Fin h) : Finset (Fin n) :=
  Finset.univ.filter (fun a => ω i a = c)
def certG {L n h : ℕ} (forest : Fin L → Fin h → Finset (Fin n) → SimpleGraph (Fin n))
    (ω : Fin L → Fin n → Fin h) : SimpleGraph (Fin n) :=
  ⨆ i, ⨆ c, forest i c (colSet ω i c)
def SpanOK {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (F : SimpleGraph (Fin n)) : Prop :=
  (∀ a b, F.Adj a b → G.Adj a b ∧ a ∈ R ∧ b ∈ R) ∧
    (∀ a b, G.Adj a b → a ∈ R → b ∈ R → F.Reachable a b)
def indG {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ a ∈ R ∧ b ∈ R
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩
theorem spanOK_indG {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) : SpanOK G R (indG G R) :=
  ⟨fun _ _ h => h, fun _ _ h ha hb => SimpleGraph.Adj.reachable (show (indG G R).Adj _ _ from ⟨h, ha, hb⟩)⟩
def ASBound {n : ℕ} (L h : ℕ) (G : SimpleGraph (Fin n)) (β : ℝ) : Prop :=
  ∀ forest : Fin L → Fin h → Finset (Fin n) → SimpleGraph (Fin n),
    (∀ i c R a b, (forest i c R).Adj a b → G.Adj a b ∧ a ∈ R ∧ b ∈ R) →
    (∀ i c R a b, G.Adj a b → a ∈ R → b ∈ R → (forest i c R).Reachable a b) →
    coinProb (fun ω : Fin L → Fin n → Fin h => ¬ SepGood G (certG forest ω) h) ≤ β
section Glue
variable {n L h : ℕ} {ΩP σ : Type*} [Fintype ΩP] [Fintype σ] [Nonempty σ]
abbrev CertΩ (n L h : ℕ) (ΩP σ : Type*) := (Fin L → Fin n → Fin h) × (ΩP × (Fin L → Fin h → σ))
theorem glue_prime (good : ΩP → Prop) (ε1 : ℝ) (hP : coinProb (fun q => ¬ good q) ≤ ε1) :
    coinProb (fun x : CertΩ n L h ΩP σ => ¬ good x.2.1) ≤ ε1 := by
  have hε1 : 0 ≤ ε1 := le_trans (coinProb_nonneg _) hP
  have := AGM.coinProb_prod_fiber_fst (Ω₁ := Fin L → Fin n → Fin h) (Ω₂ := ΩP × (Fin L → Fin h → σ))
    (fun _ y => ¬ good y.1) ε1 hε1
    (fun _ => (coinProb_fst (Ω₂ := Fin L → Fin h → σ) (fun q => ¬ good q)).trans_le hP)
  exact this
theorem glue_seed_one (G : SimpleGraph (Fin n)) (good : ΩP → Prop)
    (dec : ΩP → σ → Finset (Fin n) → SimpleGraph (Fin n)) (ρ : ℝ)
    (hF : ∀ q, good q → ∀ R, coinProb (fun s : σ => ¬ SpanOK G R (dec q s R)) ≤ ρ)
    (hρ : 0 ≤ ρ) (i : Fin L) (c : Fin h) :
    coinProb (fun x : CertΩ n L h ΩP σ => good x.2.1 ∧
      ¬ SpanOK G (colSet x.1 i c) (dec x.2.1 (x.2.2 i c) (colSet x.1 i c))) ≤ ρ := by
  have key : ∀ (ω : Fin L → Fin n → Fin h) (q : ΩP), coinProb (fun s : Fin L → Fin h → σ =>
      good q ∧ ¬ SpanOK G (colSet ω i c) (dec q (s i c) (colSet ω i c))) ≤ ρ := by
    intro ω q
    generalize colSet ω i c = R
    by_cases hq : good q
    · have e1 : coinProb (fun s : Fin L → Fin h → σ => good q ∧ ¬ SpanOK G R (dec q (s i c) R)) =
          coinProb (fun s : Fin L → Fin h → σ => ¬ SpanOK G R (dec q (s i c) R)) :=
        coinProb_congr (fun s => and_iff_right hq)
      have e2 := coinProb_pi_coord (ι := Fin L) (Ω₀ := Fin h → σ) i
        (fun t => ¬ SpanOK G R (dec q (t c) R))
      have e3 := coinProb_pi_coord (ι := Fin h) (Ω₀ := σ) c (fun u => ¬ SpanOK G R (dec q u R))
      rw [e1]
      exact (e2.trans e3).trans_le (hF q hq R)
    · have e1 : coinProb (fun s : Fin L → Fin h → σ => good q ∧ ¬ SpanOK G R (dec q (s i c) R)) =
          coinProb (fun _ : Fin L → Fin h → σ => False) :=
        coinProb_congr (fun s => iff_false_intro (fun hh => hq hh.1))
      rw [e1, coinProb_false]; exact hρ
  have h2 : ∀ ω : Fin L → Fin n → Fin h, coinProb (fun y : ΩP × (Fin L → Fin h → σ) =>
      good y.1 ∧ ¬ SpanOK G (colSet ω i c) (dec y.1 (y.2 i c) (colSet ω i c))) ≤ ρ := fun ω =>
    AGM.coinProb_prod_fiber_fst (Ω₁ := ΩP) (Ω₂ := Fin L → Fin h → σ)
      (fun q s => good q ∧ ¬ SpanOK G (colSet ω i c) (dec q (s i c) (colSet ω i c))) ρ hρ (key ω)
  exact AGM.coinProb_prod_fiber_fst (Ω₁ := Fin L → Fin n → Fin h) (Ω₂ := ΩP × (Fin L → Fin h → σ))
    (fun ω y => good y.1 ∧ ¬ SpanOK G (colSet ω i c) (dec y.1 (y.2 i c) (colSet ω i c))) ρ hρ h2
theorem glue_seed (G : SimpleGraph (Fin n)) (good : ΩP → Prop)
    (dec : ΩP → σ → Finset (Fin n) → SimpleGraph (Fin n)) (ρ : ℝ)
    (hF : ∀ q, good q → ∀ R, coinProb (fun s : σ => ¬ SpanOK G R (dec q s R)) ≤ ρ)
    (hρ : 0 ≤ ρ) :
    coinProb (fun x : CertΩ n L h ΩP σ => ∃ i c, good x.2.1 ∧
      ¬ SpanOK G (colSet x.1 i c) (dec x.2.1 (x.2.2 i c) (colSet x.1 i c))) ≤ (L * h : ℝ) * ρ := by
  refine le_trans (coinProb_exists_le _) ?_
  calc ∑ i : Fin L, coinProb (fun x : CertΩ n L h ΩP σ =>
          ∃ c, good x.2.1 ∧ ¬ SpanOK G (colSet x.1 i c) (dec x.2.1 (x.2.2 i c) (colSet x.1 i c)))
      ≤ ∑ _i : Fin L, (h : ℝ) * ρ := by
        refine Finset.sum_le_sum (fun i _ => le_trans (coinProb_exists_le _) ?_)
        calc ∑ c : Fin h, _ ≤ ∑ _c : Fin h, ρ :=
              Finset.sum_le_sum (fun c _ => glue_seed_one G good dec ρ hF hρ i c)
          _ = (h : ℝ) * ρ := by simp
    _ = (L * h : ℝ) * ρ := by simp; ring
noncomputable def repRule (G : SimpleGraph (Fin n)) (dec : ΩP → σ → Finset (Fin n) → SimpleGraph (Fin n))
    (q : ΩP) (s : Fin L → Fin h → σ) (i : Fin L) (c : Fin h) (R : Finset (Fin n)) : SimpleGraph (Fin n) :=
  open Classical in if SpanOK G R (dec q (s i c) R) then dec q (s i c) R else indG G R
omit [Fintype ΩP] [Fintype σ] [Nonempty σ] in
theorem repRule_ok (G : SimpleGraph (Fin n)) (dec : ΩP → σ → Finset (Fin n) → SimpleGraph (Fin n))
    (q : ΩP) (s : Fin L → Fin h → σ) (i : Fin L) (c : Fin h) (R : Finset (Fin n)) :
    SpanOK G R (repRule G dec q s i c R) := by
  unfold repRule
  split_ifs with hh
  · exact hh
  · exact spanOK_indG G R
omit [Nonempty σ] in
theorem glue_as (G : SimpleGraph (Fin n)) (dec : ΩP → σ → Finset (Fin n) → SimpleGraph (Fin n)) (β : ℝ)
    (hAS : ASBound L h G β) :
    coinProb (fun x : CertΩ n L h ΩP σ => ¬ SepGood G (certG (repRule G dec x.2.1 x.2.2) x.1) h) ≤ β := by
  have hβ : 0 ≤ β := le_trans (coinProb_nonneg _)
    (hAS (fun _ _ R => indG G R) (fun _ _ R => (spanOK_indG G R).1) (fun _ _ R => (spanOK_indG G R).2))
  exact AGM.coinProb_prod_fiber_snd (Ω₁ := Fin L → Fin n → Fin h) (Ω₂ := ΩP × (Fin L → Fin h → σ))
    (fun ω y => ¬ SepGood G (certG (repRule G dec y.1 y.2) ω) h) β hβ
    (fun y => by
      have h1 : ∀ i c R a b, (repRule G dec y.1 y.2 i c R).Adj a b → G.Adj a b ∧ a ∈ R ∧ b ∈ R := by
        intro i c R; exact (repRule_ok G dec y.1 y.2 i c R).1
      have h2 : ∀ i c R a b, G.Adj a b → a ∈ R → b ∈ R → (repRule G dec y.1 y.2 i c R).Reachable a b := by
        intro i c R; exact (repRule_ok G dec y.1 y.2 i c R).2
      exact hAS _ h1 h2)
omit [Fintype ΩP] [Fintype σ] [Nonempty σ] in
theorem glue_incl (G : SimpleGraph (Fin n)) (good : ΩP → Prop)
    (dec : ΩP → σ → Finset (Fin n) → SimpleGraph (Fin n)) (x : CertΩ n L h ΩP σ)
    (hx : ¬ (certG (fun i c R => dec x.2.1 (x.2.2 i c) R) x.1 ≤ G ∧
        SepGood G (certG (fun i c R => dec x.2.1 (x.2.2 i c) R) x.1) h)) :
    (¬ good x.2.1 ∨ (∃ i c, good x.2.1 ∧
          ¬ SpanOK G (colSet x.1 i c) (dec x.2.1 (x.2.2 i c) (colSet x.1 i c)))) ∨
        ¬ SepGood G (certG (repRule G dec x.2.1 x.2.2) x.1) h := by
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_not] at hcon
  obtain ⟨⟨hg, hall⟩, hsep⟩ := hcon
  have hall' := fun i c => hall i c hg
  have heq : certG (fun i c R => dec x.2.1 (x.2.2 i c) R) x.1 = certG (repRule G dec x.2.1 x.2.2) x.1 := by
    unfold certG
    refine iSup_congr (fun i => iSup_congr (fun c => ?_))
    unfold repRule
    rw [if_pos (hall' i c)]
  apply hx
  refine ⟨?_, heq ▸ hsep⟩
  intro a b hab
  unfold certG at hab
  rw [SimpleGraph.iSup_adj] at hab
  obtain ⟨i, hab⟩ := hab
  rw [SimpleGraph.iSup_adj] at hab
  obtain ⟨c, hab⟩ := hab
  exact ((hall' i c).1 a b hab).1
theorem cert_glue (G : SimpleGraph (Fin n)) (good : ΩP → Prop)
    (dec : ΩP → σ → Finset (Fin n) → SimpleGraph (Fin n)) (ε1 ρ β : ℝ)
    (hP : coinProb (fun q => ¬ good q) ≤ ε1)
    (hF : ∀ q, good q → ∀ R, coinProb (fun s : σ => ¬ SpanOK G R (dec q s R)) ≤ ρ)
    (hρ : 0 ≤ ρ) (hAS : ASBound L h G β) :
    coinProb (fun x : CertΩ n L h ΩP σ =>
      ¬ (certG (fun i c R => dec x.2.1 (x.2.2 i c) R) x.1 ≤ G ∧
        SepGood G (certG (fun i c R => dec x.2.1 (x.2.2 i c) R) x.1) h)) ≤
      ε1 + (L * h : ℝ) * ρ + β := by
  refine le_trans (coinProb_mono (glue_incl G good dec)) (le_trans (coinProb_or_le _ _) ?_)
  exact add_le_add (le_trans (coinProb_or_le _ _)
    (add_le_add (glue_prime good ε1 hP) (glue_seed G good dec ρ hF hρ))) (glue_as G dec β hAS)
end Glue
end HypRecov.K2

end


