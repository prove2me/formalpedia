-- Prove2me | Definitions.hex_a2.hex_a4.Def_ThreeSumFull02fix
-- name    : ThreeSumFull02fix
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:18:53.860784+00:00
-- url     : https://prove2.me/theorems/a2a49e07-ce1b-5871-9c8b-6d0337c7f302
-- title:
--   ThreeSumFull02fix
-- statement:
--   ThreeSumFull02fix: chunk_02 with ONLY L1 import changed Def_ThreeSumFull_01 -> Def_ThreeSumFull01fix (gate verified L1 myself); predecessor ThreeSumFull01fix 79b3817c PUBLISHED theorem b335db3e-87e7-54b3-8fac-d98b365a49a8 (confirmed run108); chunk_02fix.json sha/bytes match, build exit0 wall187s, bans []; stripped name ThreeSumFull02fix. 03fix/04fix/05fix held in sequence.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/threesum/fullclosure/chunk_02fix.lean (gate run109).

import Definitions.hex_b3.hex_35.Def_ThreeSumFull01fix
import Mathlib
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Bool.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.List.MinMax
import Mathlib.Algebra.Order.Ring.Pow
import Aesop
import Mathlib.Data.List.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LayerCounts (from Submission/Submission/ThreeSum/LayerCounts.lean) -/

/-!
# Exact counts for the local subset graph

These are counts of the executable finite sets used by the graph, rather
than abstract numerical cardinality hypotheses.  An edge is an ordered
pair of disjoint `h`-subsets of `Fin L`.
-/

namespace ThreeSum.LayerCounts

open Finset

def vertices (L h : ℕ) : Finset (Finset (Fin L)) :=
  Finset.univ.powersetCard h

def edgeSet (L h : ℕ) : Finset (Finset (Fin L) × Finset (Fin L)) :=
  (vertices L h ×ˢ vertices L h).filter (fun p => Disjoint p.1 p.2)

@[simp] theorem mem_vertices {L h : ℕ} {S : Finset (Fin L)} :
    S ∈ vertices L h ↔ S.card = h := by
  simp [vertices]

theorem vertices_card (L h : ℕ) : (vertices L h).card = L.choose h := by
  simp [vertices, card_powersetCard]

@[simp] theorem mem_edgeSet {L h : ℕ} {p : Finset (Fin L) × Finset (Fin L)} :
    p ∈ edgeSet L h ↔ p.1.card = h ∧ p.2.card = h ∧ Disjoint p.1 p.2 := by
  simp [edgeSet, and_assoc]

theorem leftFiber_card {L h : ℕ} (S : Finset (Fin L)) (hS : S.card = h) :
    ((edgeSet L h).filter (fun p => p.1 = S)).card = (L - h).choose h := by
  have hc : ((univ : Finset (Fin L)) \ S).card = L - h := by
    rw [card_sdiff_of_subset (subset_univ S)]
    simp [hS]
  rw [← hc, ← card_powersetCard]
  apply card_bij (fun p _ => p.2)
  · intro p hp
    rcases mem_filter.mp hp with ⟨hp, hpS⟩
    rcases mem_edgeSet.mp hp with ⟨_, hp2, hd⟩
    apply mem_powersetCard.mpr
    refine ⟨?_, hp2⟩
    intro i hi
    apply mem_sdiff.mpr
    refine ⟨mem_univ i, ?_⟩
    intro his
    exact disjoint_left.mp hd (hpS ▸ his) hi
  · intro p hp q hq he
    apply Prod.ext
    · exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    · exact he
  · intro V hV
    rcases mem_powersetCard.mp hV with ⟨hsub, hcard⟩
    refine ⟨(S, V), ?_, rfl⟩
    apply mem_filter.mpr
    refine ⟨mem_edgeSet.mpr ⟨hS, hcard, ?_⟩, rfl⟩
    apply disjoint_left.mpr
    intro i his hiv
    exact (mem_sdiff.mp (hsub hiv)).2 his

theorem rightFiber_card {L h : ℕ} (V : Finset (Fin L)) (hV : V.card = h) :
    ((edgeSet L h).filter (fun p => p.2 = V)).card = (L - h).choose h := by
  rw [← leftFiber_card V hV]
  apply card_bij (fun p _ => p.swap)
  · intro p hp
    rcases mem_filter.mp hp with ⟨hp, hpV⟩
    rcases mem_edgeSet.mp hp with ⟨h1, h2, hd⟩
    exact mem_filter.mpr ⟨mem_edgeSet.mpr ⟨h2, h1, hd.symm⟩, hpV⟩
  · intro p hp q hq he
    exact Prod.swap_injective he
  · intro p hp
    rcases mem_filter.mp hp with ⟨hp, hpV⟩
    rcases mem_edgeSet.mp hp with ⟨h1, h2, hd⟩
    exact ⟨p.swap, mem_filter.mpr ⟨mem_edgeSet.mpr ⟨h2, h1, hd.symm⟩, hpV⟩,
      Prod.swap_swap p⟩

theorem unionFiber_card {L h : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = 2 * h) :
    ((edgeSet L h).filter (fun p => p.1 ∪ p.2 = Q)).card = (2 * h).choose h := by
  rw [← hQ, ← card_powersetCard]
  apply card_bij (fun p _ => p.1)
  · intro p hp
    rcases mem_filter.mp hp with ⟨hp, hpQ⟩
    exact mem_powersetCard.mpr ⟨hpQ ▸ subset_union_left, (mem_edgeSet.mp hp).1⟩
  · intro p hp q hq he
    rcases mem_filter.mp hp with ⟨hp, hpQ⟩
    rcases mem_filter.mp hq with ⟨hq, hqQ⟩
    have hpV : Q \ p.1 = p.2 := by
      rw [← hpQ]
      exact union_sdiff_cancel_left (mem_edgeSet.mp hp).2.2
    have hqV : Q \ q.1 = q.2 := by
      rw [← hqQ]
      exact union_sdiff_cancel_left (mem_edgeSet.mp hq).2.2
    exact Prod.ext he (by rw [← hpV, ← hqV, he])
  · intro S hS
    rcases mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    refine ⟨(S, Q \ S), ?_, rfl⟩
    apply mem_filter.mpr
    refine ⟨mem_edgeSet.mpr ⟨hcard, ?_, ?_⟩, union_sdiff_of_subset hsub⟩
    · rw [card_sdiff_of_subset hsub, hQ, hcard]
      omega
    · exact disjoint_sdiff_self_right

theorem vertex_degree_identity (L h : ℕ) :
    L.choose h * (L - h).choose h = L.choose (2 * h) * (2 * h).choose h := by
  simpa [show 2 * h - h = h by omega] using
    (Nat.choose_mul (n := L) (k := 2 * h) (s := h) (by omega)).symm

theorem edgeSet_card (L h : ℕ) :
    (edgeSet L h).card = L.choose (2 * h) * (2 * h).choose h := by
  calc
    (edgeSet L h).card =
        ∑ S ∈ vertices L h, ((edgeSet L h).filter (fun p => p.1 = S)).card := by
      apply card_eq_sum_card_fiberwise
      intro p hp
      exact mem_vertices.mpr (mem_edgeSet.mp hp).1
    _ = ∑ S ∈ vertices L h, (L - h).choose h := by
      apply sum_congr rfl
      intro S hS
      exact leftFiber_card S (mem_vertices.mp hS)
    _ = L.choose h * (L - h).choose h := by
      simp [vertices_card]
    _ = _ := vertex_degree_identity L h

end ThreeSum.LayerCounts
end

section
/-! unit: Submission.ThreeSum.LocalCoverBounds (from Submission/Submission/ThreeSum/LocalCoverBounds.lean) -/

/-!
# Finite numerical bounds for the local cover

The graph degree bound follows from exact finite cardinalities: the degree
is no larger than the number of vertices, while vertices times degree equal
outputs times representations per output.  This avoids any approximation
of factorials.  The prime-interval and normalized first-moment estimates
are stated explicitly in terms of the concrete binomial coefficients.
-/

namespace ThreeSum.LocalCoverBounds

open scoped BigOperators

def outputCount (L h : ℕ) : ℕ := L.choose (2 * h)
def vertexCount (L h : ℕ) : ℕ := L.choose h
def degree (L h : ℕ) : ℕ := (L - h).choose h
def groupSize (h : ℕ) : ℕ := (2 * h).choose h

/-- Choose one coordinate from each of `r` disjoint blocks of size `c`. This
is a direct finite injection giving an exact binomial lower bound. -/
theorem pow_le_choose_mul (c r : ℕ) : c ^ r ≤ (c * r).choose r := by
  let graph (f : Fin r → Fin c) : Finset (Fin r × Fin c) :=
    Finset.univ.image (fun i => (i, f i))
  have hgcard (f : Fin r → Fin c) : (graph f).card = r := by
    change (Finset.univ.image (fun i : Fin r => (i, f i))).card = r
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j he
      exact congrArg Prod.fst he
  have hginj : Function.Injective graph := by
    intro f g he
    funext i
    have hm : (i, f i) ∈ graph g := by
      rw [← he]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have hji : j = i := congrArg Prod.fst hj
    subst j
    exact (congrArg Prod.snd hj).symm
  have hcount : (Finset.univ : Finset (Fin r → Fin c)).card ≤
      ((Finset.univ : Finset (Fin r × Fin c)).powersetCard r).card := by
    apply Finset.card_le_card_of_injOn graph
    · intro f _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hgcard f⟩
    · intro f _ g _ he
      exact hginj he
  simpa [Finset.card_powersetCard, Nat.mul_comm] using hcount

theorem concrete_output_gt_pow {h : ℕ} (hh : 0 < h) :
    2 ^ (2 * h) < outputCount (512 * h) h := by
  have hlo : 256 ^ (2 * h) ≤ outputCount (512 * h) h := by
    simpa [outputCount, show 256 * (2 * h) = 512 * h by omega] using
      pow_le_choose_mul 256 (2 * h)
  exact ((Nat.pow_lt_pow_iff_left (by omega : 2 * h ≠ 0)).mpr (by decide)).trans_le hlo

theorem degree_le_vertices (L h : ℕ) : degree L h ≤ vertexCount L h :=
  Nat.choose_le_choose h (Nat.sub_le L h)

theorem vertices_mul_degree (L h : ℕ) :
    vertexCount L h * degree L h = outputCount L h * groupSize h :=
  LayerCounts.vertex_degree_identity L h

theorem groupSize_lt_pow {h : ℕ} (hh : 0 < h) : groupSize h < 2 ^ (2 * h) :=
  Nat.choose_lt_two_pow _ _ (by omega)

theorem groupSize_le_pow (h : ℕ) : groupSize h ≤ 2 ^ (2 * h) :=
  Nat.choose_le_two_pow _ _

theorem groupSize_lower (h : ℕ) :
    2 ^ (2 * h) ≤ (2 * h + 1) * groupSize h := by
  simpa only [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul,
    groupSize] using Nat.four_pow_le_two_mul_add_one_mul_central_binom h

/-- Exact strict version of the degree-square estimate needed to compare the
degree with the selected prime. -/
theorem degree_sq_lt_output_pow {L h : ℕ} (hh : 0 < h) (hL : 2 * h ≤ L) :
    degree L h ^ 2 < outputCount L h * 2 ^ (2 * h) := by
  have hM : 0 < outputCount L h := Nat.choose_pos hL
  calc
    degree L h ^ 2 = degree L h * degree L h := by rw [pow_two]
    _ ≤ vertexCount L h * degree L h :=
      Nat.mul_le_mul_right _ (degree_le_vertices L h)
    _ = outputCount L h * groupSize h := vertices_mul_degree L h
    _ < outputCount L h * 2 ^ (2 * h) :=
      Nat.mul_lt_mul_of_pos_left (groupSize_lt_pow hh) hM

theorem degree_lt_modulus {L h p : ℕ} (hh : 0 < h) (hL : 2 * h ≤ L)
    (hp : outputCount L h * 2 ^ (2 * h) ≤ p ^ 2) : degree L h < p := by
  have hs := (degree_sq_lt_output_pow hh hL).trans_le hp
  nlinarith

theorem groupSize_lt_modulus {L h p : ℕ}
    (hM : 2 ^ (2 * h) < outputCount L h)
    (hp : outputCount L h * 2 ^ (2 * h) ≤ p ^ 2) : groupSize h < p := by
  have hG := groupSize_le_pow h
  have hpow : 0 < (2 : ℕ) ^ (2 * h) := Nat.pow_pos (by decide)
  have hsq : groupSize h ^ 2 < outputCount L h * 2 ^ (2 * h) := by
    calc
      groupSize h ^ 2 ≤ (2 ^ (2 * h)) ^ 2 := Nat.pow_le_pow_left hG _
      _ = 2 ^ (2 * h) * 2 ^ (2 * h) := by rw [pow_two]
      _ < outputCount L h * 2 ^ (2 * h) := Nat.mul_lt_mul_of_pos_right hM hpow
  have hs := hsq.trans_le hp
  nlinarith

/-- The exact expectation of the actual edge count, once its hash moment
identity has been proved. -/
noncomputable def mean (L h p : ℕ) : ℝ :=
  (outputCount L h : ℝ) * groupSize h / (p : ℝ) ^ 2

theorem mean_positive {L h p : ℕ} (hL : 2 * h ≤ L) (hp : 0 < p) :
    0 < mean L h p := by
  have hM : 0 < outputCount L h := Nat.choose_pos hL
  have hG : 0 < groupSize h := Nat.choose_pos (by omega)
  unfold mean
  positivity

theorem mean_le_one {L h p : ℕ} (hp : 0 < p)
    (hlo : outputCount L h * 2 ^ (2 * h) ≤ p ^ 2) : mean L h p ≤ 1 := by
  have hG : (groupSize h : ℝ) ≤ 2 ^ (2 * h) := by exact_mod_cast groupSize_le_pow h
  have hlow : (outputCount L h : ℝ) * 2 ^ (2 * h) ≤ (p : ℝ) ^ 2 := by
    exact_mod_cast hlo
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [mean, div_le_one (by positivity)]
  exact (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)).trans hlow

/-- The factor 16 permits a prime above the rounded square-root threshold.
Together with the central-binomial estimate it gives the stated explicit
lower bound on the probability scale. -/
theorem mean_lower {L h p : ℕ} (hL : 2 * h ≤ L) (hp : 0 < p)
    (hup : p ^ 2 ≤ 16 * (outputCount L h * 2 ^ (2 * h))) :
    1 / (16 * (2 * (h : ℝ) + 1)) ≤ mean L h p := by
  have hM : (0 : ℝ) < outputCount L h := by exact_mod_cast Nat.choose_pos hL
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hG : (2 : ℝ) ^ (2 * h) ≤ (2 * (h : ℝ) + 1) * groupSize h := by
    exact_mod_cast groupSize_lower h
  have hupper : (p : ℝ) ^ 2 ≤ 16 * ((outputCount L h : ℝ) * 2 ^ (2 * h)) := by
    exact_mod_cast hup
  have hscale := mul_le_mul_of_nonneg_left hG (by positivity :
    (0 : ℝ) ≤ 16 * outputCount L h)
  rw [mean]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

/-! ## A deterministic selected prime -/

/-- For positive `N`, this is exactly the integer ceiling of `sqrt N`. -/
def rootCeiling (N : ℕ) : ℕ := Nat.sqrt (N - 1) + 1

theorem rootCeiling_pos (N : ℕ) : 0 < rootCeiling N := by
  unfold rootCeiling
  omega

theorem le_rootCeiling_sq (N : ℕ) : N ≤ rootCeiling N ^ 2 := by
  have hs := Nat.lt_succ_sqrt' (N - 1)
  simp only [Nat.succ_eq_add_one] at hs
  unfold rootCeiling
  omega

theorem rootCeiling_sq_le_four {N : ℕ} (hN : 0 < N) : rootCeiling N ^ 2 ≤ 4 * N := by
  have hmono := Nat.sqrt_le_sqrt (Nat.sub_le N 1)
  have hpos := Nat.sqrt_pos.mpr hN
  have hlo := Nat.sqrt_le' N
  have hroot : rootCeiling N ≤ 2 * Nat.sqrt N := by
    unfold rootCeiling
    omega
  have hsq := Nat.pow_le_pow_left hroot 2
  nlinarith

/-- The interval is finite and explicitly enumerated; primality is decidable. -/
def primeCandidates (N : ℕ) : Finset ℕ :=
  (Finset.range (2 * rootCeiling N + 1)).filter
    (fun p => Nat.Prime p ∧ rootCeiling N < p)

theorem mem_primeCandidates {N p : ℕ} :
    p ∈ primeCandidates N ↔ Nat.Prime p ∧ rootCeiling N < p ∧ p ≤ 2 * rootCeiling N := by
  simp only [primeCandidates, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hup, hp, hlo⟩
    exact ⟨hp, hlo, by omega⟩
  · rintro ⟨hp, hlo, hup⟩
    exact ⟨by omega, hp, hlo⟩

theorem primeCandidates_nonempty (N : ℕ) : (primeCandidates N).Nonempty := by
  obtain ⟨p, hp, hlo, hup⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (rootCeiling N) (rootCeiling_pos N).ne'
  exact ⟨p, mem_primeCandidates.mpr ⟨hp, hlo, hup⟩⟩

def selectedPrime (N : ℕ) : ℕ :=
  (primeCandidates N).min' (primeCandidates_nonempty N)

theorem selectedPrime_spec (N : ℕ) :
    Nat.Prime (selectedPrime N) ∧ rootCeiling N < selectedPrime N ∧
      selectedPrime N ≤ 2 * rootCeiling N :=
  mem_primeCandidates.mp (Finset.min'_mem _ _)

theorem selectedPrime_pos (N : ℕ) : 0 < selectedPrime N :=
  (selectedPrime_spec N).1.pos

theorem selectedPrime_sq_lower (N : ℕ) : N ≤ selectedPrime N ^ 2 := by
  exact (le_rootCeiling_sq N).trans
    (Nat.pow_le_pow_left (selectedPrime_spec N).2.1.le 2)

theorem selectedPrime_sq_upper {N : ℕ} (hN : 0 < N) :
    selectedPrime N ^ 2 ≤ 16 * N := by
  have hu := (selectedPrime_spec N).2.2
  have hsq := Nat.pow_le_pow_left hu 2
  have hr := rootCeiling_sq_le_four hN
  nlinarith

theorem selectedPrime_gt_two {N : ℕ} (hN : 1 < N) : 2 < selectedPrime N := by
  have hs : 0 < Nat.sqrt (N - 1) := Nat.sqrt_pos.mpr (by omega)
  have hlo := (selectedPrime_spec N).2.1
  unfold rootCeiling at hlo
  omega

theorem selectedPrime_odd {N : ℕ} (hN : 1 < N) : Odd (selectedPrime N) :=
  (selectedPrime_spec N).1.odd_of_ne_two (by have := selectedPrime_gt_two hN; omega)

/-- Enumeration of local prime candidates has a direct finite work domain. -/
theorem primeCandidates_card_bound (N : ℕ) :
    (primeCandidates N).card ≤ 2 * rootCeiling N + 1 := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-! ## Exact integer rounding of the separable bucket cap -/

/-- Integer ceiling of `4*(1+V/p)`, expressed using computable ceiling division. -/
def bucketCap (V p : ℕ) : ℕ := (4 * (p + V)) ⌈/⌉ p

theorem bucketCap_formula (V p : ℕ) :
    bucketCap V p = (4 * (p + V) + p - 1) / p := rfl

theorem bucketCap_le_iff {V p b : ℕ} (hp : 0 < p) :
    bucketCap V p ≤ b ↔ 4 * (p + V) ≤ b * p := by
  simpa only [bucketCap, Nat.mul_comm] using
    (ceilDiv_le_iff_le_mul (b := 4 * (p + V)) (c := b) hp)

theorem bucketCap_threshold {V p : ℕ} (hp : 0 < p) :
    4 * (p + V) ≤ bucketCap V p * p :=
  (bucketCap_le_iff hp).mp le_rfl

theorem bucketCap_mul_lt {V p : ℕ} (hp : 0 < p) :
    bucketCap V p * p < 4 * (p + V) + p := by
  rw [bucketCap_formula]
  have hdiv := Nat.div_mul_le_self (4 * (p + V) + p - 1) p
  omega

theorem bucketCap_real_bound {V p : ℕ} (hp : 0 < p) :
    (bucketCap V p : ℝ) < 5 + 4 * (V : ℝ) / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hb : (bucketCap V p : ℝ) * p < 4 * (p + (V : ℝ)) + p := by
    exact_mod_cast bucketCap_mul_lt (V := V) hp
  rw [show 5 + 4 * (V : ℝ) / p = (5 * p + 4 * V) / p by field_simp,
    lt_div_iff₀ hp0]
  nlinarith

/-! ## The actual local parameters at `L=512*h` -/

def localThreshold (h : ℕ) : ℕ := outputCount (512 * h) h * 2 ^ (2 * h)
def localPrime (h : ℕ) : ℕ := selectedPrime (localThreshold h)
def localBucketCap (h : ℕ) : ℕ := bucketCap (vertexCount (512 * h) h) (localPrime h)

theorem localThreshold_pos (h : ℕ) : 0 < localThreshold h :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos (by decide))

theorem localThreshold_gt_one {h : ℕ} (hh : 0 < h) : 1 < localThreshold h := by
  have hm := concrete_output_gt_pow hh
  have hpow : 0 < (2 : ℕ) ^ (2 * h) := Nat.pow_pos (by decide)
  unfold localThreshold
  nlinarith

theorem localPrime_prime (h : ℕ) : Nat.Prime (localPrime h) :=
  (selectedPrime_spec (localThreshold h)).1

theorem localPrime_pos (h : ℕ) : 0 < localPrime h := (localPrime_prime h).pos

theorem localPrime_odd {h : ℕ} (hh : 0 < h) : Odd (localPrime h) :=
  selectedPrime_odd (localThreshold_gt_one hh)

theorem localPrime_sq_lower (h : ℕ) :
    outputCount (512 * h) h * 2 ^ (2 * h) ≤ localPrime h ^ 2 :=
  selectedPrime_sq_lower (localThreshold h)

theorem localPrime_sq_upper (h : ℕ) :
    localPrime h ^ 2 ≤ 16 * (outputCount (512 * h) h * 2 ^ (2 * h)) :=
  selectedPrime_sq_upper (localThreshold_pos h)

theorem degree_lt_localPrime {h : ℕ} (hh : 0 < h) :
    degree (512 * h) h < localPrime h :=
  degree_lt_modulus hh (by omega) (localPrime_sq_lower h)

theorem groupSize_lt_localPrime {h : ℕ} (hh : 0 < h) : groupSize h < localPrime h :=
  groupSize_lt_modulus (concrete_output_gt_pow hh) (localPrime_sq_lower h)

theorem edgeCount_le_localPrime_sq (h : ℕ) :
    outputCount (512 * h) h * groupSize h ≤ localPrime h ^ 2 :=
  (Nat.mul_le_mul_left _ (groupSize_le_pow h)).trans (localPrime_sq_lower h)

theorem badCount_le_localPrime {h : ℕ} (hh : 0 < h) :
    2 * degree (512 * h) h + groupSize h ≤ 3 * localPrime h := by
  have hd := degree_lt_localPrime hh
  have hg := groupSize_lt_localPrime hh
  omega

theorem localMean_positive (h : ℕ) : 0 < mean (512 * h) h (localPrime h) :=
  mean_positive (by omega) (localPrime_pos h)

theorem localMean_le_one (h : ℕ) : mean (512 * h) h (localPrime h) ≤ 1 :=
  mean_le_one (localPrime_pos h) (localPrime_sq_lower h)

theorem localMean_lower (h : ℕ) :
    1 / (16 * (2 * (h : ℝ) + 1)) ≤ mean (512 * h) h (localPrime h) :=
  mean_lower (by omega) (localPrime_pos h) (localPrime_sq_upper h)

theorem localBucketCap_threshold (h : ℕ) :
    4 * (localPrime h + vertexCount (512 * h) h) ≤ localBucketCap h * localPrime h :=
  bucketCap_threshold (localPrime_pos h)

end ThreeSum.LocalCoverBounds
end

section
/-! unit: Submission.ThreeSum.Scales (from Submission/Submission/ThreeSum/Scales.lean) -/

/-!
# The actual integer block schedule

All four size parameters below are executable natural-number functions.
The finite bounds and limits concern these functions, including the even
rounding of the cube root and the divisibility constraints on the number
of blocks.  No asymptotic size premise is imposed on the schedule.
-/

namespace ThreeSum.Scales

open Filter Real
open scoped Topology

def inputBits (n : ℕ) : ℕ := Nat.log2 n

def microSize (m : ℕ) : ℕ := 2 * (Nat.nthRoot 3 m / 2)

def blockCount (m : ℕ) : ℕ := 20 * (m / (100 * microSize m))

def totalSize (m : ℕ) : ℕ := blockCount m * microSize m

def muZero (n : ℕ) : ℕ := microSize (inputBits n)

def mu (n : ℕ) : ℕ := totalSize (inputBits n)

def typedOutputs (n : ℕ) : ℕ :=
  ((256 * muZero n).choose (muZero n)) ^ blockCount (inputBits n)

def localSearch (C n : ℕ) : ℕ := 2 ^ (C * muZero n ^ 2)

def scheduleFactor (C n : ℕ) : ℕ :=
  (256 * muZero n + 1) ^ (C * blockCount (inputBits n))

/-- For integral `m`, `sqrt m + 1` is exactly `ceil(sqrt(m+1))`. -/
def windowExponent (m : ℕ) : ℕ := Nat.sqrt m + 1

def primeWindow (n : ℕ) : ℕ := 2 ^ windowExponent (inputBits n)

def primeDepth (R : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.log (4 * primeWindow n) (R n / 4)

def primeLoss (R : ℕ → ℕ) (n : ℕ) : ℕ :=
  32 * primeWindow n * 4 ^ primeDepth R n

def microHalf (m : ℕ) : ℕ := Nat.nthRoot 3 m / 2

def localRadix (n : ℕ) : ℕ := LocalCoverBounds.localPrime (microHalf (inputBits n))

def radix (n : ℕ) : ℕ := localRadix n ^ blockCount (inputBits n)

def divisorBudget (k n : ℕ) : ℕ := Nat.log (primeWindow n) (3 * n ^ k)

def scoreLoss (k n : ℕ) : ℕ :=
  (16 * (k + 2) * (inputBits n + 1)) ^ primeDepth radix n

def candidateCount (n : ℕ) : ℕ := (PrimeDensity.candidates (primeWindow n)).card

theorem microSize_even (m : ℕ) : 2 ∣ microSize m := by
  exact ⟨Nat.nthRoot 3 m / 2, rfl⟩

theorem blockCount_multiple_twenty (m : ℕ) : 20 ∣ blockCount m := by
  exact ⟨m / (100 * microSize m), rfl⟩

theorem microSize_rounding (m : ℕ) :
    microSize m ≤ Nat.nthRoot 3 m ∧ Nat.nthRoot 3 m < microSize m + 2 := by
  have h := Nat.mod_add_div (Nat.nthRoot 3 m) 2
  have hr := Nat.mod_lt (Nat.nthRoot 3 m) (by decide : 0 < 2)
  unfold microSize
  omega

theorem microSize_cube_le (m : ℕ) : microSize m ^ 3 ≤ m := by
  exact (Nat.pow_le_pow_left (microSize_rounding m).1 3).trans
    (Nat.pow_nthRoot_le (Or.inl (by decide : 3 ≠ 0)))

theorem cube_lt_microSize_add_three (m : ℕ) : m < (microSize m + 3) ^ 3 := by
  have hroot := Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) m
  have hround := (microSize_rounding m).2
  exact hroot.trans_le (Nat.pow_le_pow_left (by omega :
    Nat.nthRoot 3 m + 1 ≤ microSize m + 3) 3)

theorem totalSize_upper (m : ℕ) : 5 * totalSize m ≤ m := by
  have h := Nat.div_mul_le_self m (100 * microSize m)
  convert h using 1 <;> simp only [totalSize, blockCount] <;> ring

theorem totalSize_lower {m : ℕ} (hm : 0 < microSize m) :
    m < 5 * totalSize m + 100 * microSize m := by
  have hmod := Nat.mod_lt m (by omega : 0 < 100 * microSize m)
  have hdiv := Nat.mod_add_div m (100 * microSize m)
  have heq : 5 * totalSize m = 100 * microSize m * (m / (100 * microSize m)) := by
    simp only [totalSize, blockCount]
    ring
  omega

noncomputable section

theorem microSize_tendsto_atTop : Tendsto microSize atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop ((b + 2) ^ 3)] with m hm
  have hr : b + 2 ≤ Nat.nthRoot 3 m :=
    (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hm
  have hround := (microSize_rounding m).2
  omega

theorem microSize_cast_tendsto_atTop :
    Tendsto (fun m : ℕ => (microSize m : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp microSize_tendsto_atTop

theorem microSize_inv_tendsto_zero :
    Tendsto (fun m : ℕ => (microSize m : ℝ)⁻¹) atTop (𝓝 0) :=
  microSize_cast_tendsto_atTop.inv_tendsto_atTop

theorem microSize_square_ratio_bound {m : ℕ} (hm : 0 < microSize m) :
    (microSize m : ℝ) ^ 2 / m ≤ (microSize m : ℝ)⁻¹ := by
  have hx : (0 : ℝ) < microSize m := by exact_mod_cast hm
  have hcube : (microSize m : ℝ) ^ 3 ≤ (m : ℝ) := by
    exact_mod_cast microSize_cube_le m
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hcube
  apply (div_le_iff₀ hmpos).mpr
  rw [mul_comm ((microSize m : ℝ)⁻¹) (m : ℝ)]
  change (microSize m : ℝ) ^ 2 ≤ (m : ℝ) / microSize m
  apply (le_div_iff₀ hx).mpr
  nlinarith [hcube]

theorem microSize_square_ratio_tendsto_zero :
    Tendsto (fun m : ℕ => (microSize m : ℝ) ^ 2 / m) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ microSize_inv_tendsto_zero
  · exact Filter.Eventually.of_forall (fun m => by positivity)
  · filter_upwards [microSize_tendsto_atTop.eventually (eventually_ge_atTop 1)] with m hm
    exact microSize_square_ratio_bound (by omega)

theorem microSize_ratio_tendsto_zero :
    Tendsto (fun m : ℕ => (microSize m : ℝ) / m) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ microSize_square_ratio_tendsto_zero
  · exact Filter.Eventually.of_forall (fun m => by positivity)
  · filter_upwards [microSize_tendsto_atTop.eventually (eventually_ge_atTop 1)] with m hm
    have hmr : (1 : ℝ) ≤ microSize m := by exact_mod_cast hm
    exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg m)

theorem totalSize_real_bounds {m : ℕ} (hm : 0 < microSize m) :
    (m : ℝ) / 5 - 20 * microSize m < totalSize m ∧
      (totalSize m : ℝ) ≤ (m : ℝ) / 5 := by
  have hu : (5 : ℝ) * totalSize m ≤ (m : ℝ) := by
    exact_mod_cast totalSize_upper m
  have hl : (m : ℝ) < 5 * totalSize m + 100 * microSize m := by
    exact_mod_cast totalSize_lower hm
  constructor <;> linarith

theorem totalSize_ratio_tendsto :
    Tendsto (fun m : ℕ => (totalSize m : ℝ) / m) atTop (𝓝 (1 / 5)) := by
  have hlo : Tendsto (fun m : ℕ => (1 / 5 : ℝ) - 20 * ((microSize m : ℝ) / m))
      atTop (𝓝 (1 / 5)) := by
    simpa using tendsto_const_nhds.sub (microSize_ratio_tendsto_zero.const_mul 20)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [microSize_tendsto_atTop.eventually (eventually_ge_atTop 1),
      eventually_ge_atTop (1 : ℕ)] with m hm hmpos
    have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hl := (totalSize_real_bounds (by omega : 0 < microSize m)).1.le
    apply (le_div_iff₀ hmp).mpr
    calc
      _ = (m : ℝ) / 5 - 20 * microSize m := by field_simp
      _ ≤ _ := hl
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    apply (div_le_iff₀ hmp).mpr
    have hu : (5 : ℝ) * totalSize m ≤ (m : ℝ) := by
      exact_mod_cast totalSize_upper m
    linarith

theorem inputBits_eq_floor (n : ℕ) : inputBits n = ⌊Real.logb 2 (n : ℝ)⌋₊ := by
  rw [inputBits, Nat.log2_eq_log_two]
  exact (Real.natFloor_logb_natCast 2 n).symm

theorem inputBits_tendsto_atTop : Tendsto inputBits atTop atTop := by
  have h := tendsto_nat_floor_atTop.comp
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa [Function.comp_def, ← inputBits_eq_floor] using h

theorem inputBits_log_ratio_tendsto :
    Tendsto (fun n : ℕ => (inputBits n : ℝ) / Real.log n) atTop
      (𝓝 (1 / Real.log 2)) := by
  have h := tendsto_nat_floor_div_atTop.comp
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h' := h.div_const (Real.log 2)
  convert h' using 1
  funext n
  simp only [Function.comp_def, ← inputBits_eq_floor]
  rw [Real.logb, div_div, div_mul_cancel₀ _ Parameters.log_two_pos.ne']

theorem mu_log_ratio_tendsto :
    Tendsto (fun n : ℕ => (mu n : ℝ) / Real.log n) atTop
      (𝓝 (1 / (5 * Real.log 2))) := by
  have h := (totalSize_ratio_tendsto.comp inputBits_tendsto_atTop).mul
    inputBits_log_ratio_tendsto
  have hlim : (1 / 5 : ℝ) * (1 / Real.log 2) = 1 / (5 * Real.log 2) := by ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [inputBits_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hn0 : (inputBits n : ℝ) ≠ 0 := by exact_mod_cast (by omega : inputBits n ≠ 0)
  simp only [Function.comp_def, mu]
  field_simp

theorem muZero_tendsto_atTop : Tendsto muZero atTop atTop :=
  microSize_tendsto_atTop.comp inputBits_tendsto_atTop

theorem muZero_square_log_ratio_tendsto_zero :
    Tendsto (fun n : ℕ => (muZero n : ℝ) ^ 2 / Real.log n) atTop (𝓝 0) := by
  have h := (microSize_square_ratio_tendsto_zero.comp inputBits_tendsto_atTop).mul
    inputBits_log_ratio_tendsto
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [inputBits_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hn0 : (inputBits n : ℝ) ≠ 0 := by exact_mod_cast (by omega : inputBits n ≠ 0)
  simp only [Function.comp_def, muZero]
  field_simp

theorem microSize_real_root_bounds (m : ℕ) :
    (microSize m : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) ∧
      (m : ℝ) ^ (1 / 3 : ℝ) < (microSize m : ℝ) + 3 := by
  simp only [one_div]
  constructor
  · apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg (microSize m)) (Nat.cast_nonneg m)
      (by norm_num : (0 : ℝ) < 3)).mpr
    norm_num only [Real.rpow_natCast]
    exact_mod_cast microSize_cube_le m
  · apply (Real.rpow_inv_lt_iff_of_pos (Nat.cast_nonneg m)
      (by positivity : (0 : ℝ) ≤ (microSize m : ℝ) + 3)
      (by norm_num : (0 : ℝ) < 3)).mpr
    norm_num only [Real.rpow_natCast]
    exact_mod_cast cube_lt_microSize_add_three m

theorem microSize_root_ratio_tendsto :
    Tendsto (fun m : ℕ => (microSize m : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) atTop
      (𝓝 1) := by
  have hroot : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun m : ℕ => (1 : ℝ) - 3 * ((m : ℝ) ^ (1 / 3 : ℝ))⁻¹)
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hroot.inv_tendsto_atTop.const_mul 3)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hp : 0 < (m : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hl := (microSize_real_root_bounds m).2
    apply (le_div_iff₀ hp).mpr
    have heq : (1 - 3 * ((m : ℝ) ^ (1 / 3 : ℝ))⁻¹) * (m : ℝ) ^ (1 / 3 : ℝ) =
        (m : ℝ) ^ (1 / 3 : ℝ) - 3 := by field_simp
    rw [heq]
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hp : 0 < (m : ℝ) ^ (1 / 3 : ℝ) := by positivity
    apply (div_le_iff₀ hp).mpr
    simpa using (microSize_real_root_bounds m).1

theorem typedOutputs_log_ratio_tendsto :
    Tendsto (fun n : ℕ => Real.log (typedOutputs n : ℝ) / Real.log n) atTop
      (𝓝 (2 * Parameters.E / 5)) := by
  have hl := BinomialEntropy.output_table_rate.comp muZero_tendsto_atTop
  have hs := mu_log_ratio_tendsto.const_mul (Real.log 2)
  have h := hl.mul hs
  have hlim : 2 * Parameters.E * (Real.log 2 * (1 / (5 * Real.log 2))) =
      2 * Parameters.E / 5 := by field_simp
  rw [hlim] at h
  apply h.congr'
  filter_upwards [muZero_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hn0 : (muZero n : ℝ) ≠ 0 := by exact_mod_cast (by omega : muZero n ≠ 0)
  simp only [Function.comp_def, typedOutputs, Nat.cast_pow, Real.log_pow]
  have hmu : (mu n : ℝ) = (blockCount (inputBits n) : ℝ) * muZero n := by
    simp [mu, totalSize, muZero]
  rw [hmu]
  field_simp

theorem localSearch_log_ratio_tendsto_zero (C : ℕ) :
    Tendsto (fun n : ℕ => Real.log (localSearch C n : ℝ) / Real.log n) atTop (𝓝 0) := by
  have h := muZero_square_log_ratio_tendsto_zero.const_mul ((C : ℝ) * Real.log 2)
  simpa [localSearch, Nat.cast_pow, Nat.cast_mul, Real.log_pow, mul_div_assoc,
    mul_comm, mul_left_comm, mul_assoc] using h

theorem scheduleFactor_log_ratio_tendsto_zero (C : ℕ) :
    Tendsto (fun n : ℕ => Real.log (scheduleFactor C n : ℝ) / Real.log n) atTop (𝓝 0) := by
  have he := (BinomialEntropy.logarithmic_error_tendsto_zero
    (c := 256) (by norm_num)).comp muZero_tendsto_atTop
  have h := (he.mul mu_log_ratio_tendsto).const_mul (C : ℝ)
  simp only [zero_mul, mul_zero] at h
  apply h.congr'
  filter_upwards [muZero_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hn0 : (muZero n : ℝ) ≠ 0 := by exact_mod_cast (by omega : muZero n ≠ 0)
  simp only [Function.comp_def, scheduleFactor, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Real.log_pow]
  have hmu : (mu n : ℝ) = (blockCount (inputBits n) : ℝ) * muZero n := by
    simp [mu, totalSize, muZero]
  rw [hmu]
  field_simp

/-- Converts a proved logarithmic rate into a power bound; the concrete
table and construction functions are instantiated immediately below. -/
theorem eventually_le_rpow_of_log_ratio {f : ℕ → ℕ} {a d : ℝ}
    (hf : Tendsto (fun n : ℕ => Real.log (f n : ℝ) / Real.log n) atTop (𝓝 a))
    (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ (a + d) := by
  have hs := hf.eventually (gt_mem_nhds (by linarith : a < a + d))
  filter_upwards [hs, eventually_ge_atTop (2 : ℕ)] with n hn hge
  have hnp : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log n := Real.log_pos hnp
  exact Real.le_rpow_of_log_le (by linarith) ((div_lt_iff₀ hlog).mp hn).le

theorem localSearch_subpolynomial (C : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (localSearch C n : ℝ) ≤ (n : ℝ) ^ d := by
  simpa using eventually_le_rpow_of_log_ratio (localSearch_log_ratio_tendsto_zero C) hd

theorem scheduleFactor_subpolynomial (C : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (scheduleFactor C n : ℝ) ≤ (n : ℝ) ^ d := by
  simpa using eventually_le_rpow_of_log_ratio (scheduleFactor_log_ratio_tendsto_zero C) hd

theorem typedOutputs_eventually_le {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (typedOutputs n : ℝ) ≤ (n : ℝ) ^ (2 * Parameters.E / 5 + d) :=
  eventually_le_rpow_of_log_ratio typedOutputs_log_ratio_tendsto hd

theorem natSqrt_tendsto_atTop : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b ^ 2)] with m hm
  exact Nat.le_sqrt'.mpr hm

theorem natSqrt_ratio_tendsto_zero :
    Tendsto (fun m : ℕ => (Nat.sqrt m : ℝ) / m) atTop (𝓝 0) := by
  have hinv := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp natSqrt_tendsto_atTop).inv_tendsto_atTop
  apply squeeze_zero' _ _ hinv
  · exact Filter.Eventually.of_forall (fun m => by positivity)
  · filter_upwards [natSqrt_tendsto_atTop.eventually (eventually_ge_atTop 1)] with m hm
    have hx : (0 : ℝ) < Nat.sqrt m := by exact_mod_cast (by omega : 0 < Nat.sqrt m)
    have hs : (Nat.sqrt m : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast Nat.sqrt_le' m
    have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hs
    apply (div_le_iff₀ hmpos).mpr
    change (Nat.sqrt m : ℝ) ≤ (Nat.sqrt m : ℝ)⁻¹ * m
    rw [mul_comm ((Nat.sqrt m : ℝ)⁻¹) (m : ℝ)]
    change (Nat.sqrt m : ℝ) ≤ (m : ℝ) / Nat.sqrt m
    apply (le_div_iff₀ hx).mpr
    nlinarith [hs]

theorem windowExponent_ratio_tendsto_zero :
    Tendsto (fun m : ℕ => (windowExponent m : ℝ) / m) atTop (𝓝 0) := by
  have h := natSqrt_ratio_tendsto_zero.add
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  simpa [windowExponent, Nat.cast_add, add_div, one_div] using h

theorem primeWindow_ge_two (n : ℕ) : 2 ≤ primeWindow n := by
  unfold primeWindow windowExponent
  rw [pow_succ]
  have hp : 0 < 2 ^ Nat.sqrt (inputBits n) := by positivity
  omega

theorem primeWindow_tendsto_atTop : Tendsto primeWindow atTop atTop := by
  have hs := natSqrt_tendsto_atTop.comp inputBits_tendsto_atTop
  apply tendsto_atTop.2
  intro b
  filter_upwards [hs.eventually (eventually_ge_atTop b)] with n hn
  have hp : Nat.sqrt (inputBits n) + 1 < 2 ^ (Nat.sqrt (inputBits n) + 1) :=
    Nat.lt_pow_self (by decide : 1 < 2)
  change b ≤ 2 ^ (Nat.sqrt (inputBits n) + 1)
  exact hn.trans ((Nat.le_succ _).trans hp.le)

theorem primeWindow_log_ratio_tendsto_zero :
    Tendsto (fun n : ℕ => Real.log (primeWindow n : ℝ) / Real.log n) atTop (𝓝 0) := by
  have h := ((windowExponent_ratio_tendsto_zero.comp inputBits_tendsto_atTop).mul
    inputBits_log_ratio_tendsto).const_mul (Real.log 2)
  simp only [zero_mul, mul_zero] at h
  apply h.congr'
  filter_upwards [inputBits_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hn0 : (inputBits n : ℝ) ≠ 0 := by exact_mod_cast (by omega : inputBits n ≠ 0)
  simp only [Function.comp_def, primeWindow, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  field_simp

theorem primeWindow_subpolynomial {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (primeWindow n : ℝ) ≤ (n : ℝ) ^ d := by
  simpa using eventually_le_rpow_of_log_ratio primeWindow_log_ratio_tendsto_zero hd

theorem actual_candidate_density :
    ∀ᶠ n : ℕ in atTop,
      (primeWindow n : ℝ) / (4 * Real.log (primeWindow n)) ≤
        (PrimeDensity.candidates (primeWindow n)).card :=
  primeWindow_tendsto_atTop.eventually PrimeDensity.eventually_candidate_density

theorem actual_candidates_nonempty :
    ∀ᶠ n : ℕ in atTop, (PrimeDensity.candidates (primeWindow n)).Nonempty :=
  primeWindow_tendsto_atTop.eventually PrimeDensity.eventually_candidates_nonempty

theorem primeDepth_upper (R : ℕ → ℕ) {n : ℕ} (hR : 4 ≤ R n) :
    4 * (4 * primeWindow n) ^ primeDepth R n ≤ R n := by
  have hr : R n / 4 ≠ 0 := by omega
  have h := Nat.pow_log_le_self (4 * primeWindow n) hr
  have h4 := Nat.mul_le_mul_left 4 h
  have hd := Nat.div_mul_le_self (R n) 4
  simpa [primeDepth, Nat.mul_comm] using h4.trans (by simpa [Nat.mul_comm] using hd)

/-- The greedy depth loses only `32*y*4^r` compared with the target radix.
This applies to the actual selected product as soon as its finite `y^r`
lower bound from `PrimeChain.modulus_bounds` is supplied. -/
theorem primeDepth_loss_bound (R : ℕ → ℕ) {n P : ℕ}
    (hP : primeWindow n ^ primeDepth R n ≤ P) :
    R n ≤ primeLoss R n * P := by
  have hy := primeWindow_ge_two n
  have hr := Nat.lt_pow_succ_log_self (by omega : 1 < 4 * primeWindow n) (R n / 4)
  simp only [Nat.succ_eq_add_one] at hr
  have hmod := Nat.mod_lt (R n) (by decide : 0 < 4)
  have hdiv := Nat.mod_add_div (R n) 4
  have hbase : R n < 4 * (4 * primeWindow n) ^ (primeDepth R n + 1) := by
    simp only [primeDepth] at ⊢
    omega
  have heq : 4 * (4 * primeWindow n) ^ (primeDepth R n + 1) =
      16 * primeWindow n * 4 ^ primeDepth R n * primeWindow n ^ primeDepth R n := by
    rw [pow_succ, mul_pow]
    ring
  rw [heq] at hbase
  have hm := Nat.mul_le_mul_left (16 * primeWindow n * 4 ^ primeDepth R n) hP
  apply hbase.le.trans (hm.trans ?_)
  unfold primeLoss
  nlinarith [Nat.zero_le (primeWindow n * 4 ^ primeDepth R n * P)]

theorem microHalf_tendsto_atTop : Tendsto microHalf atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [microSize_tendsto_atTop.eventually (eventually_ge_atTop (2 * b))] with m hm
  change 2 * microHalf m ≥ 2 * b at hm
  omega

theorem muZero_eq_twice_half (n : ℕ) : muZero n = 2 * microHalf (inputBits n) := rfl

theorem even_output_rate :
    Tendsto (fun h : ℕ => Real.log (LocalCoverBounds.outputCount (512 * h) h : ℝ) /
      ((2 * h : ℝ) * Real.log 2)) atTop (𝓝 (2 * Parameters.E)) := by
  have ht : Tendsto (fun h : ℕ => 2 * h) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with h hh
    omega
  have hr := BinomialEntropy.output_table_rate.comp ht
  convert hr using 1
  funext h
  simp only [Function.comp_def, LocalCoverBounds.outputCount, Nat.cast_mul, Nat.cast_ofNat]
  rw [show 256 * (2 * h) = 512 * h by omega]

theorem localThreshold_log_formula (h : ℕ) :
    Real.log (LocalCoverBounds.localThreshold h : ℝ) =
      Real.log (LocalCoverBounds.outputCount (512 * h) h : ℝ) +
        (2 * h : ℝ) * Real.log 2 := by
  have hM : (0 : ℝ) < LocalCoverBounds.outputCount (512 * h) h := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 * h ≤ 512 * h))
  simp only [LocalCoverBounds.localThreshold, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_mul (ne_of_gt hM) (by positivity), Real.log_pow]
  simp

theorem localThreshold_log_rate :
    Tendsto (fun h : ℕ => Real.log (LocalCoverBounds.localThreshold h : ℝ) /
      ((2 * h : ℝ) * Real.log 2)) atTop (𝓝 (2 * Parameters.E + 1)) := by
  have hs := even_output_rate.add (tendsto_const_nhds (x := (1 : ℝ)))
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with h hh
  have hpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  rw [localThreshold_log_formula]
  field_simp

theorem localPrime_log_interval (h : ℕ) :
    Real.log (LocalCoverBounds.localThreshold h : ℝ) ≤
      2 * Real.log (LocalCoverBounds.localPrime h : ℝ) ∧
    2 * Real.log (LocalCoverBounds.localPrime h : ℝ) ≤
      Real.log 16 + Real.log (LocalCoverBounds.localThreshold h : ℝ) := by
  have hN : (0 : ℝ) < LocalCoverBounds.localThreshold h := by
    exact_mod_cast LocalCoverBounds.localThreshold_pos h
  have hp : (0 : ℝ) < LocalCoverBounds.localPrime h := by
    exact_mod_cast LocalCoverBounds.localPrime_pos h
  have hl : (LocalCoverBounds.localThreshold h : ℝ) ≤
      (LocalCoverBounds.localPrime h : ℝ) ^ 2 := by
    exact_mod_cast LocalCoverBounds.localPrime_sq_lower h
  have hu : (LocalCoverBounds.localPrime h : ℝ) ^ 2 ≤
      16 * (LocalCoverBounds.localThreshold h : ℝ) := by
    exact_mod_cast LocalCoverBounds.localPrime_sq_upper h
  constructor
  · simpa [Real.log_pow] using Real.log_le_log hN hl
  · simpa [Real.log_pow, Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hN.ne'] using
      Real.log_le_log (by positivity : (0 : ℝ) < (LocalCoverBounds.localPrime h : ℝ) ^ 2) hu

theorem localPrime_log_rate :
    Tendsto (fun h : ℕ => Real.log (LocalCoverBounds.localPrime h : ℝ) /
      ((2 * h : ℝ) * Real.log 2)) atTop (𝓝 (Parameters.E + 1 / 2)) := by
  have hmain := localThreshold_log_rate.div_const 2
  have hmain' : Tendsto (fun h : ℕ =>
      Real.log (LocalCoverBounds.localThreshold h : ℝ) / ((2 * h : ℝ) * Real.log 2) / 2)
      atTop (𝓝 (Parameters.E + 1 / 2)) := by
    convert hmain using 1 <;> ring
  have herr : Tendsto (fun h : ℕ => Real.log 16 / ((4 * h : ℝ) * Real.log 2))
      atTop (𝓝 0) := by
    have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hi.const_mul (Real.log 16 / (4 * Real.log 2))
  have hupper := hmain'.add herr
  simp only [add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain' hupper
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with h hh
    have hp : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    have hden : 0 < (2 * h : ℝ) * Real.log 2 := by positivity
    have hi := (localPrime_log_interval h).1
    apply (le_div_iff₀ hden).mpr
    have heq : (Real.log (LocalCoverBounds.localThreshold h : ℝ) /
        ((2 * h : ℝ) * Real.log 2) / 2) * ((2 * h : ℝ) * Real.log 2) =
        Real.log (LocalCoverBounds.localThreshold h : ℝ) / 2 := by field_simp
    rw [heq]
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with h hh
    have hp : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    have hden : 0 < (2 * h : ℝ) * Real.log 2 := by positivity
    have hi := (localPrime_log_interval h).2
    apply (div_le_iff₀ hden).mpr
    have heq : (Real.log (LocalCoverBounds.localThreshold h : ℝ) /
        ((2 * h : ℝ) * Real.log 2) / 2 + Real.log 16 / ((4 * h : ℝ) * Real.log 2)) *
        ((2 * h : ℝ) * Real.log 2) =
        (Real.log (LocalCoverBounds.localThreshold h : ℝ) + Real.log 16) / 2 := by field_simp; ring
    rw [heq]
    linarith

theorem radix_log_ratio_tendsto :
    Tendsto (fun n : ℕ => Real.log (radix n : ℝ) / Real.log n) atTop
      (𝓝 ((Parameters.E + 1 / 2) / 5)) := by
  have hl := localPrime_log_rate.comp (microHalf_tendsto_atTop.comp inputBits_tendsto_atTop)
  have hs := mu_log_ratio_tendsto.const_mul (Real.log 2)
  have h := hl.mul hs
  have hlim : (Parameters.E + 1 / 2) * (Real.log 2 * (1 / (5 * Real.log 2))) =
      (Parameters.E + 1 / 2) / 5 := by field_simp
  rw [hlim] at h
  apply h.congr'
  filter_upwards [(microHalf_tendsto_atTop.comp inputBits_tendsto_atTop).eventually
      (eventually_ge_atTop 1)] with n hn
  change 1 ≤ microHalf (inputBits n) at hn
  have hn0 : (microHalf (inputBits n) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : microHalf (inputBits n) ≠ 0)
  simp only [Function.comp_def, radix, Nat.cast_pow, Real.log_pow, localRadix]
  have hmu : (mu n : ℝ) = (blockCount (inputBits n) : ℝ) *
      (2 * microHalf (inputBits n)) := by simp [mu, totalSize, microSize, microHalf]
  rw [hmu]
  field_simp

theorem radix_pos (n : ℕ) : 0 < radix n := by
  unfold radix localRadix
  exact Nat.pow_pos (LocalCoverBounds.localPrime_pos _)

theorem radix_log_tendsto_atTop :
    Tendsto (fun n : ℕ => Real.log (radix n : ℝ)) atTop atTop := by
  have hpositive : (0 : ℝ) < (Parameters.E + 1 / 2) / 5 := by
    have h := Parameters.E_bounds.1
    linarith
  have h := radix_log_ratio_tendsto.pos_mul_atTop hpositive
    Asymptotics.log_nat_tendsto_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  exact div_mul_cancel₀ _ hlog

theorem radix_eventually_ge_four : ∀ᶠ n : ℕ in atTop, 4 ≤ radix n := by
  filter_upwards [radix_log_tendsto_atTop.eventually (eventually_ge_atTop (Real.log 4))] with n hn
  have hr : (0 : ℝ) < radix n := by exact_mod_cast radix_pos n
  have h : (4 : ℝ) ≤ radix n := (Real.log_le_log_iff (by norm_num) hr).mp hn
  exact_mod_cast h

theorem primeDepth_log_bound {n : ℕ} (hR : 4 ≤ radix n) :
    (primeDepth radix n : ℝ) * Real.log (4 * primeWindow n : ℝ) ≤
      Real.log (radix n : ℝ) := by
  have hp := primeDepth_upper radix hR
  have hpow : (4 * primeWindow n) ^ primeDepth radix n ≤ radix n := by omega
  have hpos : (0 : ℝ) < ((4 * primeWindow n : ℕ) : ℝ) ^ primeDepth radix n := by
    have hy := primeWindow_ge_two n
    positivity
  have hpowR : ((4 * primeWindow n : ℕ) : ℝ) ^ primeDepth radix n ≤ (radix n : ℝ) := by
    exact_mod_cast hpow
  have hl := Real.log_le_log hpos hpowR
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Real.log_pow] using hl

theorem primeBase_log_tendsto_atTop :
    Tendsto (fun n : ℕ => Real.log (4 * primeWindow n : ℝ)) atTop atTop := by
  have hy := (tendsto_natCast_atTop_atTop (R := ℝ)).comp primeWindow_tendsto_atTop
  exact Real.tendsto_log_atTop.comp (hy.const_mul_atTop (by norm_num : (0 : ℝ) < 4))

theorem primeDepth_log_ratio_tendsto_zero :
    Tendsto (fun n : ℕ => (primeDepth radix n : ℝ) / Real.log n) atTop (𝓝 0) := by
  have hupper := radix_log_ratio_tendsto.mul primeBase_log_tendsto_atTop.inv_tendsto_atTop
  simp only [mul_zero] at hupper
  apply squeeze_zero' _ _ hupper
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))
  · filter_upwards [radix_eventually_ge_four, eventually_ge_atTop (2 : ℕ)] with n hR hn
    have hy := primeWindow_ge_two n
    have hb : (0 : ℝ) < Real.log (4 * primeWindow n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 4 * primeWindow n))
    have hlog : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hdepth := (le_div_iff₀ hb).mpr (primeDepth_log_bound hR)
    have hd := div_le_div_of_nonneg_right hdepth hlog.le
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, Pi.inv_apply] using hd

theorem primeLoss_log_ratio_tendsto_zero :
    Tendsto (fun n : ℕ => Real.log (primeLoss radix n : ℝ) / Real.log n) atTop (𝓝 0) := by
  have hc := Asymptotics.log_nat_tendsto_atTop.inv_tendsto_atTop.const_mul (Real.log 32)
  have hd := primeDepth_log_ratio_tendsto_zero.const_mul (Real.log 4)
  have h := (hc.add primeWindow_log_ratio_tendsto_zero).add hd
  simp only [mul_zero, zero_add, add_zero] at h
  apply h.congr'
  filter_upwards [] with n
  have hy : (primeWindow n : ℝ) ≠ 0 := by exact_mod_cast (by have := primeWindow_ge_two n; omega : primeWindow n ≠ 0)
  simp only [primeLoss, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_mul (mul_ne_zero (by norm_num) hy) (by positivity),
    Real.log_mul (by norm_num : (32 : ℝ) ≠ 0) hy, Real.log_pow]
  simp only [add_div, Pi.inv_apply]
  ring

theorem primeLoss_subpolynomial {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (primeLoss radix n : ℝ) ≤ (n : ℝ) ^ d := by
  simpa using eventually_le_rpow_of_log_ratio primeLoss_log_ratio_tendsto_zero hd

theorem modulus_eventually_ge_radix_div_power {P : ℕ → ℕ}
    (hP : ∀ᶠ n : ℕ in atTop, primeWindow n ^ primeDepth radix n ≤ P n)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (radix n : ℝ) / (n : ℝ) ^ d ≤ P n := by
  filter_upwards [hP, primeLoss_subpolynomial hd, eventually_ge_atTop (1 : ℕ)] with n hP hn hnpos
  have hbound : (radix n : ℝ) ≤ (primeLoss radix n : ℝ) * P n := by
    exact_mod_cast primeDepth_loss_bound radix hP
  have hbound' : (radix n : ℝ) ≤ (n : ℝ) ^ d * P n :=
    hbound.trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ d)).mpr
  simpa only [mul_comm] using hbound'

theorem input_log_le_bits_add_one {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ) ≤ inputBits n + 1 := by
  have hpow : n ≤ 2 ^ (inputBits n + 1) := by
    simpa [inputBits, Nat.log2_eq_log_two, Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpowR : (n : ℝ) ≤ (2 : ℝ) ^ (inputBits n + 1) := by exact_mod_cast hpow
  have hl := Real.log_le_log hnpos hpowR
  rw [Real.log_pow] at hl
  have htwo : Real.log 2 ≤ 1 := by have := Parameters.log_two_upper; linarith
  have hm : (0 : ℝ) ≤ inputBits n + 1 := by positivity
  exact hl.trans (by simpa using mul_le_of_le_one_right hm htwo)

theorem log_difference_bound (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Real.log (3 * n ^ k : ℝ) ≤ ((k : ℝ) + 2) * (inputBits n + 1) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity), Real.log_pow]
  have hthree : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h
    exact h
  have hprod := mul_le_mul_of_nonneg_left (input_log_le_bits_add_one hn) (Nat.cast_nonneg k)
  have hm : (0 : ℝ) ≤ inputBits n := Nat.cast_nonneg _
  nlinarith [hm]

theorem actual_divisor_budget (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      divisorBudget k n * primeWindow n ≤
        (PrimeDensity.candidates (primeWindow n)).card * (4 * (k + 2) * (inputBits n + 1)) := by
  filter_upwards [actual_candidate_density, eventually_ge_atTop (1 : ℕ)] with n hC hn
  have hy := primeWindow_ge_two n
  have hlog : 0 < Real.log (primeWindow n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < primeWindow n))
  have hK : (divisorBudget k n : ℝ) ≤
      Real.log (3 * n ^ k : ℝ) / Real.log (primeWindow n : ℝ) := by
    simpa [divisorBudget, Real.logb] using
      Real.natLog_le_logb (3 * n ^ k) (primeWindow n)
  have hKmul := (le_div_iff₀ hlog).mp hK
  have hCmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log (primeWindow n : ℝ))).mp hC
  have hdiff := log_difference_bound k (by omega : 0 < n)
  have hr : (divisorBudget k n : ℝ) * primeWindow n ≤
      ((PrimeDensity.candidates (primeWindow n)).card : ℝ) *
        (4 * ((k : ℝ) + 2) * (inputBits n + 1)) := by
    calc
      (divisorBudget k n : ℝ) * primeWindow n ≤
          (divisorBudget k n : ℝ) *
            (((PrimeDensity.candidates (primeWindow n)).card : ℝ) *
              (4 * Real.log (primeWindow n : ℝ))) :=
        mul_le_mul_of_nonneg_left hCmul (Nat.cast_nonneg _)
      _ = (4 * (PrimeDensity.candidates (primeWindow n)).card : ℝ) *
          ((divisorBudget k n : ℝ) * Real.log (primeWindow n : ℝ)) := by ring
      _ ≤ (4 * (PrimeDensity.candidates (primeWindow n)).card : ℝ) *
          Real.log (3 * n ^ k : ℝ) := mul_le_mul_of_nonneg_left hKmul (by positivity)
      _ ≤ (4 * (PrimeDensity.candidates (primeWindow n)).card : ℝ) *
          (((k : ℝ) + 2) * (inputBits n + 1)) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = _ := by ring
  exact_mod_cast hr

/-- A finite algebraic transfer of the actual prime-chain contraction to
the explicit accumulated score loss. The two count inequalities are the
outputs of `PrimeChain.modulus_score_bound` and `modulus_bounds`. -/
theorem scoreLoss_finite_bound {k n H H₁ P : ℕ}
    (hC : 0 < (PrimeDensity.candidates (primeWindow n)).card)
    (hbudget : divisorBudget k n * primeWindow n ≤
      (PrimeDensity.candidates (primeWindow n)).card * (4 * (k + 2) * (inputBits n + 1)))
    (hcontract : (PrimeDensity.candidates (primeWindow n)).card ^ primeDepth radix n * H ≤
      divisorBudget k n ^ primeDepth radix n * H₁)
    (hP : P ≤ (4 * primeWindow n) ^ primeDepth radix n) :
    P * H ≤ scoreLoss k n * H₁ := by
  let C := (PrimeDensity.candidates (primeWindow n)).card
  let r := primeDepth radix n
  let A := 4 * (k + 2) * (inputBits n + 1)
  have hpow := Nat.pow_le_pow_left hbudget r
  have hbig : C ^ r * (primeWindow n ^ r * H) ≤ C ^ r * (A ^ r * H₁) := by
    calc
      C ^ r * (primeWindow n ^ r * H) = primeWindow n ^ r * (C ^ r * H) := by ring
      _ ≤ primeWindow n ^ r * (divisorBudget k n ^ r * H₁) :=
        Nat.mul_le_mul_left _ hcontract
      _ = (divisorBudget k n * primeWindow n) ^ r * H₁ := by rw [mul_pow]; ring
      _ ≤ (C * A) ^ r * H₁ := Nat.mul_le_mul_right _ hpow
      _ = C ^ r * (A ^ r * H₁) := by rw [mul_pow]; ring
  have hsmall : primeWindow n ^ r * H ≤ A ^ r * H₁ :=
    Nat.le_of_mul_le_mul_left hbig (Nat.pow_pos hC)
  calc
    P * H ≤ (4 * primeWindow n) ^ r * H := Nat.mul_le_mul_right _ hP
    _ = 4 ^ r * (primeWindow n ^ r * H) := by rw [mul_pow]; ring
    _ ≤ 4 ^ r * (A ^ r * H₁) := Nat.mul_le_mul_left _ hsmall
    _ = scoreLoss k n * H₁ := by
      rw [← mul_assoc, ← mul_pow]
      have heq : 4 * A = 16 * (k + 2) * (inputBits n + 1) := by dsimp [A]; ring
      rw [heq]
      rfl

theorem windowExponent_tendsto_atTop : Tendsto windowExponent atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [natSqrt_tendsto_atTop.eventually (eventually_ge_atTop b)] with m hm
  change b ≤ Nat.sqrt m + 1
  omega

theorem bits_add_one_le_windowExponent_sq (m : ℕ) : m + 1 ≤ windowExponent m ^ 2 := by
  have h := Nat.lt_succ_sqrt' m
  simpa [windowExponent, Nat.succ_eq_add_one] using h

theorem log_bits_over_windowExponent_tendsto_zero :
    Tendsto (fun m : ℕ => Real.log (m + 1 : ℝ) / windowExponent m) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp windowExponent_tendsto_atTop
  have hu := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul 2
  simp only [mul_zero] at hu
  apply squeeze_zero' _ _ hu
  · exact Filter.Eventually.of_forall (fun m =>
      div_nonneg (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) m; linarith))
        (Nat.cast_nonneg _))
  · filter_upwards [] with m
    have hs : (m + 1 : ℝ) ≤ (windowExponent m : ℝ) ^ 2 := by
      exact_mod_cast bits_add_one_le_windowExponent_sq m
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < m + 1) hs
    rw [Real.log_pow] at hlog
    have hd := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) (windowExponent m))
    simpa only [Function.comp_def, id_eq, Nat.cast_ofNat, mul_div_assoc] using hd

theorem log_bits_over_primeBase_tendsto_zero :
    Tendsto (fun n : ℕ => Real.log (inputBits n + 1 : ℝ) /
      Real.log (4 * primeWindow n : ℝ)) atTop (𝓝 0) := by
  have hu := (log_bits_over_windowExponent_tendsto_zero.comp inputBits_tendsto_atTop).div_const
    (Real.log 2)
  simp only [zero_div] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [] with n
    have hy := primeWindow_ge_two n
    have hb : 0 ≤ Real.log (4 * primeWindow n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * primeWindow n))
    have hn : 0 ≤ Real.log (inputBits n + 1 : ℝ) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (inputBits n); linarith)
    exact div_nonneg hn hb
  · filter_upwards [] with n
    have hy := primeWindow_ge_two n
    have hypo : (0 : ℝ) < primeWindow n := by exact_mod_cast (by omega : 0 < primeWindow n)
    have hly : 0 < Real.log (primeWindow n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < primeWindow n))
    have hlyb : Real.log (primeWindow n : ℝ) ≤ Real.log (4 * primeWindow n : ℝ) :=
      Real.log_le_log hypo (by linarith)
    have hn : 0 ≤ Real.log (inputBits n + 1 : ℝ) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (inputBits n); linarith)
    have hd := div_le_div_of_nonneg_left hn hly hlyb
    simpa only [Function.comp_def, primeWindow, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, div_div] using hd

theorem scoreBase_log_over_primeBase_tendsto_zero (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log (16 * ((k : ℝ) + 2) * (inputBits n + 1)) /
      Real.log (4 * primeWindow n : ℝ)) atTop (𝓝 0) := by
  have hc := primeBase_log_tendsto_atTop.inv_tendsto_atTop.const_mul
    (Real.log (16 * ((k : ℝ) + 2)))
  have h := hc.add log_bits_over_primeBase_tendsto_zero
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [] with n
  rw [Real.log_mul (by positivity : (16 * ((k : ℝ) + 2)) ≠ 0)
    (by positivity : (inputBits n + 1 : ℝ) ≠ 0)]
  simp only [Pi.inv_apply, add_div]
  ring

theorem scoreLoss_log_ratio_tendsto_zero (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log (scoreLoss k n : ℝ) / Real.log n) atTop (𝓝 0) := by
  have hu := radix_log_ratio_tendsto.mul (scoreBase_log_over_primeBase_tendsto_zero k)
  simp only [mul_zero] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))
  · filter_upwards [radix_eventually_ge_four, eventually_ge_atTop (2 : ℕ)] with n hR hn
    have hy := primeWindow_ge_two n
    have hb : 0 < Real.log (4 * primeWindow n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 4 * primeWindow n))
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hs : 0 ≤ Real.log (16 * ((k : ℝ) + 2) * (inputBits n + 1)) := by
      apply Real.log_nonneg
      have hk := Nat.cast_nonneg (α := ℝ) k
      have hm := Nat.cast_nonneg (α := ℝ) (inputBits n)
      nlinarith
    have hd := (le_div_iff₀ hb).mpr (primeDepth_log_bound hR)
    have hmul := mul_le_mul_of_nonneg_right hd hs
    have hdiv := div_le_div_of_nonneg_right hmul hlog.le
    simp only [scoreLoss, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one, Real.log_pow]
    apply le_of_le_of_eq hdiv
    ring

theorem scoreLoss_subpolynomial (k : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (scoreLoss k n : ℝ) ≤ (n : ℝ) ^ d := by
  simpa using eventually_le_rpow_of_log_ratio (scoreLoss_log_ratio_tendsto_zero k) hd

theorem bits_over_candidateCount_tendsto_zero :
    Tendsto (fun n : ℕ => (inputBits n + 1 : ℝ) / candidateCount n) atTop (𝓝 0) := by
  have ht := windowExponent_tendsto_atTop.comp inputBits_tendsto_atTop
  have hu := ((tendsto_pow_const_div_const_pow_of_one_lt 3
    (by norm_num : (1 : ℝ) < 2)).comp ht).const_mul (4 * Real.log 2)
  simp only [mul_zero] at hu
  apply squeeze_zero' _ _ hu
  · exact Filter.Eventually.of_forall (fun n => by positivity)
  · filter_upwards [actual_candidate_density] with n hC
    have hy := primeWindow_ge_two n
    have hyl : 0 < Real.log (primeWindow n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < primeWindow n))
    have hypo : (0 : ℝ) < primeWindow n := by exact_mod_cast (by omega : 0 < primeWindow n)
    have hlower : (0 : ℝ) < (primeWindow n : ℝ) / (4 * Real.log (primeWindow n)) := by positivity
    have hbits : (inputBits n + 1 : ℝ) ≤ (windowExponent (inputBits n) : ℝ) ^ 2 := by
      exact_mod_cast bits_add_one_le_windowExponent_sq (inputBits n)
    have hs : (0 : ℝ) ≤ windowExponent (inputBits n) := Nat.cast_nonneg _
    have hdiv := div_le_div_of_nonneg_left
      (by positivity : (0 : ℝ) ≤ inputBits n + 1) hlower hC
    change (inputBits n + 1 : ℝ) / candidateCount n ≤
      4 * Real.log 2 * ((windowExponent (inputBits n) : ℝ) ^ 3 /
        (2 : ℝ) ^ windowExponent (inputBits n))
    calc
      (inputBits n + 1 : ℝ) / candidateCount n ≤
          (inputBits n + 1 : ℝ) / ((primeWindow n : ℝ) / (4 * Real.log (primeWindow n))) := hdiv
      _ = ((inputBits n + 1 : ℝ) *
          (4 * (windowExponent (inputBits n) : ℝ) * Real.log 2)) /
            (2 : ℝ) ^ windowExponent (inputBits n) := by
        simp only [primeWindow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        field_simp
      _ ≤ ((windowExponent (inputBits n) : ℝ) ^ 2 *
          (4 * (windowExponent (inputBits n) : ℝ) * Real.log 2)) /
            (2 : ℝ) ^ windowExponent (inputBits n) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hbits (by positivity)
      _ = _ := by ring

theorem candidateCount_eventually_gt_multiple (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * (inputBits n + 1) < candidateCount n := by
  have hsmall := bits_over_candidateCount_tendsto_zero.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1)))
  filter_upwards [hsmall, actual_candidates_nonempty] with n hn hC
  have hCpos : (0 : ℝ) < candidateCount n := by
    exact_mod_cast Finset.card_pos.mpr hC
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h := (div_lt_div_iff₀ hCpos hKpos).mp hn
  have hNat : (inputBits n + 1) * (K + 1) < candidateCount n := by
    simpa only [one_mul] using (show (inputBits n + 1 : ℝ) * ((K : ℝ) + 1) <
      candidateCount n by simpa only [one_mul] using h) |> fun ht => by exact_mod_cast ht
  nlinarith

theorem log2_difference_bound (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Nat.log2 (3 * n ^ k) ≤ 2 * (k + 2) * (inputBits n + 1) := by
  have hl : (Nat.log2 (3 * n ^ k) : ℝ) ≤ Real.log (3 * n ^ k : ℝ) / Real.log 2 := by
    simpa [Nat.log2_eq_log_two, Real.logb] using Real.natLog_le_logb (3 * n ^ k) 2
  have hmul := (le_div_iff₀ Parameters.log_two_pos).mp hl
  have hdiff := log_difference_bound k hn
  have hk : (0 : ℝ) ≤ Nat.log2 (3 * n ^ k) := Nat.cast_nonneg _
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Parameters.log_two_lower; linarith
  have hhalf := mul_le_mul_of_nonneg_left hlog hk
  have hR : (Nat.log2 (3 * n ^ k) : ℝ) ≤ 2 * ((k : ℝ) + 2) * (inputBits n + 1) := by
    nlinarith [hhalf]
  exact_mod_cast hR

theorem actual_auxiliary_cardinality (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nat.log2 (3 * n ^ k) < candidateCount n := by
  filter_upwards [candidateCount_eventually_gt_multiple (2 * (k + 2)),
    eventually_ge_atTop (1 : ℕ)] with n hC hn
  exact (log2_difference_bound k (by omega)).trans_lt hC

theorem candidateCount_subpolynomial {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (candidateCount n : ℝ) ≤ (n : ℝ) ^ d := by
  have hc : Tendsto (fun n : ℕ => Real.log (4 * primeWindow n : ℝ) / Real.log n) atTop (𝓝 0) := by
    have hh := Asymptotics.log_nat_tendsto_atTop.inv_tendsto_atTop.const_mul (Real.log 4)
    have h := hh.add primeWindow_log_ratio_tendsto_zero
    simp only [mul_zero, zero_add] at h
    apply h.congr'
    filter_upwards [] with n
    have hynz : (primeWindow n : ℝ) ≠ 0 := by
      exact_mod_cast (by have := primeWindow_ge_two n; omega : primeWindow n ≠ 0)
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hynz]
    simp only [Pi.inv_apply, add_div]
    ring
  have hbound : ∀ᶠ n : ℕ in atTop, ((4 * primeWindow n : ℕ) : ℝ) ≤ (n : ℝ) ^ d := by
    have h := eventually_le_rpow_of_log_ratio (a := 0) (f := fun n => 4 * primeWindow n) (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc) hd
    simpa only [zero_add] using h
  filter_upwards [hbound] with n hn
  have hcard : candidateCount n ≤ 4 * primeWindow n := by
    unfold candidateCount PrimeDensity.candidates
    calc
      _ ≤ (Nat.primesLE (4 * primeWindow n)).card := Finset.card_le_card Finset.sdiff_subset
      _ ≤ 4 * primeWindow n := by
        rw [Nat.primesLE_eq_filter_Ioc_zero]
        exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hcardR : (candidateCount n : ℝ) ≤ ((4 * primeWindow n : ℕ) : ℝ) := by exact_mod_cast hcard
  exact hcardR.trans hn

end

end ThreeSum.Scales
end

section
/-! unit: Submission.ThreeSum.HashFamily (from Submission/Submission/ThreeSum/HashFamily.lean) -/

/-!
# The actual one-hot hash family

This file develops the dependence classification of the binary one-hot hash
vectors used in the local cover. Hash weights are independent field elements
at coordinate/symbol pairs. The independence statements concern this concrete
family, not an assumed random oracle.
-/

namespace ThreeSum.HashFamily

open scoped BigOperators

variable {α K : Type*}

def oneHot [Zero K] [One K] (s : α → Bool) : α × Bool → K :=
  fun p => if s p.1 = p.2 then 1 else 0

theorem exists_coordinate_ne {s t : α → Bool} (hst : s ≠ t) :
    ∃ i, s i ≠ t i := by
  classical
  by_contra h
  push Not at h
  exact hst (funext h)

section Relations

variable [Ring K]

/-- Two distinct one-hot words have no nontrivial linear relation. -/
theorem two_relation {s t : α → Bool} (hst : s ≠ t) {a b : K}
    (h : ∀ p, a * oneHot s p + b * oneHot t p = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne hst
  have ha := h (i, s i)
  have hb := h (i, t i)
  simpa [oneHot, hi, Ne.symm hi] using And.intro ha hb

/-- Any three pairwise distinct binary one-hot words are independent.
At a coordinate separating the first two words, the third agrees with one
of them, leaving one coefficient isolated. -/
theorem three_relation {s t u : α → Bool}
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) {a b c : K}
    (h : ∀ p, a * oneHot s p + b * oneHot t p + c * oneHot u p = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne hst
  have hu : u i = s i ∨ u i = t i := by
    cases hs : s i <;> cases ht : t i <;> cases hu : u i <;> simp_all
  rcases hu with hu | hu
  · have hb : b = 0 := by
      simpa [oneHot, hi, Ne.symm hi, hu] using h (i, t i)
    have hac : a = 0 ∧ c = 0 := two_relation hsu fun p => by simpa [hb] using h p
    exact ⟨hac.1, hb, hac.2⟩
  · have ha : a = 0 := by
      simpa [oneHot, hi, Ne.symm hi, hu] using h (i, s i)
    have hbc : b = 0 ∧ c = 0 := two_relation htu fun p => by simpa [ha] using h p
    exact ⟨ha, hbc.1, hbc.2⟩

/-- If the equality masks of two edges differ, one coordinate has a 3+1
pattern among their four endpoint words. With four distinct endpoints this
forces full independence. The only possible no-shared-endpoint dependence
therefore has an identical output equality mask. -/
theorem four_relation_of_mask_ne {s t u v : α → Bool}
    (hst : s ≠ t) (hsu : s ≠ u) (hsv : s ≠ v)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v)
    (hm : ∃ i, (s i == t i) ≠ (u i == v i)) {a b c d : K}
    (h : ∀ p, a * oneHot s p + b * oneHot t p + c * oneHot u p + d * oneHot v p = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
    obtain ⟨i, hi⟩ := hm
    have hf := h (i, false)
    have ht := h (i, true)
    cases hs : s i <;> cases hti : t i <;> cases hu : u i <;> cases hv : v i <;>
      simp_all [oneHot]
  rcases hz with ha | hb | hc | hd
  · have hr := three_relation htu htv huv (a := b) (b := c) (c := d)
      (fun p => by simpa [ha] using h p)
    exact ⟨ha, hr.1, hr.2.1, hr.2.2⟩
  · have hr := three_relation hsu hsv huv (a := a) (b := c) (c := d)
      (fun p => by simpa [hb] using h p)
    exact ⟨hr.1, hb, hr.2.1, hr.2.2⟩
  · have hr := three_relation hst hsv htv (a := a) (b := b) (c := d)
      (fun p => by simpa [hc] using h p)
    exact ⟨hr.1, hr.2.1, hc, hr.2.2⟩
  · have hr := three_relation hst hsu htu (a := a) (b := b) (c := c)
      (fun p => by simpa [hd] using h p)
    exact ⟨hr.1, hr.2.1, hr.2.2, hd⟩

end Relations

section LinearIndependence

variable [Field K]

theorem oneHot_two_independent {s t : α → Bool} (hst : s ≠ t) :
    LinearIndependent K ![oneHot (K := K) s, oneHot t] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hr := two_relation hst (a := g 0) (b := g 1) (fun p => by
    have hp := congrFun hg p
    simpa [Fin.sum_univ_succ] using hp)
  fin_cases i <;> simp_all

theorem oneHot_three_independent {s t u : α → Bool}
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    LinearIndependent K ![oneHot (K := K) s, oneHot t, oneHot u] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hr := three_relation hst hsu htu (a := g 0) (b := g 1) (c := g 2) (fun p => by
    have hp := congrFun hg p
    simpa [Fin.sum_univ_succ, add_assoc] using hp)
  fin_cases i <;> simp_all

theorem oneHot_four_independent {s t u v : α → Bool}
    (hst : s ≠ t) (hsu : s ≠ u) (hsv : s ≠ v)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v)
    (hm : ∃ i, (s i == t i) ≠ (u i == v i)) :
    LinearIndependent K ![oneHot (K := K) s, oneHot t, oneHot u, oneHot v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hr := four_relation_of_mask_ne hst hsu hsv htu htv huv hm
    (a := g 0) (b := g 1) (c := g 2) (d := g 3) (fun p => by
      have hp := congrFun hg p
      simpa [Fin.sum_univ_succ, add_assoc] using hp)
  fin_cases i <;> simp_all

end LinearIndependence

section UniformFibers

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [Field K]

/-- The linear map associated with any concrete list of hash coefficient
vectors. This is the ordinary row-by-weight product. -/
noncomputable def hashMap (v : ι → σ → K) : (σ → K) →ₗ[K] (ι → K) := by
  classical
  exact LinearMap.pi (fun i => dotProductEquiv K σ (v i))

@[simp] theorem hashMap_apply (v : ι → σ → K) (w : σ → K) (i : ι) :
    hashMap v w i = ∑ x, v i x * w x := by
  classical
  rfl

/-- Independent concrete coefficient rows give a surjective hash map.
This supplies every target vector; it is not an assumed uniformity property. -/
theorem hashMap_surjective {v : ι → σ → K} (hv : LinearIndependent K v) :
    Function.Surjective (hashMap v) := by
  classical
  let f := Fintype.linearCombination K v
  let B : (ι → K) →ₗ[K] (σ → K) →ₗ[K] K :=
    (dotProductEquiv K σ).toLinearMap.comp f
  have hi : Function.Injective B :=
    (dotProductEquiv K σ).injective.comp hv.fintypeLinearCombination_injective
  have hs : Function.Surjective B.flip := (LinearMap.flip_surjective_iff₁).mpr hi
  intro target
  obtain ⟨w, hw⟩ := hs (dotProductEquiv K ι target)
  refine ⟨w, ?_⟩
  funext i
  have he := congrArg (fun φ : Module.Dual K (ι → K) => φ (Pi.single i 1)) hw
  change dotProduct (v i) w = target i
  simpa [B, f, Fintype.linearCombination_apply] using he

/-- Equal-sized fibers of a surjective linear map, with the full sample
space cardinality on the right. This exact integer equality is the finite
uniform-distribution statement used in the hash moments. -/
theorem linear_fiber_card {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype V] [Fintype W] [DecidableEq W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) (target : W) :
    Fintype.card W * (Finset.univ.filter (fun x => f x = target)).card =
      Fintype.card V := by
  classical
  have heq : ∀ y : W, (Finset.univ.filter (fun x => f x = y)).card =
      (Finset.univ.filter (fun x => f x = target)).card := by
    intro y
    exact AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf target)
  calc
    Fintype.card W * (Finset.univ.filter (fun x => f x = target)).card =
        ∑ y : W, (Finset.univ.filter (fun x => f x = y)).card := by
      simp [heq]
    _ = ∑ y : W, ∑ x : V, if f x = y then (1 : ℕ) else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ x : V, ∑ y : W, if f x = y then (1 : ℕ) else 0 := Finset.sum_comm
    _ = Fintype.card V := by simp

/-- The exact joint-output count for independent hash coefficient rows. -/
theorem hash_fiber_card [Fintype K] [DecidableEq K] [DecidableEq σ] [DecidableEq ι]
    {v : ι → σ → K}
    (hv : LinearIndependent K v) (target : ι → K) :
    Fintype.card K ^ Fintype.card ι *
        (Finset.univ.filter (fun w : σ → K => hashMap v w = target)).card =
      Fintype.card K ^ Fintype.card σ := by
  classical
  simpa using linear_fiber_card (hashMap v) (hashMap_surjective hv) target

end UniformFibers

section ActualHashes

variable {ι : Type*} [Fintype α] [Field K]

/-- One independent weight for each coordinate/symbol pair. -/
def hashValue (w : α × Bool → K) (s : α → Bool) : K :=
  ∑ i, w (i, s i)

theorem hashValue_eq_dotProduct (w : α × Bool → K) (s : α → Bool) :
    hashValue w s = ∑ p, oneHot (K := K) s p * w p := by
  classical
  simp [hashValue, oneHot, Fintype.sum_prod_type]

theorem hashValue_family (v : ι → α → Bool) (w : α × Bool → K)
    [Fintype ι] :
    (fun i => hashValue w (v i)) = hashMap (fun i => oneHot (K := K) (v i)) w := by
  funext i
  exact hashValue_eq_dotProduct w (v i)

end ActualHashes

section WordEvents

variable [Fintype α] [DecidableEq α] [Field K] [Fintype K] [DecidableEq K]

/-- Probability of an event under uniform enumeration of the finite space. -/
noncomputable def eventProbability {Ω : Type*} [Fintype Ω] (A : Finset Ω) : ℝ :=
  (A.card : ℝ) / Fintype.card Ω

/-- The simultaneous prescribed hashes of a concrete word tuple. -/
def wordEvent {r : ℕ} (words : Fin r → α → Bool) (target : Fin r → K) :
    Finset (α × Bool → K) :=
  Finset.univ.filter (fun w => ∀ i, hashValue w (words i) = target i)

theorem wordEvent_eq_linear_fiber {r : ℕ}
    (words : Fin r → α → Bool) (target : Fin r → K) :
    wordEvent words target =
      Finset.univ.filter (fun w => hashMap (fun i => oneHot (K := K) (words i)) w = target) := by
  ext w
  simp only [wordEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hashValue_family]
  exact funext_iff.symm

/-- Exact uniform joint count, instantiated with the actual one-hot family. -/
theorem wordEvent_card {r : ℕ} (words : Fin r → α → Bool) (target : Fin r → K)
    (hwords : LinearIndependent K (fun i => oneHot (K := K) (words i))) :
    Fintype.card K ^ r * (wordEvent words target).card =
      Fintype.card (α × Bool → K) := by
  rw [wordEvent_eq_linear_fiber]
  simpa using hash_fiber_card hwords target

theorem wordEvent_probability {r : ℕ} (words : Fin r → α → Bool) (target : Fin r → K)
    (hwords : LinearIndependent K (fun i => oneHot (K := K) (words i))) :
    eventProbability (wordEvent words target) = 1 / (Fintype.card K : ℝ) ^ r := by
  have hp : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have ho : (0 : ℝ) < Fintype.card (α × Bool → K) := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card K : ℝ) ^ r * (wordEvent words target).card =
      Fintype.card (α × Bool → K) := by exact_mod_cast wordEvent_card words target hwords
  unfold eventProbability
  apply (div_eq_div_iff (ne_of_gt ho) (ne_of_gt (pow_pos hp _))).mpr
  simpa only [one_mul, mul_comm] using hc

def pairEvent (s t : α → Bool) (a b : K) : Finset (α × Bool → K) :=
  Finset.univ.filter (fun w => hashValue w s = a ∧ hashValue w t = b)

theorem pairEvent_eq (s t : α → Bool) (a b : K) :
    pairEvent s t a b = wordEvent ![s, t] ![a, b] := by
  ext w
  simp [pairEvent, wordEvent, Fin.forall_fin_succ]

/-- A pair of distinct actual endpoint words hashes uniformly, including
when the two requested target residues are equal. -/
theorem pairEvent_probability {s t : α → Bool} (hst : s ≠ t) (a b : K) :
    eventProbability (pairEvent s t a b) = 1 / (Fintype.card K : ℝ) ^ 2 := by
  rw [pairEvent_eq]
  apply wordEvent_probability
  convert oneHot_two_independent (K := K) hst using 1
  funext i
  fin_cases i <;> rfl

theorem pairEvent_card {s t : α → Bool} (hst : s ≠ t) (a b : K) :
    Fintype.card K ^ 2 * (pairEvent s t a b).card =
      Fintype.card (α × Bool → K) := by
  rw [pairEvent_eq]
  apply wordEvent_card
  convert oneHot_two_independent (K := K) hst using 1
  funext i
  fin_cases i <;> rfl

theorem tripleEvent_card {s t u : α → Bool}
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) (a b c : K) :
    Fintype.card K ^ 3 * (wordEvent ![s, t, u] ![a, b, c]).card =
      Fintype.card (α × Bool → K) := by
  apply wordEvent_card
  convert oneHot_three_independent (K := K) hst hsu htu using 1
  funext i
  fin_cases i <;> rfl

/-- Two distinct edges always impose at least three independent hash tests
when the left and right vertex classes are disjoint. -/
theorem jointPair_card_le_cube {s t u v : α → Bool}
    (hst : s ≠ t) (hsv : s ≠ v) (htu : t ≠ u) (huv : u ≠ v)
    (hpair : (s, t) ≠ (u, v)) (a b : K) :
    Fintype.card K ^ 3 * (pairEvent s t a b ∩ pairEvent u v a b).card ≤
      Fintype.card (α × Bool → K) := by
  by_cases hsu : s = u
  · have htv : t ≠ v := by
      intro htv
      exact hpair (Prod.ext hsu htv)
    have hsub : pairEvent s t a b ∩ pairEvent u v a b ⊆
        wordEvent ![s, t, v] ![a, b, b] := by
      intro w hw
      simpa [wordEvent, Fin.forall_fin_succ] using
        And.intro ((Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2).1
          (And.intro ((Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2).2
            ((Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2).2)
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans_eq
      (tripleEvent_card hst hsv htv a b b)
  · have hsub : pairEvent s t a b ∩ pairEvent u v a b ⊆
        wordEvent ![s, t, u] ![a, b, a] := by
      intro w hw
      simpa [wordEvent, Fin.forall_fin_succ] using
        And.intro ((Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2).1
          (And.intro ((Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2).2
            ((Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2).1)
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans_eq
      (tripleEvent_card hst hsu htu a b a)

theorem jointPair_card_four {s t u v : α → Bool}
    (hst : s ≠ t) (hsu : s ≠ u) (hsv : s ≠ v)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v)
    (hm : ∃ i, (s i == t i) ≠ (u i == v i)) (a b : K) :
    Fintype.card K ^ 4 * (pairEvent s t a b ∩ pairEvent u v a b).card =
      Fintype.card (α × Bool → K) := by
  have he : pairEvent s t a b ∩ pairEvent u v a b =
      wordEvent ![s, t, u, v] ![a, b, a, b] := by
    ext w
    simp [pairEvent, wordEvent, Fin.forall_fin_succ, and_assoc]
  rw [he]
  apply wordEvent_card
  convert oneHot_four_independent (K := K) hst hsu hsv htu htv huv hm using 1
  funext i
  fin_cases i <;> rfl

theorem tripleEvent_probability {s t u : α → Bool}
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) (a b c : K) :
    eventProbability (wordEvent ![s, t, u] ![a, b, c]) =
      1 / (Fintype.card K : ℝ) ^ 3 := by
  apply wordEvent_probability
  convert oneHot_three_independent (K := K) hst hsu htu using 1
  funext i
  fin_cases i <;> rfl

theorem quadrupleEvent_probability {s t u v : α → Bool}
    (hst : s ≠ t) (hsu : s ≠ u) (hsv : s ≠ v)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v)
    (hm : ∃ i, (s i == t i) ≠ (u i == v i)) (a b c d : K) :
    eventProbability (wordEvent ![s, t, u, v] ![a, b, c, d]) =
      1 / (Fintype.card K : ℝ) ^ 4 := by
  apply wordEvent_probability
  convert oneHot_four_independent (K := K) hst hsu hsv htu htv huv hm using 1
  funext i
  fin_cases i <;> rfl

end WordEvents

section IncidenceCounting

variable {Ω E : Type*} [Fintype Ω] [Fintype E] [DecidableEq Ω]

/-- Number of represented edges in one weight assignment. -/
def incidenceCount (events : E → Finset Ω) (w : Ω) : ℕ :=
  (Finset.univ.filter (fun e => w ∈ events e)).card

theorem incidenceCount_eq_sum (events : E → Finset Ω) (w : Ω) :
    incidenceCount events w = ∑ e, if w ∈ events e then (1 : ℕ) else 0 := by
  unfold incidenceCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem sum_incidenceCount (events : E → Finset Ω) :
    (∑ w, incidenceCount events w) = ∑ e, (events e).card := by
  simp only [incidenceCount_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  simp

theorem incidenceCount_mono {events events' : E → Finset Ω}
    (h : ∀ e, events e ⊆ events' e) (w : Ω) :
    incidenceCount events w ≤ incidenceCount events' w := by
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, h e (Finset.mem_filter.mp he).2⟩

/-- Exact second-moment expansion over edge pairs, with no independence
assumption and no probabilistic approximation. -/
theorem sum_incidenceCount_sq (events : E → Finset Ω) :
    (∑ w, incidenceCount events w ^ 2) =
      ∑ e, ∑ f, (events e ∩ events f).card := by
  calc
    (∑ w, incidenceCount events w ^ 2) =
        ∑ w, ∑ e, ∑ f,
          if w ∈ events e ∧ w ∈ events f then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [incidenceCount_eq_sum, pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f hf
      by_cases he : w ∈ events e <;> by_cases hf : w ∈ events f <;> simp [he, hf]
    _ = ∑ e, ∑ f, ∑ w,
          if w ∈ events e ∧ w ∈ events f then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      exact Finset.sum_comm
    _ = ∑ e, ∑ f, (events e ∩ events f).card := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro f hf
      simp [← Finset.mem_inter]

end IncidenceCounting

section GraphMoments

variable {E : Type*} [Fintype E] [DecidableEq E]
variable [Fintype α] [DecidableEq α] [Field K] [Fintype K] [DecidableEq K]

def outputMask (left right : E → α → Bool) (e : E) : α → Bool :=
  fun i => left e i == right e i

def badPartners (left right : E → α → Bool) (e : E) : Finset E :=
  Finset.univ.filter (fun f => left e = left f ∨ right e = right f ∨
    outputMask left right e = outputMask left right f)

theorem badPartners_card_le (left right : E → α → Bool) (e : E) (Delta G : ℕ)
    (hL : (Finset.univ.filter (fun f => left e = left f)).card ≤ Delta)
    (hR : (Finset.univ.filter (fun f => right e = right f)).card ≤ Delta)
    (hG : (Finset.univ.filter (fun f =>
      outputMask left right e = outputMask left right f)).card ≤ G) :
    (badPartners left right e).card ≤ 2 * Delta + G := by
  have he : badPartners left right e =
      ((Finset.univ.filter (fun f => left e = left f)) ∪
        (Finset.univ.filter (fun f => right e = right f))) ∪
          (Finset.univ.filter (fun f => outputMask left right e = outputMask left right f)) := by
    ext f
    simp [badPartners, or_assoc]
  rw [he]
  have hu := Finset.card_union_le
    ((Finset.univ.filter (fun f => left e = left f)) ∪
      (Finset.univ.filter (fun f => right e = right f)))
    (Finset.univ.filter (fun f => outputMask left right e = outputMask left right f))
  have hv := Finset.card_union_le (Finset.univ.filter (fun f => left e = left f))
    (Finset.univ.filter (fun f => right e = right f))
  omega

/-- The raw first moment for a concrete finite graph of one-hot endpoints. -/
theorem raw_first_moment (left right : E → α → Bool)
    (hcross : ∀ e f, left e ≠ right f) (a b : K) :
    Fintype.card K ^ 2 *
        (∑ w, incidenceCount (fun e => pairEvent (left e) (right e) a b) w) =
      Fintype.card E * Fintype.card (α × Bool → K) := by
  rw [sum_incidenceCount, Finset.mul_sum]
  simp_rw [pairEvent_card (hcross _ _) a b]
  simp

theorem joint_pair_charge (left right : E → α → Bool)
    (hinj : Function.Injective (fun e => (left e, right e)))
    (hcross : ∀ e f, left e ≠ right f) (a b : K) (e f : E) :
    Fintype.card K ^ 4 *
        (pairEvent (left e) (right e) a b ∩ pairEvent (left f) (right f) a b).card ≤
      Fintype.card (α × Bool → K) *
        (1 + (if e = f then Fintype.card K ^ 2 else 0) +
          (if f ∈ badPartners left right e then Fintype.card K else 0)) := by
  by_cases hef : e = f
  · subst f
    have hc := pairEvent_card (hcross e e) a b
    have heq : Fintype.card K ^ 4 * (pairEvent (left e) (right e) a b).card =
        Fintype.card (α × Bool → K) * Fintype.card K ^ 2 := by
      calc
        _ = Fintype.card K ^ 2 *
            (Fintype.card K ^ 2 * (pairEvent (left e) (right e) a b).card) := by ring
        _ = _ := by rw [hc]; ring
    simp only [Finset.inter_self, ite_true, heq]
    apply Nat.mul_le_mul_left
    omega
  · have hpair : (left e, right e) ≠ (left f, right f) := fun h => hef (hinj h)
    by_cases hbad : f ∈ badPartners left right e
    · have hc := jointPair_card_le_cube (hcross e e) (hcross e f)
        (Ne.symm (hcross f e)) (hcross f f) hpair a b
      calc
        _ = Fintype.card K * (Fintype.card K ^ 3 *
            (pairEvent (left e) (right e) a b ∩ pairEvent (left f) (right f) a b).card) := by ring
        _ ≤ Fintype.card K * Fintype.card (α × Bool → K) := Nat.mul_le_mul_left _ hc
        _ ≤ _ := by
          simp only [if_neg hef, if_pos hbad, add_zero]
          rw [Nat.mul_comm (Fintype.card K)]
          exact Nat.mul_le_mul_left _ (by omega)
    · have hn : left e ≠ left f ∧ right e ≠ right f ∧
          outputMask left right e ≠ outputMask left right f := by
        simpa [badPartners, not_or] using hbad
      have hm : ∃ i, (left e i == right e i) ≠ (left f i == right f i) :=
        exists_coordinate_ne hn.2.2
      have hc := jointPair_card_four (hcross e e) hn.1 (hcross e f)
        (Ne.symm (hcross f e)) hn.2.1 (hcross f f) hm a b
      simp only [if_neg hef, if_neg hbad, add_zero, mul_one, hc]
      rfl

/-- Full second moment, derived by counting the exceptional partner classes.
`B` bounds the number of shared-endpoint or same-output partners per edge;
the local graph instantiation takes `B = 2*Delta + G`. -/
theorem raw_second_moment (left right : E → α → Bool)
    (hinj : Function.Injective (fun e => (left e, right e)))
    (hcross : ∀ e f, left e ≠ right f)
    (B : ℕ) (hB : ∀ e, (badPartners left right e).card ≤ B) (a b : K) :
    Fintype.card K ^ 4 *
        (∑ w, incidenceCount (fun e => pairEvent (left e) (right e) a b) w ^ 2) ≤
      Fintype.card (α × Bool → K) *
        (Fintype.card E * Fintype.card K ^ 2 + Fintype.card E ^ 2 +
          Fintype.card E * B * Fintype.card K) := by
  have hrow : ∀ e : E, (∑ f : E, Fintype.card K ^ 4 *
      (pairEvent (left e) (right e) a b ∩ pairEvent (left f) (right f) a b).card) ≤
      Fintype.card (α × Bool → K) * (Fintype.card E + Fintype.card K ^ 2 + B * Fintype.card K) := by
    intro e
    calc
      _ ≤ ∑ f : E, Fintype.card (α × Bool → K) *
          (1 + (if e = f then Fintype.card K ^ 2 else 0) +
            (if f ∈ badPartners left right e then Fintype.card K else 0)) :=
        Finset.sum_le_sum (fun f hf => joint_pair_charge left right hinj hcross a b e f)
      _ = Fintype.card (α × Bool → K) *
          (Fintype.card E + Fintype.card K ^ 2 + (badPartners left right e).card * Fintype.card K) := by
        rw [← Finset.mul_sum]
        congr 1
        simp [Finset.sum_add_distrib]
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hB e)) _
  calc
    _ = ∑ e : E, ∑ f : E, Fintype.card K ^ 4 *
        (pairEvent (left e) (right e) a b ∩ pairEvent (left f) (right f) a b).card := by
      rw [sum_incidenceCount_sq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      exact Finset.mul_sum ..
    _ ≤ ∑ _e : E, Fintype.card (α × Bool → K) *
        (Fintype.card E + Fintype.card K ^ 2 + B * Fintype.card K) :=
      Finset.sum_le_sum (fun e he => hrow e)
    _ = _ := by simp; ring

/-- The paper's coarse `5 lambda` raw second-moment bound follows from
explicit graph-size and exceptional-partner inequalities. -/
theorem raw_second_moment_five (left right : E → α → Bool)
    (hinj : Function.Injective (fun e => (left e, right e)))
    (hcross : ∀ e f, left e ≠ right f)
    (B : ℕ) (hB : ∀ e, (badPartners left right e).card ≤ B)
    (hBp : B ≤ 3 * Fintype.card K) (hEp : Fintype.card E ≤ Fintype.card K ^ 2)
    (a b : K) :
    Fintype.card K ^ 2 *
        (∑ w, incidenceCount (fun e => pairEvent (left e) (right e) a b) w ^ 2) ≤
      5 * Fintype.card E * Fintype.card (α × Bool → K) := by
  have hp : 0 < Fintype.card K ^ 2 := pow_pos Fintype.card_pos _
  have hs := raw_second_moment left right hinj hcross B hB a b
  have hE : Fintype.card E ^ 2 ≤ Fintype.card E * Fintype.card K ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left (Fintype.card E) hEp
  have hBB : Fintype.card E * B * Fintype.card K ≤
      3 * Fintype.card E * Fintype.card K ^ 2 := by
    have h := Nat.mul_le_mul_right (Fintype.card K)
      (Nat.mul_le_mul_left (Fintype.card E) hBp)
    convert h using 1 <;> ring
  have hs' : Fintype.card K ^ 4 *
      (∑ w, incidenceCount (fun e => pairEvent (left e) (right e) a b) w ^ 2) ≤
        Fintype.card (α × Bool → K) * (5 * Fintype.card E * Fintype.card K ^ 2) := by
    refine hs.trans (Nat.mul_le_mul_left _ ?_)
    nlinarith only [hE, hBB]
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card K ^ 2) ?_ hp
  convert hs' using 1 <;> ring

end GraphMoments

section SeparableTrimming

variable [Fintype α] [DecidableEq α] [Field K] [Fintype K] [DecidableEq K]

def bucketSize (vertices : Finset (α → Bool)) (w : α × Bool → K) (target : K) : ℕ :=
  (vertices.filter (fun s => hashValue w s = target)).card

def loadedPairMass (s t : α → Bool) (a b : K) (vertices : Finset (α → Bool)) : ℕ :=
  ∑ w ∈ pairEvent s t a b, bucketSize vertices w a

theorem sum_filtered_cards {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (P : X → Y → Prop) [DecidableRel P] :
    (∑ x ∈ A, (B.filter (P x)).card) =
      ∑ y ∈ B, (A.filter (fun x => P x y)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- Conditional bucket-load bound proved from actual three-word uniformity.
The right endpoint must be outside the entire left vertex class. -/
theorem loadedPairMass_bound {s t : α → Bool} (hst : s ≠ t) (a b : K)
    (vertices : Finset (α → Bool)) (hcross : ∀ u ∈ vertices, u ≠ t) :
    Fintype.card K ^ 3 * loadedPairMass s t a b vertices ≤
      (Fintype.card K + vertices.card) * Fintype.card (α × Bool → K) := by
  unfold loadedPairMass bucketSize
  rw [sum_filtered_cards, Finset.mul_sum]
  have hterm : ∀ u ∈ vertices, Fintype.card K ^ 3 *
      ((pairEvent s t a b).filter (fun w => hashValue w u = a)).card ≤
        Fintype.card (α × Bool → K) * (1 + if u = s then Fintype.card K else 0) := by
    intro u hu
    by_cases he : u = s
    · subst u
      have hfilter : (pairEvent s t a b).filter (fun w => hashValue w s = a) =
          pairEvent s t a b := by
        ext w
        constructor
        · intro hw
          exact (Finset.mem_filter.mp hw).1
        · intro hw
          exact Finset.mem_filter.mpr ⟨hw, (Finset.mem_filter.mp hw).2.1⟩
      rw [hfilter]
      have hc := pairEvent_card hst a b
      calc
        _ = Fintype.card K * (Fintype.card K ^ 2 * (pairEvent s t a b).card) := by ring
        _ = Fintype.card K * Fintype.card (α × Bool → K) := by rw [hc]
        _ ≤ _ := by
          simp only [ite_true]
          rw [Nat.mul_comm (Fintype.card K)]
          exact Nat.mul_le_mul_left _ (by omega)
    · have hfilter : (pairEvent s t a b).filter (fun w => hashValue w u = a) =
          wordEvent ![s, t, u] ![a, b, a] := by
        ext w
        simp [pairEvent, wordEvent, Fin.forall_fin_succ, and_assoc]
      rw [hfilter, tripleEvent_card hst (Ne.symm he) (Ne.symm (hcross u hu)) a b a]
      simp [he]
  calc
    _ ≤ ∑ u ∈ vertices, Fintype.card (α × Bool → K) *
        (1 + if u = s then Fintype.card K else 0) := Finset.sum_le_sum hterm
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      by_cases hs : s ∈ vertices
      · simp [hs, Nat.mul_comm, Nat.add_comm]
      · simp only [Finset.sum_const, smul_eq_mul, mul_one,
          Finset.sum_ite_eq', if_neg hs, add_zero]
        rw [Nat.mul_comm (Fintype.card (α × Bool → K))]
        exact Nat.mul_le_mul_right _ (by omega)

def heavyPairEvent (s t : α → Bool) (a b : K)
    (vertices : Finset (α → Bool)) (B : ℕ) : Finset (α × Bool → K) :=
  (pairEvent s t a b).filter (fun w => B < bucketSize vertices w a)

/-- Finite Markov counting, with the actual bucket cardinality. -/
theorem heavyPairEvent_markov (s t : α → Bool) (a b : K)
    (vertices : Finset (α → Bool)) (B : ℕ) :
    B * (heavyPairEvent s t a b vertices B).card ≤ loadedPairMass s t a b vertices := by
  calc
    _ = ∑ _w ∈ heavyPairEvent s t a b vertices B, B := by simp [Nat.mul_comm]
    _ ≤ ∑ w ∈ heavyPairEvent s t a b vertices B, bucketSize vertices w a := by
      apply Finset.sum_le_sum
      intro w hw
      exact (Finset.mem_filter.mp hw).2.le
    _ ≤ loadedPairMass s t a b vertices := by
      unfold loadedPairMass
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun w hw hnot => Nat.zero_le _)

/-- Discarding a bucket above the prescribed threshold loses at most a
quarter of each pair's raw representation mass, uniformly in the targets. -/
theorem heavyPairEvent_bound {s t : α → Bool} (hst : s ≠ t) (a b : K)
    (vertices : Finset (α → Bool)) (hcross : ∀ u ∈ vertices, u ≠ t)
    (B : ℕ) (hB : 4 * (Fintype.card K + vertices.card) ≤ B * Fintype.card K) :
    4 * Fintype.card K ^ 2 * (heavyPairEvent s t a b vertices B).card ≤
      Fintype.card (α × Bool → K) := by
  have hm := heavyPairEvent_markov s t a b vertices B
  have hl := loadedPairMass_bound hst a b vertices hcross
  have hp : 0 < Fintype.card K := Fintype.card_pos
  have hpos : 0 < B * Fintype.card K := lt_of_lt_of_le (by omega) hB
  apply Nat.le_of_mul_le_mul_left (c := B * Fintype.card K) ?_ hpos
  calc
    _ = 4 * (Fintype.card K ^ 3 *
        (B * (heavyPairEvent s t a b vertices B).card)) := by ring
    _ ≤ 4 * (Fintype.card K ^ 3 * loadedPairMass s t a b vertices) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ ≤ 4 * ((Fintype.card K + vertices.card) * Fintype.card (α × Bool → K)) :=
      Nat.mul_le_mul_left _ hl
    _ ≤ _ := by
      simpa only [Nat.mul_assoc] using
        Nat.mul_le_mul_right (Fintype.card (α × Bool → K)) hB

def trimmedPairEvent (s t : α → Bool) (a b : K)
    (leftVertices rightVertices : Finset (α → Bool)) (B : ℕ) :
    Finset (α × Bool → K) :=
  (pairEvent s t a b).filter (fun w =>
    bucketSize leftVertices w a ≤ B ∧ bucketSize rightVertices w b ≤ B)

theorem trimmedPairEvent_subset (s t : α → Bool) (a b : K)
    (leftVertices rightVertices : Finset (α → Bool)) (B : ℕ) :
    trimmedPairEvent s t a b leftVertices rightVertices B ⊆ pairEvent s t a b :=
  Finset.filter_subset ..

/-- Both separable masks retain at least half of every pair's raw mass. -/
theorem trimmedPairEvent_bound {s t : α → Bool} (hst : s ≠ t) (a b : K)
    (leftVertices rightVertices : Finset (α → Bool))
    (hL : ∀ u ∈ leftVertices, u ≠ t) (hR : ∀ u ∈ rightVertices, u ≠ s)
    (B : ℕ)
    (hBL : 4 * (Fintype.card K + leftVertices.card) ≤ B * Fintype.card K)
    (hBR : 4 * (Fintype.card K + rightVertices.card) ≤ B * Fintype.card K) :
    Fintype.card (α × Bool → K) ≤ 2 * Fintype.card K ^ 2 *
      (trimmedPairEvent s t a b leftVertices rightVertices B).card := by
  have hsub : pairEvent s t a b ⊆
      (trimmedPairEvent s t a b leftVertices rightVertices B ∪
        heavyPairEvent s t a b leftVertices B) ∪ heavyPairEvent t s b a rightVertices B := by
    intro w hw
    by_cases hl : bucketSize leftVertices w a ≤ B
    · by_cases hr : bucketSize rightVertices w b ≤ B
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hw, hl, hr⟩))
      · have hw' : w ∈ pairEvent t s b a := by simpa [pairEvent, and_comm] using hw
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw', by omega⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hw, by omega⟩))
  have hcard : (pairEvent s t a b).card ≤
      (trimmedPairEvent s t a b leftVertices rightVertices B).card +
        (heavyPairEvent s t a b leftVertices B).card +
          (heavyPairEvent t s b a rightVertices B).card := by
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have hraw := pairEvent_card hst a b
  have hleft := heavyPairEvent_bound hst a b leftVertices hL B hBL
  have hright := heavyPairEvent_bound (Ne.symm hst) b a rightVertices hR B hBR
  have hscaled := Nat.mul_le_mul_left (4 * Fintype.card K ^ 2) hcard
  nlinarith

end SeparableTrimming

section TrimmedGraphMoments

variable {E : Type*} [Fintype E] [DecidableEq E]
variable [Fintype α] [DecidableEq α] [Field K] [Fintype K] [DecidableEq K]

theorem trimmed_first_moment (left right : E → α → Bool)
    (hcross : ∀ e f, left e ≠ right f) (a b : K)
    (leftVertices rightVertices : Finset (α → Bool))
    (hL : ∀ e u, u ∈ leftVertices → u ≠ right e)
    (hR : ∀ e u, u ∈ rightVertices → u ≠ left e)
    (B : ℕ)
    (hBL : 4 * (Fintype.card K + leftVertices.card) ≤ B * Fintype.card K)
    (hBR : 4 * (Fintype.card K + rightVertices.card) ≤ B * Fintype.card K) :
    Fintype.card E * Fintype.card (α × Bool → K) ≤
      2 * Fintype.card K ^ 2 * (∑ w, incidenceCount
        (fun e => trimmedPairEvent (left e) (right e) a b leftVertices rightVertices B) w) := by
  rw [sum_incidenceCount, Finset.mul_sum]
  calc
    _ = ∑ _e : E, Fintype.card (α × Bool → K) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun e he =>
      trimmedPairEvent_bound (hcross e e) a b leftVertices rightVertices (hL e) (hR e) B hBL hBR)

theorem trimmed_second_moment (left right : E → α → Bool)
    (hinj : Function.Injective (fun e => (left e, right e)))
    (hcross : ∀ e f, left e ≠ right f)
    (Bbad : ℕ) (hB : ∀ e, (badPartners left right e).card ≤ Bbad)
    (hBp : Bbad ≤ 3 * Fintype.card K) (hEp : Fintype.card E ≤ Fintype.card K ^ 2)
    (a b : K) (leftVertices rightVertices : Finset (α → Bool)) (Bbucket : ℕ) :
    Fintype.card K ^ 2 * (∑ w, incidenceCount
        (fun e => trimmedPairEvent (left e) (right e) a b leftVertices rightVertices Bbucket) w ^ 2) ≤
      5 * Fintype.card E * Fintype.card (α × Bool → K) := by
  refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun w hw => ?_))).trans
    (raw_second_moment_five left right hinj hcross Bbad hB hBp hEp a b)
  exact Nat.pow_le_pow_left (incidenceCount_mono
    (fun e => trimmedPairEvent_subset (left e) (right e) a b leftVertices rightVertices Bbucket) w) 2

end TrimmedGraphMoments

end ThreeSum.HashFamily
end

section
/-! unit: Submission.ThreeSum.LocalGraph (from Submission/Submission/ThreeSum/LocalGraph.lean) -/

/-!
# The concrete local subset graph and its binary words

A left vertex has ones exactly on its `h`-subset.  A right vertex has zeros
exactly on its `h`-subset.  The endpoint maps, their separation, and the
equality mask are proved directly from finite-set membership.
-/

namespace ThreeSum.LocalGraph

variable {α : Type*} [DecidableEq α]

def leftWord (s : Finset α) : α → Bool := fun i => decide (i ∈ s)

def rightWord (v : Finset α) : α → Bool := fun i => decide (i ∉ v)

theorem leftWord_injective : Function.Injective (@leftWord α _) := by
  intro s t he
  ext i
  simpa only [leftWord, decide_eq_decide] using congrFun he i

theorem rightWord_injective : Function.Injective (@rightWord α _) := by
  intro s t he
  ext i
  have hi := congrFun he i
  simpa only [rightWord, decide_eq_decide, not_iff_not] using hi

theorem leftWord_eq_rightWord_iff [Fintype α] (s v : Finset α) :
    leftWord s = rightWord v ↔ s = Finset.univ \ v := by
  constructor
  · intro he
    ext i
    have hi := congrFun he i
    simpa only [leftWord, rightWord, decide_eq_decide, Finset.mem_sdiff,
      Finset.mem_univ, true_and] using hi
  · intro he
    subst s
    funext i
    simp only [leftWord, rightWord, Finset.mem_sdiff, Finset.mem_univ, true_and]

/-- With `2*h<L`, no left vertex word can equal any right vertex word, even
when the two vertices do not form an edge. -/
theorem leftWord_ne_rightWord {L h : ℕ} {s v : Finset (Fin L)}
    (hs : s.card = h) (hv : v.card = h) (hsep : 2 * h < L) :
    leftWord s ≠ rightWord v := by
  intro he
  have hc := congrArg Finset.card ((leftWord_eq_rightWord_iff s v).mp he)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ v)] at hc
  simp only [Finset.card_univ, Fintype.card_fin, hs, hv] at hc
  omega

/-- The equality mask is true exactly on the union of the disjoint endpoint
subsets. This identifies the exceptional four-word hash fibers. -/
theorem equalityMask_eq_union {s v : Finset α} (hd : Disjoint s v) :
    (fun i => leftWord s i == rightWord v i) = leftWord (s ∪ v) := by
  funext i
  have hnot := Finset.disjoint_left.mp hd
  by_cases hs : i ∈ s <;> by_cases hv : i ∈ v <;>
    simp_all [leftWord, rightWord]

theorem equalityMask_eq_iff_union_eq {s v s' v' : Finset α}
    (hd : Disjoint s v) (hd' : Disjoint s' v') :
    (fun i => leftWord s i == rightWord v i) =
        (fun i => leftWord s' i == rightWord v' i) ↔ s ∪ v = s' ∪ v' := by
  rw [equalityMask_eq_union hd, equalityMask_eq_union hd']
  exact leftWord_injective.eq_iff

section ConcreteGraph

open LayerCounts

/-- The enumerated ordered pairs of disjoint `h`-subsets are the edge type. -/
abbrev Edge (L h : ℕ) := {p // p ∈ edgeSet L h}

variable {L h : ℕ}

def left (e : Edge L h) : Fin L → Bool := leftWord e.val.1

def right (e : Edge L h) : Fin L → Bool := rightWord e.val.2

def output (e : Edge L h) : Finset (Fin L) := e.val.1 ∪ e.val.2

def equalityMask (e : Edge L h) : Fin L → Bool := fun i => left e i == right e i

theorem edge_data (e : Edge L h) :
    e.val.1.card = h ∧ e.val.2.card = h ∧ Disjoint e.val.1 e.val.2 :=
  mem_edgeSet.mp e.property

theorem output_card (e : Edge L h) : (output e).card = 2 * h := by
  rw [output, Finset.card_union_of_disjoint (edge_data e).2.2,
    (edge_data e).1, (edge_data e).2.1]
  omega

theorem endpoint_injective :
    Function.Injective (fun e : Edge L h => (left e, right e)) := by
  intro e f he
  apply Subtype.ext
  exact Prod.ext (leftWord_injective (congrArg Prod.fst he))
    (rightWord_injective (congrArg Prod.snd he))

theorem cross_separated (hsep : 2 * h < L) (e f : Edge L h) : left e ≠ right f :=
  leftWord_ne_rightWord (edge_data e).1 (edge_data f).2.1 hsep

theorem equalityMask_eq_output (e : Edge L h) :
    equalityMask e = leftWord (output e) :=
  equalityMask_eq_union (edge_data e).2.2

theorem equalityMask_eq_iff (e f : Edge L h) :
    equalityMask e = equalityMask f ↔ output e = output f := by
  rw [equalityMask_eq_output, equalityMask_eq_output]
  exact leftWord_injective.eq_iff

def leftVertices (L h : ℕ) : Finset (Fin L → Bool) :=
  (vertices L h).image leftWord

def rightVertices (L h : ℕ) : Finset (Fin L → Bool) :=
  (vertices L h).image rightWord

theorem leftVertices_card (L h : ℕ) : (leftVertices L h).card = L.choose h := by
  rw [leftVertices, Finset.card_image_of_injective _ leftWord_injective, vertices_card]

theorem rightVertices_card (L h : ℕ) : (rightVertices L h).card = L.choose h := by
  rw [rightVertices, Finset.card_image_of_injective _ rightWord_injective, vertices_card]

theorem left_mem_vertices (e : Edge L h) : left e ∈ leftVertices L h :=
  Finset.mem_image.mpr ⟨e.val.1, mem_vertices.mpr (edge_data e).1, rfl⟩

theorem right_mem_vertices (e : Edge L h) : right e ∈ rightVertices L h :=
  Finset.mem_image.mpr ⟨e.val.2, mem_vertices.mpr (edge_data e).2.1, rfl⟩

theorem vertex_sets_separated (hsep : 2 * h < L)
    (s : Fin L → Bool) (hs : s ∈ leftVertices L h)
    (t : Fin L → Bool) (ht : t ∈ rightVertices L h) : s ≠ t := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp ht
  exact leftWord_ne_rightWord (mem_vertices.mp hS) (mem_vertices.mp hV) hsep

/-- Transfer counts in a finite subtype to counts in its actual enumerated
domain. This lemma introduces no larger sample space. -/
theorem subtype_filter_card {β : Type*} [DecidableEq β] (s : Finset β)
    (p : β → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun e : s => p e.val)).card = (s.filter p).card := by
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    exact Finset.mem_filter.mpr ⟨e.property, (Finset.mem_filter.mp he).2⟩
  · intro e _ f _ he
    exact Subtype.ext he
  · intro x hx
    refine ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩

theorem edge_card (L h : ℕ) :
    Fintype.card (Edge L h) = L.choose (2 * h) * (2 * h).choose h := by
  rw [Fintype.card_coe, edgeSet_card]

/-- Every endpoint has exactly the combinatorial degree, expressed on the
edge subtype used by the finite hash experiment. -/
theorem left_fiber_card (e : Edge L h) :
    (Finset.univ.filter (fun f : Edge L h => left f = left e)).card =
      (L - h).choose h := by
  simp only [left, leftWord_injective.eq_iff]
  exact (subtype_filter_card (edgeSet L h) (fun p => p.1 = e.val.1)).trans
    (leftFiber_card e.val.1 (edge_data e).1)

theorem right_fiber_card (e : Edge L h) :
    (Finset.univ.filter (fun f : Edge L h => right f = right e)).card =
      (L - h).choose h := by
  simp only [right, rightWord_injective.eq_iff]
  exact (subtype_filter_card (edgeSet L h) (fun p => p.2 = e.val.2)).trans
    (rightFiber_card e.val.2 (edge_data e).2.1)

/-- The exceptional equality-mask group has exactly one edge for each
`h`-subset of its `2*h` output coordinates. -/
theorem equalityMask_fiber_card (e : Edge L h) :
    (Finset.univ.filter (fun f : Edge L h => equalityMask f = equalityMask e)).card =
      (2 * h).choose h := by
  simp only [equalityMask_eq_iff, output]
  exact (subtype_filter_card (edgeSet L h) (fun p => p.1 ∪ p.2 = e.val.1 ∪ e.val.2)).trans
    (unionFiber_card (output e) (output_card e))

theorem endpoint_fiber_bounds (e : Edge L h) :
    (Finset.univ.filter (fun f : Edge L h => left f = left e)).card ≤
        (L - h).choose h ∧
      (Finset.univ.filter (fun f : Edge L h => right f = right e)).card ≤
        (L - h).choose h := by
  exact ⟨(left_fiber_card e).le, (right_fiber_card e).le⟩

theorem mask_fiber_bound (e : Edge L h) :
    (Finset.univ.filter (fun f : Edge L h =>
      (fun i => left f i == right f i) = (fun i => left e i == right e i))).card ≤
      (2 * h).choose h :=
  (equalityMask_fiber_card e).le

end ConcreteGraph

end ThreeSum.LocalGraph
end

section
/-! unit: Submission.ThreeSum.Cover (from Submission/Submission/ThreeSum/Cover.lean) -/

/-!
# Finite cover bounds

Finite, exact lemmas for the second-moment argument, deterministic averaging,
and composition used in the proposed construction.  A hypothesis about a
particular local hash family is a mathematical obligation, not an asserted
implementation or running-time theorem.
-/

namespace ThreeSum.Cover

open Finset
open scoped BigOperators

/-- Cauchy--Schwarz with the cardinality of the actual support. -/
theorem support_cauchy {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    (∑ ω, f ω) ^ 2 ≤
      ((univ.filter fun ω => f ω ≠ 0).card : ℝ) * ∑ ω, (f ω) ^ 2 := by
  classical
  let s := univ.filter fun ω => f ω ≠ 0
  have hsum : ∑ ω ∈ s, f ω = ∑ ω, f ω := by
    simp only [s, sum_filter]
    apply sum_congr rfl
    intro ω _
    split_ifs with h
    · rfl
    · simp_all
  have hsq : ∑ ω ∈ s, (f ω) ^ 2 = ∑ ω, (f ω) ^ 2 := by
    simp only [s, sum_filter]
    apply sum_congr rfl
    intro ω _
    split_ifs with h
    · rfl
    · simp_all
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  rw [hsum, hsq] at h
  exact h

/-- The trimmed second-moment estimate, without division or probabilities.
If the first moment is at least lambda/2 and the second at most 5 lambda,
at least a lambda/20 fraction of the finite sample space is nonzero. -/
theorem trimmed_support_lower {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hfirst : lam * Fintype.card Ω / 2 ≤ ∑ ω, f ω)
    (hsecond : (∑ ω, (f ω) ^ 2) ≤ 5 * lam * Fintype.card Ω) :
    lam * Fintype.card Ω ≤
      20 * ((univ.filter fun ω => f ω ≠ 0).card : ℝ) := by
  classical
  have hN : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos
  have hL : 0 < lam * Fintype.card Ω := mul_pos hlam hN
  have hc : (0 : ℝ) ≤ (univ.filter fun ω => f ω ≠ 0).card := by positivity
  have hS : 0 ≤ ∑ ω, f ω := le_trans (by positivity) hfirst
  have hsq := support_cauchy f
  have hup := mul_le_mul_of_nonneg_left hsecond hc
  have hlo : (lam * Fintype.card Ω) ^ 2 ≤ 4 * (∑ ω, f ω) ^ 2 := by
    nlinarith
  nlinarith

/-- The explicit 1/(320(mu+1)) support fraction used for a microblock. -/
theorem trimmed_support_fraction {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (mu : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hlower : 1 ≤ 16 * (mu + 1 : ℝ) * lam)
    (hfirst : lam * Fintype.card Ω / 2 ≤ ∑ ω, f ω)
    (hsecond : (∑ ω, (f ω) ^ 2) ≤ 5 * lam * Fintype.card Ω) :
    (Fintype.card Ω : ℝ) ≤
      320 * (mu + 1 : ℝ) * ((univ.filter fun ω => f ω ≠ 0).card : ℝ) := by
  classical
  have h := trimmed_support_lower f hlam hfirst hsecond
  have h₁ := mul_le_mul_of_nonneg_right hlower
    (show (0 : ℝ) ≤ Fintype.card Ω by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h
    (show (0 : ℝ) ≤ 16 * (mu + 1 : ℝ) by positivity)
  nlinarith

/-- Exact double counting of the incidence relation. -/
theorem incidence_card_sum {Ω U : Type*} [Fintype Ω] [DecidableEq U]
    (targets : Finset U) (covers : Ω → U → Prop)
    [DecidableRel covers] :
    (∑ ω, (targets.filter (covers ω)).card) =
      ∑ u ∈ targets, (univ.filter fun ω => covers ω u).card := by
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]

/-- A finite positive average produces a deterministic good choice. -/
theorem exists_good_cover {Ω U : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq U] (targets : Finset U) (covers : Ω → U → Prop)
    [DecidableRel covers] (a : ℕ)
    (hfrequency : ∀ u ∈ targets,
      Fintype.card Ω ≤ a * (univ.filter fun ω => covers ω u).card) :
    ∃ ω, targets.card ≤ a * (targets.filter (covers ω)).card := by
  by_contra! hnone
  have hlow := sum_le_sum hfrequency
  have hhigh : (∑ ω, a * (targets.filter (covers ω)).card) <
      ∑ _ω : Ω, targets.card := by
    exact sum_lt_sum_of_nonempty (by simp) (by simpa using hnone)
  simp only [sum_const, nsmul_eq_mul, card_univ, ← mul_sum] at hlow hhigh
  rw [incidence_card_sum targets covers] at hhigh
  nlinarith

/-- An exact survivor recurrence after choosing a good map. -/
theorem survivor_step {U : Type*} [DecidableEq U]
    (targets : Finset U) (covers : U → Prop) [DecidablePred covers]
    (a : ℕ) (ha : 0 < a)
    (hgood : targets.card ≤ a * (targets.filter covers).card) :
    a * (targets.filter fun u => ¬ covers u).card ≤ (a - 1) * targets.card := by
  have hc := card_filter_add_card_filter_not (s := targets) (p := covers)
  have ha' : a - 1 + 1 = a := by omega
  nlinarith

end ThreeSum.Cover
end

section
/-! unit: Submission.ThreeSum.Greedy (from Submission/Submission/ThreeSum/Greedy.lean) -/

/-! # An executable finite greedy cover and its logarithmic length bound -/

namespace ThreeSum.Cover

open Finset
open scoped BigOperators

variable {Ω U : Type*} [Inhabited Ω] [DecidableEq U]

/-- Exhaustive finite search, breaking ties by the order of the input list. -/
def selectMap (maps : List Ω) (covers : Ω → U → Prop) [DecidableRel covers]
    (targets : Finset U) : Ω :=
  (maps.argmax fun ω => (targets.filter (covers ω)).card).getD default

theorem selectMap_mem (maps : List Ω) (hne : maps ≠ [])
    (covers : Ω → U → Prop) [DecidableRel covers] (targets : Finset U) :
    selectMap maps covers targets ∈ maps := by
  unfold selectMap
  cases h : maps.argmax (fun ω => (targets.filter (covers ω)).card) with
  | none => exact False.elim (hne (List.argmax_eq_none.mp h))
  | some ω =>
    simp only [Option.getD_some]
    exact List.argmax_mem (f := fun ω => (targets.filter (covers ω)).card)
      (by simpa only [Option.mem_def] using h)

theorem selectMap_max (maps : List Ω) (covers : Ω → U → Prop)
    [DecidableRel covers] (targets : Finset U) {ω : Ω} (hω : ω ∈ maps) :
    (targets.filter (covers ω)).card ≤
      (targets.filter (covers (selectMap maps covers targets))).card := by
  unfold selectMap
  cases h : maps.argmax (fun ω => (targets.filter (covers ω)).card) with
  | none => have := List.argmax_eq_none.mp h; simp_all
  | some v =>
    simp only [Option.getD_some]
    exact List.le_of_mem_argmax (f := fun ω => (targets.filter (covers ω)).card)
      hω (by simpa only [Option.mem_def] using h)

def greedyState (maps : List Ω) (covers : Ω → U → Prop) [DecidableRel covers]
    (targets : Finset U) : ℕ → Finset U
  | 0 => targets
  | t + 1 =>
    let old := greedyState maps covers targets t
    old.filter fun u => ¬ covers (selectMap maps covers old) u

def greedyChoices (maps : List Ω) (covers : Ω → U → Prop) [DecidableRel covers]
    (targets : Finset U) : ℕ → List Ω
  | 0 => []
  | t + 1 => greedyChoices maps covers targets t ++
      [selectMap maps covers (greedyState maps covers targets t)]

theorem greedyChoices_length (maps : List Ω) (covers : Ω → U → Prop)
    [DecidableRel covers] (targets : Finset U) (t : ℕ) :
    (greedyChoices maps covers targets t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [greedyChoices, ih]

theorem greedyState_spec (maps : List Ω) (covers : Ω → U → Prop)
    [DecidableRel covers] (targets : Finset U) (t : ℕ) (u : U) :
    u ∈ greedyState maps covers targets t ↔
      u ∈ targets ∧ ∀ ω ∈ greedyChoices maps covers targets t, ¬ covers ω u := by
  induction t with
  | zero => simp [greedyState, greedyChoices]
  | succ t ih =>
    simp only [greedyState, mem_filter, greedyChoices, List.mem_append, List.mem_singleton, ih]
    aesop

theorem greedyState_subset (maps : List Ω) (covers : Ω → U → Prop)
    [DecidableRel covers] (targets : Finset U) (t : ℕ) :
    greedyState maps covers targets t ⊆ targets := by
  intro u hu
  exact ((greedyState_spec maps covers targets t u).mp hu).1

theorem greedyState_contract [Fintype Ω] (maps : List Ω)
    (hall : ∀ ω, ω ∈ maps) (covers : Ω → U → Prop) [DecidableRel covers]
    (targets : Finset U) (a : ℕ) (ha : 0 < a)
    (hfrequency : ∀ u ∈ targets,
      Fintype.card Ω ≤ a * (univ.filter fun ω => covers ω u).card) (t : ℕ) :
    a * (greedyState maps covers targets (t + 1)).card ≤
      (a - 1) * (greedyState maps covers targets t).card := by
  let old := greedyState maps covers targets t
  have hfreq : ∀ u ∈ old,
      Fintype.card Ω ≤ a * (univ.filter fun ω => covers ω u).card := by
    intro u hu
    exact hfrequency u (greedyState_subset maps covers targets t hu)
  obtain ⟨ω, hω⟩ := exists_good_cover old covers a hfreq
  have hbest := selectMap_max maps covers old (hall ω)
  exact survivor_step old (covers (selectMap maps covers old)) a ha
    (hω.trans (Nat.mul_le_mul_left a hbest))

/-- The exact geometric recurrence, with all denominators cleared. -/
theorem greedyState_geometric [Fintype Ω] (maps : List Ω)
    (hall : ∀ ω, ω ∈ maps) (covers : Ω → U → Prop) [DecidableRel covers]
    (targets : Finset U) (a : ℕ) (ha : 0 < a)
    (hfrequency : ∀ u ∈ targets,
      Fintype.card Ω ≤ a * (univ.filter fun ω => covers ω u).card) (t : ℕ) :
    a ^ t * (greedyState maps covers targets t).card ≤ (a - 1) ^ t * targets.card := by
  induction t with
  | zero => simp [greedyState]
  | succ t ih =>
    have hs := greedyState_contract maps hall covers targets a ha hfrequency t
    calc
      a ^ (t + 1) * (greedyState maps covers targets (t + 1)).card =
          a ^ t * (a * (greedyState maps covers targets (t + 1)).card) := by ring
      _ ≤ a ^ t * ((a - 1) * (greedyState maps covers targets t).card) :=
        Nat.mul_le_mul_left _ hs
      _ = (a - 1) * (a ^ t * (greedyState maps covers targets t).card) := by ring
      _ ≤ (a - 1) * ((a - 1) ^ t * targets.card) := Nat.mul_le_mul_left _ ih
      _ = (a - 1) ^ (t + 1) * targets.card := by ring

/-- Each block of a iterations shrinks the geometric upper bound by 1/2. -/
theorem half_power_bound (a : ℕ) (ha : 0 < a) : 2 * (a - 1) ^ a ≤ a ^ a := by
  have hae : a - 1 + 1 = a := by omega
  have h := pow_add_mul_le_add_pow (a := a - 1) (b := 1)
    (Nat.zero_le _) (Nat.zero_le _) a
  simp only [hae, mul_one] at h
  have hpow : (a - 1) ^ a = (a - 1) ^ (a - 1) * (a - 1) := by
    calc
      (a - 1) ^ a = (a - 1) ^ ((a - 1) + 1) := congrArg ((a - 1) ^ ·) hae.symm
      _ = (a - 1) ^ (a - 1) * (a - 1) := pow_succ _ _
  have hm := Nat.mul_le_mul_left ((a - 1) ^ (a - 1)) (Nat.sub_le a 1)
  nlinarith

theorem greedyState_blocks [Fintype Ω] (maps : List Ω)
    (hall : ∀ ω, ω ∈ maps) (covers : Ω → U → Prop) [DecidableRel covers]
    (targets : Finset U) (a : ℕ) (ha : 1 < a)
    (hfrequency : ∀ u ∈ targets,
      Fintype.card Ω ≤ a * (univ.filter fun ω => covers ω u).card) (k : ℕ) :
    2 ^ k * (greedyState maps covers targets (a * k)).card ≤ targets.card := by
  have ha0 : 0 < a := by omega
  have hgeom := greedyState_geometric maps hall covers targets a ha0 hfrequency (a * k)
  have hhalf := Nat.pow_le_pow_left (half_power_bound a ha0) k
  simp only [mul_pow, ← pow_mul] at hhalf
  have hpos : 0 < (a - 1) ^ (a * k) := Nat.pow_pos (by omega)
  have hm := Nat.mul_le_mul_right (greedyState maps covers targets (a * k)).card hhalf
  nlinarith

/-- The implemented greedy list covers every target within
a*(floor(log2(number of targets))+1) maps. -/
theorem greedy_cover [Fintype Ω] (maps : List Ω)
    (hall : ∀ ω, ω ∈ maps) (covers : Ω → U → Prop) [DecidableRel covers]
    (targets : Finset U) (a : ℕ) (ha : 1 < a)
    (hfrequency : ∀ u ∈ targets,
      Fintype.card Ω ≤ a * (univ.filter fun ω => covers ω u).card) :
    ∀ u ∈ targets,
      ∃ ω ∈ greedyChoices maps covers targets (a * (Nat.log2 targets.card + 1)),
        covers ω u := by
  have hblocks := greedyState_blocks maps hall covers targets a ha hfrequency
    (Nat.log2 targets.card + 1)
  have hlog := Nat.lt_log2_self (n := targets.card)
  have hzero : (greedyState maps covers targets (a * (Nat.log2 targets.card + 1))).card = 0 := by
    by_contra hn
    have hp : 1 ≤ (greedyState maps covers targets (a * (Nat.log2 targets.card + 1))).card := by omega
    have hm := Nat.mul_le_mul_left (2 ^ (Nat.log2 targets.card + 1)) hp
    nlinarith
  intro u hu
  by_contra! hnone
  have hmem := (greedyState_spec maps covers targets _ u).mpr ⟨hu, hnone⟩
  simpa [card_eq_zero.mp hzero] using hmem

end ThreeSum.Cover
end

section
/-! unit: Submission.ThreeSum.LocalHashMoments (from Submission/Submission/ThreeSum/LocalHashMoments.lean) -/

/-!
# Actual local one-hot covers

This module instantiates the hash moment and separable trimming proofs with
the disjoint-subset graph. The sample space consists of all assignments to
the two actual symbols at every coordinate. The resulting deterministic
greedy schedule covers every ordered field target, including equal targets.
-/

namespace ThreeSum.LocalHashMoments

open Finset
open scoped BigOperators

open LocalGraph LocalCoverBounds

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {L h : ℕ}

abbrev Weight (L : ℕ) (K : Type*) := Fin L × Bool → K

/-- Exact light-bucket threshold, with integer rounding built in. -/
def bucketBound (L h p : ℕ) : ℕ := bucketCap (vertexCount L h) p

theorem bucketBound_threshold (L h p : ℕ) (hp : 0 < p) :
    4 * (p + vertexCount L h) ≤ bucketBound L h p * p := by
  exact bucketCap_threshold hp

/-- The number of represented edges after retaining both endpoint buckets. -/
def hitCount (L h : ℕ) (B : ℕ) (w : Weight L K) (target : K × K) : ℕ :=
  HashFamily.incidenceCount (fun e : Edge L h =>
    HashFamily.trimmedPairEvent (left e) (right e) target.1 target.2
      (leftVertices L h) (rightVertices L h) B) w

def Covers (L h : ℕ) (B : ℕ) (w : Weight L K) (target : K × K) : Prop :=
  hitCount L h B w target ≠ 0

instance instDecidableCovers (L h B : ℕ) :
    DecidableRel (Covers (K := K) L h B) := fun _ _ =>
  inferInstanceAs (Decidable (_ ≠ (0 : ℕ)))

theorem bad_partner_bound (e : Edge L h) :
    (HashFamily.badPartners left right e).card ≤ 2 * degree L h + groupSize h := by
  apply HashFamily.badPartners_card_le
  · simpa only [eq_comm, degree] using (endpoint_fiber_bounds e).1
  · simpa only [eq_comm, degree] using (endpoint_fiber_bounds e).2
  · change (univ.filter (fun f : Edge L h =>
      (fun i => left e i == right e i) = (fun i => left f i == right f i))).card ≤
      (2 * h).choose h
    simpa only [eq_comm] using mask_fiber_bound e

theorem first_moment (hsep : 2 * h < L) (target : K × K) :
    Fintype.card (Edge L h) * Fintype.card (Weight L K) ≤
      2 * Fintype.card K ^ 2 *
        ∑ w, hitCount L h (bucketBound L h (Fintype.card K)) w target := by
  apply HashFamily.trimmed_first_moment left right (cross_separated hsep)
  · intro e u hu
    exact vertex_sets_separated hsep u hu (right e) (right_mem_vertices e)
  · intro e u hu
    exact Ne.symm (vertex_sets_separated hsep (left e) (left_mem_vertices e) u hu)
  · simpa only [leftVertices_card, vertexCount] using
      bucketBound_threshold L h (Fintype.card K) Fintype.card_pos
  · simpa only [rightVertices_card, vertexCount] using
      bucketBound_threshold L h (Fintype.card K) Fintype.card_pos

theorem second_moment (hsep : 2 * h < L)
    (hDelta : degree L h ≤ Fintype.card K)
    (hG : groupSize h ≤ Fintype.card K)
    (hE : outputCount L h * groupSize h ≤ Fintype.card K ^ 2)
    (target : K × K) (B : ℕ) :
    Fintype.card K ^ 2 * (∑ w, hitCount L h B w target ^ 2) ≤
      5 * Fintype.card (Edge L h) * Fintype.card (Weight L K) := by
  apply HashFamily.trimmed_second_moment left right endpoint_injective
    (cross_separated hsep) (2 * degree L h + groupSize h) bad_partner_bound
  · omega
  · simpa only [edge_card, outputCount, groupSize] using hE

theorem first_moment_real (hsep : 2 * h < L) (target : K × K) :
    mean L h (Fintype.card K) * Fintype.card (Weight L K) / 2 ≤
      ∑ w, (hitCount L h (bucketBound L h (Fintype.card K)) w target : ℝ) := by
  have hm := first_moment (K := K) hsep target
  have hp : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have he : (Fintype.card (Edge L h) : ℝ) =
      (outputCount L h : ℝ) * groupSize h := by
    exact_mod_cast edge_card L h
  have hmR : (Fintype.card (Edge L h) : ℝ) * Fintype.card (Weight L K) ≤
      2 * (Fintype.card K : ℝ) ^ 2 *
        ∑ w, (hitCount L h (bucketBound L h (Fintype.card K)) w target : ℝ) := by
    exact_mod_cast hm
  rw [he] at hmR
  unfold mean
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hp 2)).mpr
  nlinarith

theorem second_moment_real (hsep : 2 * h < L)
    (hDelta : degree L h ≤ Fintype.card K)
    (hG : groupSize h ≤ Fintype.card K)
    (hE : outputCount L h * groupSize h ≤ Fintype.card K ^ 2)
    (target : K × K) (B : ℕ) :
    (∑ w, (hitCount L h B w target : ℝ) ^ 2) ≤
      5 * mean L h (Fintype.card K) * Fintype.card (Weight L K) := by
  have hm := second_moment (K := K) hsep hDelta hG hE target B
  have hp : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hmR : (Fintype.card K : ℝ) ^ 2 *
        (∑ w, (hitCount L h B w target : ℝ) ^ 2) ≤
      5 * (Fintype.card (Edge L h) : ℝ) * Fintype.card (Weight L K) := by
    exact_mod_cast hm
  have he : (Fintype.card (Edge L h) : ℝ) =
      (outputCount L h : ℝ) * groupSize h := by
    exact_mod_cast edge_card L h
  rw [he] at hmR
  calc
    _ ≤ (5 * ((outputCount L h : ℝ) * groupSize h) *
        Fintype.card (Weight L K)) / (Fintype.card K : ℝ) ^ 2 := by
      apply (le_div_iff₀ (pow_pos hp 2)).mpr
      nlinarith
    _ = _ := by unfold mean; ring

/-- Every target is covered by a polynomial fraction of the actual weight
assignments. All probabilistic premises are discharged by counting the
one-hot hashes on the concrete graph. -/
theorem cover_frequency (hsep : 2 * h < L)
    (hDelta : degree L h ≤ Fintype.card K)
    (hG : groupSize h ≤ Fintype.card K)
    (hE : outputCount L h * groupSize h ≤ Fintype.card K ^ 2)
    (hupper : Fintype.card K ^ 2 ≤ 16 * (outputCount L h * 2 ^ (2 * h)))
    (target : K × K) :
    Fintype.card (Weight L K) ≤ 320 * (2 * h + 1) *
      (univ.filter fun w => Covers L h (bucketBound L h (Fintype.card K)) w target).card := by
  have hl := mean_lower (Nat.le_of_lt hsep) (p := Fintype.card K)
    Fintype.card_pos hupper
  have hm : 0 < mean L h (Fintype.card K) :=
    mean_positive (Nat.le_of_lt hsep) Fintype.card_pos
  have hscale : 1 ≤ 16 * (2 * h + 1 : ℝ) * mean L h (Fintype.card K) := by
    have hd : (0 : ℝ) < 16 * (2 * (h : ℝ) + 1) := by positivity
    have ht := (div_le_iff₀ hd).mp hl
    nlinarith
  have hs := Cover.trimmed_support_fraction
    (fun w => (hitCount L h (bucketBound L h (Fintype.card K)) w target : ℝ))
    (2 * h) hm (by simpa using hscale)
    (first_moment_real hsep target)
    (second_moment_real hsep hDelta hG hE target _)
  have hf : (univ.filter fun w =>
      (hitCount L h (bucketBound L h (Fintype.card K)) w target : ℝ) ≠ 0) =
      (univ.filter fun w => Covers L h (bucketBound L h (Fintype.card K)) w target) := by
    apply Finset.filter_congr
    intro w hw
    change (hitCount L h (bucketBound L h (Fintype.card K)) w target : ℝ) ≠ 0 ↔
      hitCount L h (bucketBound L h (Fintype.card K)) w target ≠ 0
    exact Nat.cast_ne_zero
  rw [hf] at hs
  exact_mod_cast hs

/-- Each retained target has at most `B^2` graph representations. This is an
actual endpoint injection into two light buckets, not a moment bound. -/
theorem hitCount_cap (B : ℕ) (w : Weight L K) (target : K × K) :
    hitCount L h B w target ≤ B ^ 2 := by
  classical
  let F : Finset (Edge L h) := univ.filter (fun e => w ∈
    HashFamily.trimmedPairEvent (left e) (right e) target.1 target.2
      (leftVertices L h) (rightVertices L h) B)
  change F.card ≤ B ^ 2
  by_cases hz : F.card = 0
  · simp only [hz, Nat.zero_le]
  have hn : F.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨e, he⟩ := hn
  have hlight : HashFamily.bucketSize (leftVertices L h) w target.1 ≤ B ∧
      HashFamily.bucketSize (rightVertices L h) w target.2 ≤ B :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2
  let VL := (leftVertices L h).filter (fun s => HashFamily.hashValue w s = target.1)
  let VR := (rightVertices L h).filter (fun s => HashFamily.hashValue w s = target.2)
  have hcount : F.card ≤ (VL ×ˢ VR).card := by
    apply Finset.card_le_card_of_injOn (fun e : Edge L h => (left e, right e))
    · intro f hf
      have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).2).1
      have hv : HashFamily.hashValue w (left f) = target.1 ∧
          HashFamily.hashValue w (right f) = target.2 := (Finset.mem_filter.mp hh).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨left_mem_vertices f, hv.1⟩,
         Finset.mem_filter.mpr ⟨right_mem_vertices f, hv.2⟩⟩
    · intro e he f hf hef
      exact endpoint_injective hef
  calc
    F.card ≤ VL.card * VR.card := by simpa only [Finset.card_product] using hcount
    _ ≤ B * B := Nat.mul_le_mul hlight.1 hlight.2
    _ = B ^ 2 := by rw [pow_two]

instance weightInhabited : Inhabited (Weight L K) := ⟨fun _ => 0⟩

def coordinates (L : ℕ) : List (Fin L × Bool) :=
  (List.finRange L).flatMap (fun i => [(i, false), (i, true)])

theorem mem_coordinates (i : Fin L × Bool) : i ∈ coordinates L := by
  obtain ⟨i, b⟩ := i
  cases b <;> simp [coordinates]

/-- Explicit list enumeration; it does not use the noncomputable choice of
an ordering of a `Finset`. -/
def allWeights (L : ℕ) (values : List K) : List (Weight L K) :=
  (List.pi (coordinates L) (fun _ => values)).map
    (fun f i => f i (mem_coordinates i))

theorem mem_allWeights (values : List K) (hvalues : ∀ x, x ∈ values)
    (w : Weight L K) : w ∈ allWeights L values := by
  apply List.mem_map.mpr
  refine ⟨(fun i _ => w i), ?_, rfl⟩
  exact (List.mem_pi _ _).mpr (fun i hi => hvalues (w i))

def scheduleLength (h p : ℕ) : ℕ :=
  320 * (2 * h + 1) * (Nat.log2 (p ^ 2) + 1)

/-- Exhaustive argmax selection with a fully specified finite stopping time. -/
def schedule (L h : ℕ) (values : List K) :
    List (Weight L K) :=
  Cover.greedyChoices (allWeights L values)
    (Covers L h (bucketBound L h (Fintype.card K)))
    (univ : Finset (K × K)) (scheduleLength h (Fintype.card K))

theorem schedule_length (values : List K) :
    (schedule L h values).length = scheduleLength h (Fintype.card K) :=
  Cover.greedyChoices_length ..

/-- The deterministic, actually defined schedule covers all ordered targets. -/
theorem schedule_covers (values : List K) (hvalues : ∀ x, x ∈ values)
    (hsep : 2 * h < L)
    (hDelta : degree L h ≤ Fintype.card K)
    (hG : groupSize h ≤ Fintype.card K)
    (hE : outputCount L h * groupSize h ≤ Fintype.card K ^ 2)
    (hupper : Fintype.card K ^ 2 ≤ 16 * (outputCount L h * 2 ^ (2 * h)))
    (target : K × K) :
    ∃ w ∈ schedule L h values,
      Covers L h (bucketBound L h (Fintype.card K)) w target := by
  have hfreq : ∀ u ∈ (univ : Finset (K × K)), Fintype.card (Weight L K) ≤
      (320 * (2 * h + 1)) * (univ.filter fun w =>
        Covers L h (bucketBound L h (Fintype.card K)) w u).card := by
    intro u hu
    exact cover_frequency hsep hDelta hG hE hupper u
  have hc := Cover.greedy_cover (allWeights L values) (mem_allWeights values hvalues)
    (Covers L h (bucketBound L h (Fintype.card K)))
    (univ : Finset (K × K)) (320 * (2 * h + 1)) (by omega) hfreq target (mem_univ _)
  simpa only [schedule, scheduleLength, Finset.card_univ, Fintype.card_prod, pow_two] using hc

theorem cover_has_edge {B : ℕ} {w : Weight L K} {target : K × K}
    (hc : Covers L h B w target) :
    ∃ e : Edge L h, HashFamily.hashValue w (left e) = target.1 ∧
      HashFamily.hashValue w (right e) = target.2 ∧
      HashFamily.bucketSize (leftVertices L h) w target.1 ≤ B ∧
      HashFamily.bucketSize (rightVertices L h) w target.2 ≤ B := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  have ht := (Finset.mem_filter.mp he).2
  have hp := (Finset.mem_filter.mp ht).1
  have hl := (Finset.mem_filter.mp ht).2
  exact ⟨e, (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2, hl⟩

/-! ## The selected local prime and its actual finite schedule -/

instance localPrimeFact (h : ℕ) : Fact (Nat.Prime (localPrime h)) :=
  ⟨localPrime_prime h⟩

abbrev LocalField (h : ℕ) := ZMod (localPrime h)

def localValues (h : ℕ) : List (LocalField h) :=
  (List.range (localPrime h)).map (fun x : ℕ => (x : LocalField h))

theorem mem_localValues (h : ℕ) (x : LocalField h) : x ∈ localValues h := by
  unfold localValues
  have hv := List.mem_map_of_mem (f := fun n : ℕ => (n : LocalField h))
    (List.mem_range.mpr x.val_lt)
  simpa only [ZMod.natCast_zmod_val] using hv

def localSchedule (h : ℕ) : List (Weight (512 * h) (LocalField h)) :=
  schedule (512 * h) h (localValues h)

theorem localSchedule_length (h : ℕ) :
    (localSchedule h).length =
      320 * (2 * h + 1) * (Nat.log2 (localPrime h ^ 2) + 1) := by
  simpa only [localSchedule, scheduleLength, ZMod.card] using
    schedule_length (L := 512 * h) (h := h) (localValues h)

/-- Main concrete local-cover theorem. There are no moment, probability,
rank, prime-size, or coverage assumptions: the sole premise is `h>0`.
Every ordered residue pair, including an equal pair, is represented by a
retained edge under a member of the specified deterministic schedule. -/
theorem localSchedule_covers {h : ℕ} (hh : 0 < h) (target : LocalField h × LocalField h) :
    ∃ w ∈ localSchedule h, Covers (512 * h) h (localBucketCap h) w target := by
  have hs := schedule_covers (localValues h) (mem_localValues h)
    (L := 512 * h) (h := h) (by omega)
    (by simpa only [ZMod.card] using (degree_lt_localPrime hh).le)
    (by simpa only [ZMod.card] using (groupSize_lt_localPrime hh).le)
    (by simpa only [ZMod.card] using edgeCount_le_localPrime_sq h)
    (by simpa only [ZMod.card] using localPrime_sq_upper h) target
  simpa only [localSchedule, bucketBound, localBucketCap, ZMod.card] using hs

theorem localSchedule_represents {h : ℕ} (hh : 0 < h) (a b : LocalField h) :
    ∃ w ∈ localSchedule h, ∃ e : Edge (512 * h) h,
      HashFamily.hashValue w (left e) = a ∧ HashFamily.hashValue w (right e) = b ∧
      HashFamily.bucketSize (leftVertices (512 * h) h) w a ≤ localBucketCap h ∧
      HashFamily.bucketSize (rightVertices (512 * h) h) w b ≤ localBucketCap h := by
  obtain ⟨w, hw, hc⟩ := localSchedule_covers hh (a, b)
  exact ⟨w, hw, cover_has_edge hc⟩

theorem local_representation_cap (h : ℕ) (w : Weight (512 * h) (LocalField h))
    (target : LocalField h × LocalField h) :
    hitCount (512 * h) h (localBucketCap h) w target ≤ localBucketCap h ^ 2 :=
  hitCount_cap _ _ _

/-- The whole selected schedule has an explicit local representation cap,
counting repeated chosen maps with their list multiplicity. -/
theorem local_schedule_representation_cap (h : ℕ) (target : LocalField h × LocalField h) :
    ((localSchedule h).map (fun w => hitCount (512 * h) h (localBucketCap h) w target)).sum ≤
      (320 * (2 * h + 1) * (Nat.log2 (localPrime h ^ 2) + 1)) * localBucketCap h ^ 2 := by
  have hs : ∀ ws : List (Weight (512 * h) (LocalField h)),
      (ws.map (fun w => hitCount (512 * h) h (localBucketCap h) w target)).sum ≤
        ws.length * localBucketCap h ^ 2 := by
    intro ws
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hw := local_representation_cap h w target
      nlinarith
  simpa only [localSchedule_length] using hs (localSchedule h)

end ThreeSum.LocalHashMoments
end

section
/-! unit: Submission.ThreeSum.TrimScales (from Submission/Submission/ThreeSum/TrimScales.lean) -/

/-!
# Actual vertex and trimmed-bucket scales

The local prime and bucket cap are the computable finite selections from
`LocalCoverBounds`.  Their logarithmic rates are derived from those exact
definitions and the exact integer schedule in `Scales`.
-/

namespace ThreeSum.TrimScales

open Filter Real ThreeSum.Scales
open scoped Topology

def replicatedHalf (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  f (microHalf (inputBits n)) ^ blockCount (inputBits n)

def typedVertices (n : ℕ) : ℕ :=
  replicatedHalf (fun h => LocalCoverBounds.vertexCount (512 * h) h) n

def trimMultiplicity (n : ℕ) : ℕ :=
  LocalCoverBounds.localBucketCap (microHalf (inputBits n)) ^ (2 * blockCount (inputBits n))

def localLength (h : ℕ) : ℕ := (LocalHashMoments.localSchedule h).length

def scheduleCount (n : ℕ) : ℕ := replicatedHalf localLength n

def representationBound (n : ℕ) : ℕ :=
  (localLength (microHalf (inputBits n)) *
    LocalCoverBounds.localBucketCap (microHalf (inputBits n)) ^ 2) ^ blockCount (inputBits n)

def fullOutputs (n : ℕ) : ℕ := (256 * mu n).choose (mu n)

def representationDomain (n : ℕ) : ℕ := 2 ^ mu n

noncomputable section

def vertexLoad (h : ℕ) : ℝ :=
  (LocalCoverBounds.vertexCount (512 * h) h : ℝ) / LocalCoverBounds.localPrime h

theorem replicatedHalf_log_rate {f : ℕ → ℕ} {a : ℝ}
    (hf : Tendsto (fun h : ℕ => Real.log (f h : ℝ) / ((2 * h : ℝ) * Real.log 2))
      atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => Real.log (replicatedHalf f n : ℝ) / Real.log n) atTop (𝓝 (a / 5)) := by
  have hl := hf.comp (microHalf_tendsto_atTop.comp inputBits_tendsto_atTop)
  have hs := mu_log_ratio_tendsto.const_mul (Real.log 2)
  have h := hl.mul hs
  have hlim : a * (Real.log 2 * (1 / (5 * Real.log 2))) = a / 5 := by field_simp
  rw [hlim] at h
  apply h.congr'
  filter_upwards [(microHalf_tendsto_atTop.comp inputBits_tendsto_atTop).eventually
      (eventually_ge_atTop 1)] with n hn
  change 1 ≤ microHalf (inputBits n) at hn
  have hn0 : (microHalf (inputBits n) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : microHalf (inputBits n) ≠ 0)
  simp only [Function.comp_def, replicatedHalf, Nat.cast_pow, Real.log_pow]
  have hmu : (mu n : ℝ) = (blockCount (inputBits n) : ℝ) *
      (2 * microHalf (inputBits n)) := by simp [mu, totalSize, microSize, microHalf]
  rw [hmu]
  field_simp

theorem typedVertices_log_rate :
    Tendsto (fun n : ℕ => Real.log (typedVertices n : ℝ) / Real.log n) atTop
      (𝓝 ((Parameters.E + 1 / 2 + Parameters.kappa / 2) / 5)) := by
  exact replicatedHalf_log_rate BinomialEntropy.vertex_table_rate

theorem vertexLoad_pos (h : ℕ) : 0 < vertexLoad h := by
  have hV : (0 : ℝ) < LocalCoverBounds.vertexCount (512 * h) h := by
    exact_mod_cast (Nat.choose_pos (by omega : h ≤ 512 * h))
  have hp : (0 : ℝ) < LocalCoverBounds.localPrime h := by
    exact_mod_cast LocalCoverBounds.localPrime_pos h
  exact div_pos hV hp

theorem vertexLoad_log_rate :
    Tendsto (fun h : ℕ => Real.log (vertexLoad h) / ((2 * h : ℝ) * Real.log 2))
      atTop (𝓝 (Parameters.kappa / 2)) := by
  have h := BinomialEntropy.vertex_table_rate.sub localPrime_log_rate
  have heq : (Parameters.E + 1 / 2 + Parameters.kappa / 2) - (Parameters.E + 1 / 2) =
      Parameters.kappa / 2 := by ring
  rw [heq] at h
  apply h.congr'
  filter_upwards [] with h
  have hV : (0 : ℝ) < LocalCoverBounds.vertexCount (512 * h) h := by
    exact_mod_cast (Nat.choose_pos (by omega : h ≤ 512 * h))
  have hp : (0 : ℝ) < LocalCoverBounds.localPrime h := by
    exact_mod_cast LocalCoverBounds.localPrime_pos h
  rw [vertexLoad, Real.log_div hV.ne' hp.ne', sub_div]
  rfl

theorem vertexLoad_eventually_ge_one : ∀ᶠ h : ℕ in atTop, 1 ≤ vertexLoad h := by
  have hpos : 0 < Parameters.kappa / 2 := by have := Parameters.kappa_positive; linarith
  have hr := vertexLoad_log_rate.eventually (lt_mem_nhds hpos)
  filter_upwards [hr, eventually_ge_atTop (1 : ℕ)] with h hh hhpos
  have hhp : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hden : 0 < (2 * h : ℝ) * Real.log 2 := by positivity
  have hlog : 0 < Real.log (vertexLoad h) := (div_pos_iff.mp hh).elim
    (fun hp => hp.1) (fun hp => False.elim (not_lt_of_ge hden.le hp.2))
  exact (Real.log_pos_iff (vertexLoad_pos h).le).mp hlog |>.le

theorem localBucketCap_ge_load (h : ℕ) :
    vertexLoad h ≤ (LocalCoverBounds.localBucketCap h : ℝ) := by
  have hp : (0 : ℝ) < LocalCoverBounds.localPrime h := by
    exact_mod_cast LocalCoverBounds.localPrime_pos h
  have hV : (0 : ℝ) ≤ LocalCoverBounds.vertexCount (512 * h) h := Nat.cast_nonneg _
  have ht : 4 * (LocalCoverBounds.localPrime h +
      (LocalCoverBounds.vertexCount (512 * h) h : ℝ)) ≤
      (LocalCoverBounds.localBucketCap h : ℝ) * LocalCoverBounds.localPrime h := by
    exact_mod_cast LocalCoverBounds.localBucketCap_threshold h
  rw [vertexLoad, div_le_iff₀ hp]
  nlinarith

theorem localBucketCap_pos (h : ℕ) : 0 < LocalCoverBounds.localBucketCap h := by
  have h := (vertexLoad_pos h).trans_le (localBucketCap_ge_load h)
  exact_mod_cast h

theorem localBucketCap_eventually_le_nine_load :
    ∀ᶠ h : ℕ in atTop, (LocalCoverBounds.localBucketCap h : ℝ) ≤ 9 * vertexLoad h := by
  filter_upwards [vertexLoad_eventually_ge_one] with h hh
  have hu := LocalCoverBounds.bucketCap_real_bound (V := LocalCoverBounds.vertexCount (512 * h) h)
    (LocalCoverBounds.localPrime_pos h)
  change (LocalCoverBounds.localBucketCap h : ℝ) <
    5 + 4 * (LocalCoverBounds.vertexCount (512 * h) h : ℝ) / LocalCoverBounds.localPrime h at hu
  change (LocalCoverBounds.localBucketCap h : ℝ) ≤
    9 * ((LocalCoverBounds.vertexCount (512 * h) h : ℝ) / LocalCoverBounds.localPrime h)
  change 1 ≤ (LocalCoverBounds.vertexCount (512 * h) h : ℝ) / LocalCoverBounds.localPrime h at hh
  rw [mul_div_assoc] at hu
  linarith

theorem localBucketCap_log_rate :
    Tendsto (fun h : ℕ => Real.log (LocalCoverBounds.localBucketCap h : ℝ) /
      ((2 * h : ℝ) * Real.log 2)) atTop (𝓝 (Parameters.kappa / 2)) := by
  have herr : Tendsto (fun h : ℕ => Real.log 9 / ((2 * h : ℝ) * Real.log 2))
      atTop (𝓝 0) := by
    have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hi.const_mul (Real.log 9 / (2 * Real.log 2))
  have hu := vertexLoad_log_rate.add herr
  simp only [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' vertexLoad_log_rate hu
  · filter_upwards [] with h
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (vertexLoad_pos h) (localBucketCap_ge_load h)) (by positivity)
  · filter_upwards [localBucketCap_eventually_le_nine_load] with h hh
    have hc : (0 : ℝ) < LocalCoverBounds.localBucketCap h := by exact_mod_cast localBucketCap_pos h
    have hlog := Real.log_le_log hc hh
    rw [Real.log_mul (by norm_num : (9 : ℝ) ≠ 0) (vertexLoad_pos h).ne'] at hlog
    have hd := div_le_div_of_nonneg_right hlog (by positivity :
      (0 : ℝ) ≤ (2 * h : ℝ) * Real.log 2)
    simpa only [add_div, add_comm] using hd

theorem trimMultiplicity_log_rate :
    Tendsto (fun n : ℕ => Real.log (trimMultiplicity n : ℝ) / Real.log n) atTop
      (𝓝 (Parameters.kappa / 5)) := by
  have h := (replicatedHalf_log_rate localBucketCap_log_rate).const_mul 2
  have heq : 2 * (Parameters.kappa / 2 / 5) = Parameters.kappa / 5 := by ring
  rw [heq] at h
  convert h using 1
  funext n
  simp only [trimMultiplicity, replicatedHalf, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem trimMultiplicity_eventually_le {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (trimMultiplicity n : ℝ) ≤ (n : ℝ) ^ (Parameters.kappa / 5 + d) :=
  eventually_le_rpow_of_log_ratio trimMultiplicity_log_rate hd

theorem localPrime_sq_le_power (h : ℕ) :
    LocalCoverBounds.localPrime h ^ 2 ≤ 2 ^ (4 + 514 * h) := by
  have hM : LocalCoverBounds.outputCount (512 * h) h ≤ 2 ^ (512 * h) :=
    Nat.choose_le_two_pow _ _
  calc
    LocalCoverBounds.localPrime h ^ 2 ≤
        16 * (LocalCoverBounds.outputCount (512 * h) h * 2 ^ (2 * h)) :=
      LocalCoverBounds.localPrime_sq_upper h
    _ ≤ 16 * (2 ^ (512 * h) * 2 ^ (2 * h)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hM)
    _ = 2 ^ (4 + 514 * h) := by
      rw [← pow_add, show 512 * h + 2 * h = 514 * h by omega, pow_add]
      norm_num

theorem localPrime_log2_sq_le (h : ℕ) :
    Nat.log2 (LocalCoverBounds.localPrime h ^ 2) ≤ 4 + 514 * h := by
  rw [Nat.log2_eq_log_two]
  have hm := Nat.log_mono_right (b := 2) (localPrime_sq_le_power h)
  simpa only [Nat.log_pow (by decide : 1 < 2)] using hm

theorem localLength_pos (h : ℕ) : 0 < localLength h := by
  simp only [localLength, LocalHashMoments.localSchedule_length]
  positivity

theorem localLength_quadratic_bound (h : ℕ) :
    localLength h ≤ 2 ^ 19 * (h + 1) ^ 2 := by
  have hlog := localPrime_log2_sq_le h
  have hb : localLength h ≤ 320 * (2 * h + 1) * (514 * h + 5) := by
    rw [localLength, LocalHashMoments.localSchedule_length]
    exact Nat.mul_le_mul_left _ (by omega)
  norm_num
  nlinarith [hb]

theorem localLength_log_rate :
    Tendsto (fun h : ℕ => Real.log (localLength h : ℝ) / ((2 * h : ℝ) * Real.log 2))
      atTop (𝓝 0) := by
  have hlog := BinomialEntropy.logarithmic_error_tendsto_zero (c := 1) (by norm_num)
  have hinv := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hu := (hinv.const_mul (19 / 2 : ℝ)).add (hlog.div_const (Real.log 2))
  simp only [mul_zero, zero_div, zero_add] at hu
  apply squeeze_zero' _ _ hu
  · exact Filter.Eventually.of_forall (fun h =>
      div_nonneg (Real.log_natCast_nonneg _) (by positivity))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with h hh
    have hhpos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    have hlen : (0 : ℝ) < localLength h := by exact_mod_cast localLength_pos h
    have hb : (localLength h : ℝ) ≤ (2 : ℝ) ^ 19 * (h + 1) ^ 2 := by
      exact_mod_cast localLength_quadratic_bound h
    have hlogb := Real.log_le_log hlen hb
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlogb
    have hd := div_le_div_of_nonneg_right hlogb (by positivity :
      (0 : ℝ) ≤ (2 * h : ℝ) * Real.log 2)
    apply le_of_le_of_eq hd
    simp only [one_mul, Pi.inv_apply, Nat.cast_ofNat]
    field_simp
    ring

theorem scheduleCount_log_rate :
    Tendsto (fun n : ℕ => Real.log (scheduleCount n : ℝ) / Real.log n) atTop (𝓝 0) := by
  simpa [scheduleCount] using replicatedHalf_log_rate localLength_log_rate

theorem representationBound_eq (n : ℕ) :
    representationBound n = scheduleCount n * trimMultiplicity n := by
  simp only [representationBound, scheduleCount, replicatedHalf, trimMultiplicity, mul_pow, pow_mul]

theorem representationBound_log_rate :
    Tendsto (fun n : ℕ => Real.log (representationBound n : ℝ) / Real.log n) atTop
      (𝓝 (Parameters.kappa / 5)) := by
  have h := scheduleCount_log_rate.add trimMultiplicity_log_rate
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [] with n
  have hs : (0 : ℝ) < scheduleCount n := by
    exact_mod_cast (Nat.pow_pos (localLength_pos (microHalf (inputBits n))) :
      0 < scheduleCount n)
  have ht : (0 : ℝ) < trimMultiplicity n := by
    exact_mod_cast (Nat.pow_pos (localBucketCap_pos (microHalf (inputBits n))) :
      0 < trimMultiplicity n)
  rw [representationBound_eq, Nat.cast_mul, Real.log_mul hs.ne' ht.ne', add_div]

theorem representationBound_eventually_le {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (representationBound n : ℝ) ≤ (n : ℝ) ^ (Parameters.kappa / 5 + d) :=
  eventually_le_rpow_of_log_ratio representationBound_log_rate hd

theorem mu_cast_tendsto_atTop : Tendsto (fun n : ℕ => (mu n : ℝ)) atTop atTop := by
  have hpos : (0 : ℝ) < 1 / (5 * Real.log 2) := by positivity
  have h := mu_log_ratio_tendsto.pos_mul_atTop hpos Asymptotics.log_nat_tendsto_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  exact div_mul_cancel₀ _ hlog

theorem mu_tendsto_atTop : Tendsto mu atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [mu_cast_tendsto_atTop.eventually (eventually_ge_atTop (b : ℝ))] with n hn
  exact_mod_cast hn

theorem fullOutputs_log_rate :
    Tendsto (fun n : ℕ => Real.log (fullOutputs n : ℝ) / Real.log n) atTop
      (𝓝 (2 * Parameters.E / 5)) := by
  have hm := BinomialEntropy.output_table_rate.comp mu_tendsto_atTop
  have hs := mu_log_ratio_tendsto.const_mul (Real.log 2)
  have h := hm.mul hs
  have heq : 2 * Parameters.E * (Real.log 2 * (1 / (5 * Real.log 2))) =
      2 * Parameters.E / 5 := by field_simp
  rw [heq] at h
  apply h.congr'
  filter_upwards [mu_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hn0 : (mu n : ℝ) ≠ 0 := by exact_mod_cast (by omega : mu n ≠ 0)
  simp only [Function.comp_def, fullOutputs]
  field_simp

theorem fullOutputs_eventually_le {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (fullOutputs n : ℝ) ≤ (n : ℝ) ^ (2 * Parameters.E / 5 + d) :=
  eventually_le_rpow_of_log_ratio fullOutputs_log_rate hd

theorem representationDomain_log_rate :
    Tendsto (fun n : ℕ => Real.log (representationDomain n : ℝ) / Real.log n) atTop
      (𝓝 (1 / 5)) := by
  have h := mu_log_ratio_tendsto.const_mul (Real.log 2)
  have heq : Real.log 2 * (1 / (5 * Real.log 2)) = (1 / 5 : ℝ) := by field_simp
  rw [heq] at h
  convert h using 1
  funext n
  simp only [representationDomain, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  ring

theorem representationBound_log_domain_rate :
    Tendsto (fun n : ℕ => Real.log (representationBound n : ℝ) /
      Real.log (representationDomain n : ℝ)) atTop (𝓝 Parameters.kappa) := by
  have h := representationBound_log_rate.div representationDomain_log_rate
    (by norm_num : (1 / 5 : ℝ) ≠ 0)
  have heq : Parameters.kappa / 5 / (1 / 5) = Parameters.kappa := by ring
  rw [heq] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    mu_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn hmu
  have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hmupos : (0 : ℝ) < mu n := by exact_mod_cast (by omega : 0 < mu n)
  have hD : Real.log (representationDomain n : ℝ) ≠ 0 := by
    simp only [representationDomain, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    positivity
  simp only [Pi.div_apply]
  field_simp

theorem representationBound_eventually_le_domain {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (representationBound n : ℝ) ≤
      (representationDomain n : ℝ) ^ (Parameters.kappa + d) := by
  have hs := representationBound_log_domain_rate.eventually
    (gt_mem_nhds (by linarith : Parameters.kappa < Parameters.kappa + d))
  filter_upwards [hs, mu_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn hmu
  have hmupos : (0 : ℝ) < mu n := by exact_mod_cast (by omega : 0 < mu n)
  have hDpos : (0 : ℝ) < representationDomain n := by
    simp only [representationDomain, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have hDlog : 0 < Real.log (representationDomain n : ℝ) := by
    simp only [representationDomain, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    positivity
  exact Real.le_rpow_of_log_le hDpos ((div_lt_iff₀ hDlog).mp hn).le

end

end ThreeSum.TrimScales
end

section
/-! unit: Submission.ThreeSum.BandScales (from Submission/Submission/ThreeSum/BandScales.lean) -/

/-!
# The executable band size and its exact exponent

The band numerator is the integer ceiling of the square root of the actual
typed output count. The denominator is `2^(mu/20)`. Since the block schedule
has `20 ∣ mu`, the denominator exponent has no divisibility error.
-/

namespace ThreeSum.BandScales

open Filter Real ThreeSum.Scales
open scoped Topology

def bandRoot (n : ℕ) : ℕ := LocalCoverBounds.rootCeiling (typedOutputs n)

def bandDivisor (n : ℕ) : ℕ := 2 ^ (mu n / 20)

def bandSize (n : ℕ) : ℕ := bandRoot n ⌈/⌉ bandDivisor n

theorem mu_multiple_twenty (n : ℕ) : 20 ∣ mu n := by
  unfold mu totalSize blockCount
  exact ⟨(inputBits n / (100 * microSize (inputBits n))) * microSize (inputBits n), by ring⟩

theorem typedOutputs_pos (n : ℕ) : 0 < typedOutputs n := by
  unfold typedOutputs
  exact Nat.pow_pos (Nat.choose_pos (by omega))

theorem bandRoot_pos (n : ℕ) : 0 < bandRoot n := LocalCoverBounds.rootCeiling_pos _

theorem bandDivisor_pos (n : ℕ) : 0 < bandDivisor n := by
  unfold bandDivisor
  positivity

theorem bandSize_mul_bounds (n : ℕ) :
    bandRoot n ≤ bandDivisor n * bandSize n ∧
      bandDivisor n * bandSize n < bandRoot n + bandDivisor n := by
  constructor
  · exact (ceilDiv_le_iff_le_mul (a := bandDivisor n) (b := bandRoot n)
      (c := bandSize n) (bandDivisor_pos n)).mp le_rfl
  · have h := Nat.div_mul_le_self (bandRoot n + bandDivisor n - 1) (bandDivisor n)
    simp only [bandSize, Nat.ceilDiv_eq_add_pred_div]
    rw [Nat.mul_comm (bandDivisor n)]
    have hpos := bandDivisor_pos n
    omega

theorem bandSize_pos (n : ℕ) : 0 < bandSize n := by
  have hl := (bandSize_mul_bounds n).1
  have hp := bandRoot_pos n
  by_contra h
  have hb : bandSize n = 0 := by omega
  rw [hb, Nat.mul_zero] at hl
  omega

noncomputable section

def unroundedBand (n : ℕ) : ℝ := (bandRoot n : ℝ) / bandDivisor n

theorem bandRoot_log_interval (n : ℕ) :
    Real.log (typedOutputs n : ℝ) ≤ 2 * Real.log (bandRoot n : ℝ) ∧
      2 * Real.log (bandRoot n : ℝ) ≤ Real.log 4 + Real.log (typedOutputs n : ℝ) := by
  have hM : (0 : ℝ) < typedOutputs n := by exact_mod_cast typedOutputs_pos n
  have hr : (0 : ℝ) < bandRoot n := by exact_mod_cast bandRoot_pos n
  have hlo : (typedOutputs n : ℝ) ≤ (bandRoot n : ℝ) ^ 2 := by
    exact_mod_cast LocalCoverBounds.le_rootCeiling_sq (typedOutputs n)
  have hup : (bandRoot n : ℝ) ^ 2 ≤ 4 * (typedOutputs n : ℝ) := by
    exact_mod_cast LocalCoverBounds.rootCeiling_sq_le_four (typedOutputs_pos n)
  constructor
  · simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hM hlo
  · simpa only [Real.log_pow, Nat.cast_ofNat,
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hM.ne'] using
      Real.log_le_log (by positivity : (0 : ℝ) < (bandRoot n : ℝ) ^ 2) hup

theorem bandRoot_log_rate :
    Tendsto (fun n : ℕ => Real.log (bandRoot n : ℝ) / Real.log n) atTop
      (𝓝 (Parameters.E / 5)) := by
  have hl := typedOutputs_log_ratio_tendsto.div_const 2
  have heq : 2 * Parameters.E / 5 / 2 = Parameters.E / 5 := by ring
  rw [heq] at hl
  have herr := Asymptotics.log_nat_tendsto_atTop.inv_tendsto_atTop.const_mul (Real.log 4 / 2)
  have hu := hl.add herr
  simp only [mul_zero, add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hb := (bandRoot_log_interval n).1
    apply (le_div_iff₀ hp).mpr
    have he : (Real.log (typedOutputs n : ℝ) / Real.log n / 2) * Real.log n =
        Real.log (typedOutputs n : ℝ) / 2 := by field_simp
    rw [he]
    linarith
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hb := (bandRoot_log_interval n).2
    apply (div_le_iff₀ hp).mpr
    simp only [Pi.inv_apply]
    have he : (Real.log (typedOutputs n : ℝ) / Real.log n / 2 +
        (Real.log 4 / 2) * (Real.log n)⁻¹) * Real.log n =
        (Real.log (typedOutputs n : ℝ) + Real.log 4) / 2 := by field_simp
    rw [he]
    linarith

theorem mu_div_twenty_real (n : ℕ) : (mu n / 20 : ℕ) = (mu n : ℝ) / 20 := by
  have h := Nat.div_mul_cancel (mu_multiple_twenty n)
  have hr : ((mu n / 20 : ℕ) : ℝ) * 20 = mu n := by exact_mod_cast h
  linarith

theorem bandDivisor_log_rate :
    Tendsto (fun n : ℕ => Real.log (bandDivisor n : ℝ) / Real.log n) atTop (𝓝 (1 / 100)) := by
  have h := mu_log_ratio_tendsto.const_mul (Real.log 2 / 20)
  have heq : (Real.log 2 / 20) * (1 / (5 * Real.log 2)) = (1 / 100 : ℝ) := by field_simp; norm_num
  rw [heq] at h
  convert h using 1
  funext n
  simp only [bandDivisor, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mu_div_twenty_real]
  ring

theorem unroundedBand_pos (n : ℕ) : 0 < unroundedBand n := by
  have hR : (0 : ℝ) < bandRoot n := by exact_mod_cast bandRoot_pos n
  have hD : (0 : ℝ) < bandDivisor n := by exact_mod_cast bandDivisor_pos n
  exact div_pos hR hD

theorem unroundedBand_log_rate :
    Tendsto (fun n : ℕ => Real.log (unroundedBand n) / Real.log n) atTop
      (𝓝 ((Parameters.E - 1 / 20) / 5)) := by
  have h := bandRoot_log_rate.sub bandDivisor_log_rate
  have heq : Parameters.E / 5 - 1 / 100 = (Parameters.E - 1 / 20) / 5 := by ring
  rw [heq] at h
  apply h.congr'
  filter_upwards [] with n
  have hR : (0 : ℝ) < bandRoot n := by exact_mod_cast bandRoot_pos n
  have hD : (0 : ℝ) < bandDivisor n := by exact_mod_cast bandDivisor_pos n
  rw [unroundedBand, Real.log_div hR.ne' hD.ne', sub_div]

theorem unroundedBand_eventually_ge_one : ∀ᶠ n : ℕ in atTop, 1 ≤ unroundedBand n := by
  have hpos : (0 : ℝ) < (Parameters.E - 1 / 20) / 5 := by have := Parameters.E_bounds.1; linarith
  have hs := unroundedBand_log_rate.eventually (lt_mem_nhds hpos)
  filter_upwards [hs, eventually_ge_atTop (2 : ℕ)] with n hn hge
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hb : 0 < Real.log (unroundedBand n) := (div_pos_iff.mp hn).elim
    (fun h => h.1) (fun h => False.elim (not_lt_of_ge hlog.le h.2))
  exact ((Real.log_pos_iff (unroundedBand_pos n).le).mp hb).le

theorem bandSize_ge_unrounded (n : ℕ) : unroundedBand n ≤ (bandSize n : ℝ) := by
  have hD : (0 : ℝ) < bandDivisor n := by exact_mod_cast bandDivisor_pos n
  have hl : (bandRoot n : ℝ) ≤ (bandDivisor n : ℝ) * bandSize n := by
    exact_mod_cast (bandSize_mul_bounds n).1
  rw [unroundedBand, div_le_iff₀ hD]
  simpa only [mul_comm] using hl

theorem bandSize_eventually_le_twice_unrounded :
    ∀ᶠ n : ℕ in atTop, (bandSize n : ℝ) ≤ 2 * unroundedBand n := by
  filter_upwards [unroundedBand_eventually_ge_one] with n hn
  have hD : (0 : ℝ) < bandDivisor n := by exact_mod_cast bandDivisor_pos n
  have hu : (bandDivisor n : ℝ) * bandSize n < bandRoot n + bandDivisor n := by
    exact_mod_cast (bandSize_mul_bounds n).2
  have hb : (bandSize n : ℝ) < unroundedBand n + 1 := by
    rw [unroundedBand]
    have heq : ((bandRoot n : ℝ) + bandDivisor n) / bandDivisor n =
        (bandRoot n : ℝ) / bandDivisor n + 1 := by field_simp
    rw [← heq]
    apply (lt_div_iff₀ hD).mpr
    simpa only [mul_comm] using hu
  linarith

theorem bandSize_log_rate :
    Tendsto (fun n : ℕ => Real.log (bandSize n : ℝ) / Real.log n) atTop
      (𝓝 ((Parameters.E - 1 / 20) / 5)) := by
  have herr := Asymptotics.log_nat_tendsto_atTop.inv_tendsto_atTop.const_mul (Real.log 2)
  have hu := unroundedBand_log_rate.add herr
  simp only [mul_zero, add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' unroundedBand_log_rate hu
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (unroundedBand_pos n) (bandSize_ge_unrounded n))
      (Real.log_nonneg (by exact_mod_cast hn))
  · filter_upwards [bandSize_eventually_le_twice_unrounded, eventually_ge_atTop (1 : ℕ)] with n hn hge
    have hpos : (0 : ℝ) < bandSize n := by exact_mod_cast bandSize_pos n
    have hlog := Real.log_le_log hpos hn
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (unroundedBand_pos n).ne'] at hlog
    have hd := div_le_div_of_nonneg_right hlog
      (show 0 ≤ Real.log (n : ℝ) from Real.log_nonneg (by exact_mod_cast hge))
    simpa only [add_div, Pi.inv_apply, div_eq_mul_inv, add_mul, add_comm] using hd

end

end ThreeSum.BandScales
end

section
/-! unit: Submission.ThreeSum.Switch (from Submission/Submission/ThreeSum/Switch.lean) -/

/-!
# The executable integer cubic switch

The implementation scans integers `q ≤ r/2` and tests a cleared integer
inequality.  No real-number comparison, logarithm oracle, or unbounded
noncomputable search occurs in the definition.  For admissible depths the
candidate set is nonempty.  Minimality gives the exact `9/r` rounding error
needed by the certified box and entropy bounds.
-/

namespace ThreeSum.Switch

open Set ThreeSum.Parameters ThreeSum.Scales

set_option maxHeartbeats 0

def cubicNumerator (r q : ℕ) : ℕ := 799 * q * r ^ 2 + 72 * q ^ 2 * r + 24 * q ^ 3

def accepts (J j r q : ℕ) : Prop :=
  (291 * J + 1000 * j) * r ^ 3 ≤ 10 * (J - j) * cubicNumerator r q

instance (J j r q : ℕ) : Decidable (accepts J j r q) :=
  inferInstanceAs (Decidable (_ ≤ _))

def candidates (J j r : ℕ) : Finset ℕ :=
  (Finset.range (r / 2 + 1)).filter (accepts J j r)

def switchIndex (J j r : ℕ) : ℕ :=
  if h : (candidates J j r).Nonempty then (candidates J j r).min' h else 0

def residualSize (n j : ℕ) : ℕ := (blockCount (inputBits n) - j) * muZero n

def actualSwitch (n j : ℕ) : ℕ :=
  switchIndex (blockCount (inputBits n)) j (residualSize n j)

def terminalDepth (n : ℕ) : ℕ := 13 * blockCount (inputBits n) / 20

@[simp] theorem mem_candidates {J j r q : ℕ} :
    q ∈ candidates J j r ↔ q ≤ r / 2 ∧ accepts J j r q := by
  simp [candidates, Nat.lt_succ_iff]

theorem switchIndex_mem {J j r : ℕ} (h : (candidates J j r).Nonempty) :
    switchIndex J j r ∈ candidates J j r := by
  simp only [switchIndex, dif_pos h]
  exact Finset.min'_mem _ _

theorem switchIndex_le {J j r q : ℕ} (hq : q ∈ candidates J j r) :
    switchIndex J j r ≤ q := by
  have h : (candidates J j r).Nonempty := ⟨q, hq⟩
  simp only [switchIndex, dif_pos h]
  exact Finset.min'_le _ _ hq

noncomputable section

theorem depth_fraction {J j : ℕ} (hJ : 0 < J) (hj : 20 * j ≤ 13 * J) :
    (j : ℝ) / J ∈ Icc (0 : ℝ) terminalFraction := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  constructor
  · positivity
  · rw [div_le_iff₀ hJR]
    have ht : (20 : ℝ) * j ≤ 13 * J := by exact_mod_cast hj
    dsimp [terminalFraction]
    linarith

theorem depth_lt {J j : ℕ} (hJ : 0 < J) (hj : 20 * j ≤ 13 * J) : j < J := by
  omega

theorem threshold_fraction {J j : ℕ} (hJ : 0 < J) (hj : j < J) :
    switchThreshold ((j : ℝ) / J) =
      (291 * (J : ℝ) + 1000 * j) / (1000 * ((J - j : ℕ) : ℝ)) := by
  have hJR : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hd : ((J - j : ℕ) : ℝ) = (J : ℝ) - j := by
    exact Nat.cast_sub hj.le
  have hden : (J : ℝ) - j ≠ 0 := by
    have hlt : (j : ℝ) < J := by exact_mod_cast hj
    linarith
  rw [hd]
  unfold switchThreshold boxSaving bandShift
  field_simp
  <;> ring

theorem phi_fraction {r q : ℕ} (hr : 0 < r) :
    phi ((q : ℝ) / r) = (cubicNumerator r q : ℝ) / (100 * (r : ℝ) ^ 3) := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [phi, cubicNumerator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  <;> ring

theorem accepts_iff {J j r q : ℕ} (hJ : 0 < J) (hj : j < J) (hr : 0 < r) :
    accepts J j r q ↔ switchThreshold ((j : ℝ) / J) ≤ phi ((q : ℝ) / r) := by
  have hd : (0 : ℝ) < ((J - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [threshold_fraction hJ hj, phi_fraction hr, div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : accepts J j r q ↔
      (291 * (J : ℝ) + 1000 * j) * (r : ℝ) ^ 3 ≤
        10 * ((J - j : ℕ) : ℝ) * (cubicNumerator r q : ℝ) := by
    unfold accepts
    exact_mod_cast Iff.rfl
  rw [hc]
  constructor <;> intro h <;> nlinarith

theorem half_fraction {r : ℕ} (hr : 0 < r) (heven : 2 ∣ r) :
    ((r / 2 : ℕ) : ℝ) / r = (1 / 2 : ℝ) := by
  have hm := Nat.div_mul_cancel heven
  have hmR : ((r / 2 : ℕ) : ℝ) * 2 = r := by exact_mod_cast hm
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  linarith

theorem candidates_nonempty {J j r : ℕ} (hJ : 0 < J) (hj : 20 * j ≤ 13 * J)
    (hr : 0 < r) (heven : 2 ∣ r) : (candidates J j r).Nonempty := by
  refine ⟨r / 2, mem_candidates.mpr ⟨le_rfl, ?_⟩⟩
  rw [accepts_iff hJ (depth_lt hJ hj) hr, half_fraction hr heven, phi_half]
  have h := switchThreshold_upper (depth_fraction hJ hj)
  linarith

theorem switchIndex_spec {J j r : ℕ} (hJ : 0 < J) (hj : 20 * j ≤ 13 * J)
    (hr : 0 < r) (heven : 2 ∣ r) :
    switchIndex J j r ≤ r / 2 ∧ accepts J j r (switchIndex J j r) :=
  mem_candidates.mp (switchIndex_mem (candidates_nonempty hJ hj hr heven))

theorem switchIndex_pos {J j r : ℕ} (hJ : 0 < J) (hj : 20 * j ≤ 13 * J)
    (hr : 0 < r) (heven : 2 ∣ r) : 0 < switchIndex J j r := by
  have hs := (switchIndex_spec hJ hj hr heven).2
  by_contra hn
  have hz : switchIndex J j r = 0 := by omega
  rw [hz] at hs
  have hp : 0 < (291 * J + 1000 * j) * r ^ 3 := by positivity
  simp [accepts, cubicNumerator] at hs
  omega

theorem predecessor_rejected {J j r : ℕ} (hJ : 0 < J) (hj : 20 * j ≤ 13 * J)
    (hr : 0 < r) (heven : 2 ∣ r) :
    ¬ accepts J j r (switchIndex J j r - 1) := by
  have hpos := switchIndex_pos hJ hj hr heven
  have hle := (switchIndex_spec hJ hj hr heven).1
  intro ha
  have hm : switchIndex J j r - 1 ∈ candidates J j r :=
    mem_candidates.mpr ⟨by omega, ha⟩
  have hbad := switchIndex_le hm
  omega

theorem ratio_mem_half {r q : ℕ} (hr : 0 < r) (hq : q ≤ r / 2) :
    (q : ℝ) / r ∈ Icc (0 : ℝ) (1 / 2) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have htwo : 2 * q ≤ r := by
    have hm := Nat.div_mul_le_self r 2
    omega
  have htwoR : (2 : ℝ) * q ≤ r := by exact_mod_cast htwo
  constructor
  · positivity
  · rw [div_le_iff₀ hrR]
    linarith

theorem switch_ratio_mem {J j r : ℕ} (hJ : 0 < J) (hj : 20 * j ≤ 13 * J)
    (hr : 0 < r) (heven : 2 ∣ r) :
    (switchIndex J j r : ℝ) / r ∈ Icc (0 : ℝ) (1 / 2) :=
  ratio_mem_half hr (switchIndex_spec hJ hj hr heven).1

theorem phi_enclosure {J j r : ℕ} (hJ : 0 < J) (hj : 20 * j ≤ 13 * J)
    (hr : 0 < r) (heven : 2 ∣ r) :
    switchThreshold ((j : ℝ) / J) ≤ phi ((switchIndex J j r : ℝ) / r) ∧
      phi ((switchIndex J j r : ℝ) / r) <
        switchThreshold ((j : ℝ) / J) + 9 / r := by
  have hlt := depth_lt hJ hj
  have hspec := switchIndex_spec hJ hj hr heven
  constructor
  · exact (accepts_iff hJ hlt hr).mp hspec.2
  · have hpos := switchIndex_pos hJ hj hr heven
    have hpre : phi (((switchIndex J j r - 1 : ℕ) : ℝ) / r) <
        switchThreshold ((j : ℝ) / J) := by
      apply lt_of_not_ge
      intro ha
      exact predecessor_rejected hJ hj hr heven ((accepts_iff hJ hlt hr).mpr ha)
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hpR : ((switchIndex J j r - 1 : ℕ) : ℝ) = (switchIndex J j r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    apply phi_step_rounding
      (ratio_mem_half hr (show switchIndex J j r - 1 ≤ r / 2 by omega))
      (switch_ratio_mem hJ hj hr heven) hrR ?_ hpre
    rw [hpR]
    field_simp
    <;> ring

theorem actual_totalSize (n : ℕ) : mu n = blockCount (inputBits n) * muZero n := rfl

theorem actual_residual_even (n j : ℕ) : 2 ∣ residualSize n j := by
  exact dvd_mul_of_dvd_right (microSize_even (inputBits n)) _

theorem actual_depth_condition {n j : ℕ} (hj : j ≤ terminalDepth n) :
    20 * j ≤ 13 * blockCount (inputBits n) := by
  have hm := Nat.div_mul_le_self (13 * blockCount (inputBits n)) 20
  unfold terminalDepth at hj
  omega

theorem actual_residual_pos {n j : ℕ} (hmu : 0 < mu n) (hj : j ≤ terminalDepth n) :
    0 < residualSize n j := by
  rw [actual_totalSize] at hmu
  have hp := And.intro (Nat.pos_of_mul_pos_right hmu) (Nat.pos_of_mul_pos_left hmu)
  have hd := depth_lt hp.1 (actual_depth_condition hj)
  exact Nat.mul_pos (Nat.sub_pos_of_lt hd) hp.2

theorem residual_real_identity {n j : ℕ} (hmu : 0 < mu n)
    (hj : j ≤ terminalDepth n) :
    (residualSize n j : ℝ) =
      (1 - (j : ℝ) / blockCount (inputBits n)) * mu n := by
  have hm := hmu
  rw [actual_totalSize] at hm
  have hp := And.intro (Nat.pos_of_mul_pos_right hm) (Nat.pos_of_mul_pos_left hm)
  have hlt := depth_lt hp.1 (actual_depth_condition hj)
  have hJ : (blockCount (inputBits n) : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  simp only [residualSize, actual_totalSize, Nat.cast_mul, Nat.cast_sub hlt.le]
  field_simp
  <;> ring

theorem actual_switch_certified {n j : ℕ} (hmu : 0 < mu n)
    (hj : j ≤ terminalDepth n) :
    let a : ℝ := (j : ℝ) / blockCount (inputBits n)
    let t : ℝ := (actualSwitch n j : ℝ) / residualSize n j
    t ∈ Icc (0 : ℝ) (1 / 2) ∧
      boxSaving ≤ 2 * bandShift - a + (1 - a) * gamma t ∧
      (1 - a) * entropy t <
        entropyRatio * (1 + boxSaving - 2 * bandShift) + 9 * entropyRatio / mu n := by
  dsimp only
  have hm := hmu
  rw [actual_totalSize] at hm
  have hp := And.intro (Nat.pos_of_mul_pos_right hm) (Nat.pos_of_mul_pos_left hm)
  have hdepth := actual_depth_condition hj
  have hr := actual_residual_pos hmu hj
  have he := actual_residual_even n j
  have ha := depth_fraction hp.1 hdepth
  have ht := switch_ratio_mem hp.1 hdepth hr he
  have hf := phi_enclosure hp.1 hdepth hr he
  change ((switchIndex _ _ _ : ℝ) / _) ∈ _ ∧ _
  refine ⟨ht, switch_box_bound ha ht hf.1, ?_⟩
  apply switch_entropy_bound ha ht (by exact_mod_cast hmu)
  rw [← residual_real_identity hmu hj]
  exact hf.2

theorem terminal_fraction_exact {n : ℕ} (hmu : 0 < mu n) :
    (terminalDepth n : ℝ) / blockCount (inputBits n) = terminalFraction := by
  have hm := hmu
  rw [actual_totalSize] at hm
  have hJ := Nat.pos_of_mul_pos_right hm
  have hd : 20 ∣ 13 * blockCount (inputBits n) :=
    dvd_mul_of_dvd_right (blockCount_multiple_twenty (inputBits n)) _
  have hid := Nat.div_mul_cancel hd
  have hidR : (terminalDepth n : ℝ) * 20 = 13 * (blockCount (inputBits n) : ℝ) := by
    exact_mod_cast hid
  have hJR : (blockCount (inputBits n) : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  unfold terminalFraction
  field_simp
  linarith

end
end ThreeSum.Switch
end

section
/-! unit: Submission.ThreeSum.CostLedger (from Submission/Submission/ThreeSum/CostLedger.lean) -/

/-!
# Actual finite hierarchy counts

These are the binomial counts used by the concrete microblock hierarchy.
Every prefix partition is included.  The integer switch and its rounding
allowance are applied before any asymptotic estimate is made.  The counts
in this module are combinatorial work counts; the implementation's operation
counts, raw wanted incidences, and false-mass bounds are separate interfaces.
-/

namespace ThreeSum.CostLedger

open Filter Set Real ThreeSum.Parameters ThreeSum.Scales ThreeSum.Switch
open scoped Topology BigOperators

set_option maxHeartbeats 400000

def bandCount (n : ℕ) : ℕ := n ⌈/⌉ BandScales.bandSize n

def microOutputs (n : ℕ) : ℕ := (256 * muZero n).choose (muZero n)

def microPartitions (n : ℕ) : ℕ := (muZero n).choose (muZero n / 2)

def prefixChoices (n j : ℕ) : ℕ := (microOutputs n * microPartitions n) ^ j

def suffixBoxes (n j : ℕ) : ℕ :=
  (256 * residualSize n j).choose (residualSize n j - actualSwitch n j)

def prefixBoxes (n j : ℕ) : ℕ := prefixChoices n j * suffixBoxes n j

def queryTerms (n j : ℕ) : ℕ := (residualSize n j).choose (actualSwitch n j)

def allPrefixBoxes (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (terminalDepth n + 1), prefixBoxes n j

def allQueryTerms (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (terminalDepth n + 1), queryTerms n j

theorem bandCount_mul_bounds (n : ℕ) :
    n ≤ BandScales.bandSize n * bandCount n ∧
      BandScales.bandSize n * bandCount n < n + BandScales.bandSize n := by
  constructor
  · exact (ceilDiv_le_iff_le_mul (a := BandScales.bandSize n) (b := n)
      (c := bandCount n) (BandScales.bandSize_pos n)).mp le_rfl
  · have h := Nat.div_mul_le_self (n + BandScales.bandSize n - 1) (BandScales.bandSize n)
    simp only [bandCount, Nat.ceilDiv_eq_add_pred_div]
    rw [Nat.mul_comm (BandScales.bandSize n)]
    have hpos := BandScales.bandSize_pos n
    omega

theorem microOutputs_pos (n : ℕ) : 0 < microOutputs n :=
  Nat.choose_pos (by omega)

theorem microPartitions_pos (n : ℕ) : 0 < microPartitions n :=
  Nat.choose_pos (Nat.div_le_self _ _)

theorem prefixChoices_pos (n j : ℕ) : 0 < prefixChoices n j :=
  Nat.pow_pos (Nat.mul_pos (microOutputs_pos n) (microPartitions_pos n))

theorem suffixBoxes_pos (n j : ℕ) : 0 < suffixBoxes n j :=
  Nat.choose_pos (by omega)

theorem prefixBoxes_pos (n j : ℕ) : 0 < prefixBoxes n j :=
  Nat.mul_pos (prefixChoices_pos n j) (suffixBoxes_pos n j)

noncomputable section

theorem microOutputs_log_bound {n : ℕ} (hmu : 0 < mu n) :
    Real.log (microOutputs n : ℝ) ≤ 2 * E * muZero n * Real.log 2 := by
  have hprod := hmu
  rw [actual_totalSize] at hprod
  have hm := Nat.pos_of_mul_pos_left hprod
  have hmR : (0 : ℝ) < muZero n := by exact_mod_cast hm
  have hb := (BinomialEntropy.fixed_ratio_bounds (c := 256) (r := 1)
    (by norm_num) (by norm_num) hm).2
  simp only [Nat.one_mul, Nat.cast_ofNat, Nat.cast_one] at hb
  have hc := (div_le_iff₀ hmR).mp hb
  change Real.log (((256 * muZero n).choose (muZero n) : ℕ) : ℝ) ≤ _
  have hid : 2 * E * (muZero n : ℝ) * Real.log 2 =
      256 * Real.binEntropy (1 / 256) * muZero n := by
    unfold E entropy
    field_simp
    <;> ring
  rw [hid]
  exact hc

theorem microPartitions_log_bound (n : ℕ) :
    Real.log (microPartitions n : ℝ) ≤ (muZero n : ℝ) * Real.log 2 := by
  have hp : (0 : ℝ) < microPartitions n := by exact_mod_cast microPartitions_pos n
  have hb : (microPartitions n : ℝ) ≤ (2 : ℝ) ^ muZero n := by
    exact_mod_cast Nat.choose_le_two_pow (muZero n) (muZero n / 2)
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hp hb

theorem prefixChoices_log_bound {n j : ℕ} (hmu : 0 < mu n) :
    Real.log (prefixChoices n j : ℝ) ≤
      (j : ℝ) * muZero n * Real.log 2 * (2 * E + 1) := by
  have hM : (microOutputs n : ℝ) ≠ 0 := by exact_mod_cast (microOutputs_pos n).ne'
  have hG : (microPartitions n : ℝ) ≠ 0 := by exact_mod_cast (microPartitions_pos n).ne'
  simp only [prefixChoices, Nat.cast_pow, Nat.cast_mul, Real.log_pow, Real.log_mul hM hG]
  have hsum := add_le_add (microOutputs_log_bound hmu) (microPartitions_log_bound n)
  have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) j)
  nlinarith

theorem suffixBoxes_log_bound {n j : ℕ} (hmu : 0 < mu n)
    (hj : j ≤ terminalDepth n) :
    Real.log (suffixBoxes n j : ℝ) ≤
      (residualSize n j : ℝ) * Real.log 2 *
        (2 * E - gamma ((actualSwitch n j : ℝ) / residualSize n j)) := by
  have hr := actual_residual_pos hmu hj
  have hrR : (0 : ℝ) < residualSize n j := by exact_mod_cast hr
  have hprod := hmu
  rw [actual_totalSize] at hprod
  have hspec := switchIndex_spec (Nat.pos_of_mul_pos_right hprod)
    (actual_depth_condition hj) hr (actual_residual_even n j)
  have hq : actualSwitch n j ≤ residualSize n j := by
    unfold actualSwitch
    exact hspec.1.trans (Nat.div_le_self _ _)
  have hb := (BinomialEntropy.log_choose_entropy_bounds
    (show residualSize n j - actualSwitch n j ≤ 256 * residualSize n j by omega)).2
  have hratio : ((residualSize n j - actualSwitch n j : ℕ) : ℝ) /
      ((256 * residualSize n j : ℕ) : ℝ) =
        (1 - (actualSwitch n j : ℝ) / residualSize n j) / 256 := by
    rw [Nat.cast_sub hq, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    <;> ring
  rw [hratio, Nat.cast_mul, Nat.cast_ofNat] at hb
  have hid : (residualSize n j : ℝ) * Real.log 2 *
      (2 * E - gamma ((actualSwitch n j : ℝ) / residualSize n j)) =
        256 * (residualSize n j : ℝ) *
          Real.binEntropy ((1 - (actualSwitch n j : ℝ) / residualSize n j) / 256) := by
    unfold E gamma entropy
    field_simp
    <;> ring
  rw [hid]
  exact hb

theorem prefixBoxes_log_bound {n j : ℕ} (hmu : 0 < mu n)
    (hj : j ≤ terminalDepth n) :
    Real.log (prefixBoxes n j : ℝ) ≤
      (mu n : ℝ) * Real.log 2 * (2 * E + 2 * bandShift - boxSaving) := by
  have hp : (prefixChoices n j : ℝ) ≠ 0 := by exact_mod_cast (prefixChoices_pos n j).ne'
  have hs : (suffixBoxes n j : ℝ) ≠ 0 := by exact_mod_cast (suffixBoxes_pos n j).ne'
  have hb := add_le_add (prefixChoices_log_bound (j := j) hmu) (suffixBoxes_log_bound hmu hj)
  have hc := (actual_switch_certified hmu hj).2.1
  have hn : (0 : ℝ) ≤ (mu n : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) log_two_pos.le
  have hmul := mul_le_mul_of_nonneg_left hc hn
  have hid := residual_real_identity hmu hj
  have hprod : (mu n : ℝ) = (blockCount (inputBits n) : ℝ) * muZero n := by
    exact_mod_cast actual_totalSize n
  have hpos := hmu
  rw [actual_totalSize] at hpos
  have hJ : (blockCount (inputBits n) : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.pos_of_mul_pos_right hpos).ne'
  have hjid : (j : ℝ) * muZero n =
      ((j : ℝ) / blockCount (inputBits n)) * mu n := by rw [hprod]; field_simp
  have hcombine : (j : ℝ) * muZero n * Real.log 2 * (2 * E + 1) +
      (residualSize n j : ℝ) * Real.log 2 *
        (2 * E - gamma ((actualSwitch n j : ℝ) / residualSize n j)) =
      (mu n : ℝ) * Real.log 2 *
        (2 * E + (j : ℝ) / blockCount (inputBits n) -
          (1 - (j : ℝ) / blockCount (inputBits n)) *
            gamma ((actualSwitch n j : ℝ) / residualSize n j)) := by
    rw [hjid, hid]
    ring
  rw [hcombine] at hb
  simp only [prefixBoxes, Nat.cast_mul, Real.log_mul hp hs]
  linear_combination hb + hmul

theorem queryTerms_pos {n j : ℕ} (hmu : 0 < mu n)
    (hj : j ≤ terminalDepth n) : 0 < queryTerms n j := by
  have hprod := hmu
  rw [actual_totalSize] at hprod
  have hq := (switchIndex_spec (Nat.pos_of_mul_pos_right hprod)
    (actual_depth_condition hj) (actual_residual_pos hmu hj) (actual_residual_even n j)).1
  exact Nat.choose_pos (hq.trans (Nat.div_le_self _ _))

theorem queryTerms_log_bound {n j : ℕ} (hmu : 0 < mu n)
    (hj : j ≤ terminalDepth n) :
    Real.log (queryTerms n j : ℝ) ≤
      (mu n : ℝ) * Real.log 2 * (entropyRatio * (1 + boxSaving - 2 * bandShift)) +
        9 * entropyRatio * Real.log 2 := by
  have hprod := hmu
  rw [actual_totalSize] at hprod
  have hr := actual_residual_pos hmu hj
  have hq := (switchIndex_spec (Nat.pos_of_mul_pos_right hprod)
    (actual_depth_condition hj) hr (actual_residual_even n j)).1
  have hb := (BinomialEntropy.log_choose_entropy_bounds
    (hq.trans (Nat.div_le_self _ _))).2
  have hc := (actual_switch_certified hmu hj).2.2
  have hmuR : (0 : ℝ) < mu n := by exact_mod_cast hmu
  have hmul := mul_lt_mul_of_pos_left hc (mul_pos hmuR log_two_pos)
  have hid : (residualSize n j : ℝ) *
      Real.binEntropy ((actualSwitch n j : ℝ) / residualSize n j) =
      (mu n : ℝ) * Real.log 2 *
        ((1 - (j : ℝ) / blockCount (inputBits n)) *
          entropy ((actualSwitch n j : ℝ) / residualSize n j)) := by
    rw [residual_real_identity hmu hj]
    unfold entropy
    field_simp
    <;> ring
  change Real.log (queryTerms n j : ℝ) ≤
    (residualSize n j : ℝ) * Real.binEntropy ((actualSwitch n j : ℝ) / residualSize n j) at hb
  rw [hid] at hb
  have hround : (mu n : ℝ) * Real.log 2 *
      (entropyRatio * (1 + boxSaving - 2 * bandShift) + 9 * entropyRatio / mu n) =
      (mu n : ℝ) * Real.log 2 * (entropyRatio * (1 + boxSaving - 2 * bandShift)) +
        9 * entropyRatio * Real.log 2 := by field_simp
  rw [hround] at hmul
  exact hb.trans hmul.le

end
end ThreeSum.CostLedger
end

section
/-! unit: Submission.ThreeSum.HierarchyScales (from Submission/Submission/ThreeSum/HierarchyScales.lean) -/

/-!
# Finite sums and asymptotic bounds for the actual hierarchy

The finite box and query counts are summed over the executable depth range.
The only envelopes introduced here are explicit elementary functions of the
already constructed integer `mu`; all growth rates are proved from Scales.
-/

namespace ThreeSum.HierarchyScales

open Filter Set Real ThreeSum.Parameters ThreeSum.Scales ThreeSum.Switch ThreeSum.CostLedger
open scoped Topology BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def initialCap (r : ℕ) : ℕ := r ⌈/⌉ 25

def polynomialFactor (C n : ℕ) : ℕ := (mu n + 1) ^ C

theorem initialCap_bounds (r : ℕ) : r ≤ 25 * initialCap r ∧ 25 * initialCap r < r + 25 := by
  constructor
  · exact (ceilDiv_le_iff_le_mul (a := 25) (b := r)
      (c := initialCap r) (by norm_num)).mp le_rfl
  · have h := Nat.div_mul_le_self (r + 25 - 1) 25
    simp only [initialCap, Nat.ceilDiv_eq_add_pred_div]
    omega

theorem initialCap_accepted (J r : ℕ) : accepts J 0 r (initialCap r) := by
  have hh := Nat.mul_le_mul_right (r ^ 2) (initialCap_bounds r).1
  have hm := Nat.mul_le_mul_left (291 * J) hh
  unfold accepts cubicNumerator
  simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
  ring_nf at hm ⊢
  omega

theorem initialIndex_le_cap (J : ℕ) {r : ℕ} (hr : 50 ≤ r) :
    switchIndex J 0 r ≤ initialCap r := by
  apply switchIndex_le
  apply mem_candidates.mpr
  refine ⟨?_, initialCap_accepted J r⟩
  have h := (initialCap_bounds r).2
  omega

theorem residual_zero (n : ℕ) : residualSize n 0 = mu n := by
  simp only [residualSize, Nat.sub_zero, actual_totalSize]

theorem terminalDepth_le_mu {n : ℕ} (hmu : 0 < mu n) : terminalDepth n ≤ mu n := by
  have hprod := hmu
  rw [actual_totalSize] at hprod
  have hm := Nat.pos_of_mul_pos_left hprod
  have hc := Nat.mul_le_mul_left (blockCount (inputBits n)) (show 1 ≤ muZero n by omega)
  have hd := actual_depth_condition (n := n) (j := terminalDepth n) le_rfl
  rw [Nat.mul_one, ← actual_totalSize] at hc
  omega

noncomputable section

def hierarchyEnvelope (C B : ℝ) (n : ℕ) : ℝ :=
  (mu n + 1 : ℝ) * Real.exp ((mu n : ℝ) * Real.log 2 * C + B)

theorem allPrefixBoxes_envelope {n : ℕ} (hmu : 0 < mu n) :
    (allPrefixBoxes n : ℝ) ≤ hierarchyEnvelope (2 * E + 2 * bandShift - boxSaving) 0 n := by
  unfold allPrefixBoxes
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (terminalDepth n + 1),
        Real.exp ((mu n : ℝ) * Real.log 2 * (2 * E + 2 * bandShift - boxSaving)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact Real.le_exp_of_log_le (prefixBoxes_log_bound hmu (by simpa using hj))
    _ = (terminalDepth n + 1 : ℝ) *
        Real.exp ((mu n : ℝ) * Real.log 2 * (2 * E + 2 * bandShift - boxSaving)) := by simp
    _ ≤ hierarchyEnvelope (2 * E + 2 * bandShift - boxSaving) 0 n := by
      simp only [hierarchyEnvelope, add_zero]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast Nat.add_le_add_right (terminalDepth_le_mu hmu) 1

theorem allQueryTerms_envelope {n : ℕ} (hmu : 0 < mu n) :
    (allQueryTerms n : ℝ) ≤
      hierarchyEnvelope (entropyRatio * (1 + boxSaving - 2 * bandShift))
        (9 * entropyRatio * Real.log 2) n := by
  unfold allQueryTerms
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (terminalDepth n + 1),
        Real.exp ((mu n : ℝ) * Real.log 2 *
          (entropyRatio * (1 + boxSaving - 2 * bandShift)) + 9 * entropyRatio * Real.log 2) := by
      apply Finset.sum_le_sum
      intro j hj
      exact Real.le_exp_of_log_le (queryTerms_log_bound hmu (by simpa using hj))
    _ = (terminalDepth n + 1 : ℝ) *
        Real.exp ((mu n : ℝ) * Real.log 2 *
          (entropyRatio * (1 + boxSaving - 2 * bandShift)) + 9 * entropyRatio * Real.log 2) := by simp
    _ ≤ hierarchyEnvelope (entropyRatio * (1 + boxSaving - 2 * bandShift))
        (9 * entropyRatio * Real.log 2) n := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast Nat.add_le_add_right (terminalDepth_le_mu hmu) 1

theorem log_mu_add_one_rate :
    Tendsto (fun n : ℕ => Real.log (mu n + 1 : ℝ) / Real.log n) atTop (𝓝 0) := by
  have he := (BinomialEntropy.logarithmic_error_tendsto_zero
    (c := 1) (by norm_num)).comp TrimScales.mu_tendsto_atTop
  have hh := he.mul mu_log_ratio_tendsto
  simp only [zero_mul] at hh
  apply hh.congr'
  filter_upwards [TrimScales.mu_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hmu : (mu n : ℝ) ≠ 0 := by exact_mod_cast (by omega : mu n ≠ 0)
  simp only [Function.comp_def, Nat.cast_one, one_mul]
  field_simp

theorem hierarchyEnvelope_log_rate (C B : ℝ) :
    Tendsto (fun n : ℕ => Real.log (hierarchyEnvelope C B n) / Real.log n) atTop (𝓝 (C / 5)) := by
  have hm := mu_log_ratio_tendsto.const_mul (Real.log 2 * C)
  have hid : Real.log 2 * C * (1 / (5 * Real.log 2)) = C / 5 := by field_simp
  rw [hid] at hm
  have hc := Asymptotics.log_nat_tendsto_atTop.inv_tendsto_atTop.const_mul B
  have hh := log_mu_add_one_rate.add (hm.add hc)
  simp only [mul_zero, add_zero, zero_add] at hh
  convert hh using 1
  funext n
  have hp : (mu n + 1 : ℝ) ≠ 0 := by positivity
  simp only [hierarchyEnvelope, Real.log_mul hp (Real.exp_ne_zero _), Real.log_exp,
    Pi.inv_apply, add_div]
  ring

theorem eventually_real_le_rpow_of_log_rate {f : ℕ → ℝ} {a d : ℝ}
    (hf : Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) atTop (𝓝 a)) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, f n ≤ (n : ℝ) ^ (a + d) := by
  have hs := hf.eventually (gt_mem_nhds (by linarith : a < a + d))
  filter_upwards [hs, eventually_ge_atTop (2 : ℕ)] with n hn hge
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact Real.le_rpow_of_log_le (by exact_mod_cast (by omega : 0 < n))
    ((div_lt_iff₀ hlog).mp hn).le

theorem allPrefixBoxes_eventually_le {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (allPrefixBoxes n : ℝ) ≤
      (n : ℝ) ^ ((2 * E + 2 * bandShift - boxSaving) / 5 + d) := by
  have he := eventually_real_le_rpow_of_log_rate
    (hierarchyEnvelope_log_rate (2 * E + 2 * bandShift - boxSaving) 0) hd
  filter_upwards [he, TrimScales.mu_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn hmu
  exact (allPrefixBoxes_envelope (by omega : 0 < mu n)).trans hn

theorem allQueryTerms_eventually_le {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (allQueryTerms n : ℝ) ≤
      (n : ℝ) ^ ((entropyRatio * (1 + boxSaving - 2 * bandShift)) / 5 + d) := by
  have he := eventually_real_le_rpow_of_log_rate
    (hierarchyEnvelope_log_rate (entropyRatio * (1 + boxSaving - 2 * bandShift))
      (9 * entropyRatio * Real.log 2)) hd
  filter_upwards [he, TrimScales.mu_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn hmu
  exact (allQueryTerms_envelope (by omega : 0 < mu n)).trans hn

theorem polynomialFactor_log_rate (C : ℕ) :
    Tendsto (fun n : ℕ => Real.log (polynomialFactor C n : ℝ) / Real.log n) atTop (𝓝 0) := by
  have hh := log_mu_add_one_rate.const_mul (C : ℝ)
  simp only [mul_zero] at hh
  simpa only [polynomialFactor, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow,
    mul_div_assoc] using hh

theorem polynomialFactor_subpolynomial (C : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (polynomialFactor C n : ℝ) ≤ (n : ℝ) ^ d := by
  simpa only [zero_add] using eventually_le_rpow_of_log_ratio (polynomialFactor_log_rate C) hd

theorem microPartitions_subpolynomial {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (microPartitions n : ℝ) ≤ (n : ℝ) ^ d := by
  filter_upwards [localSearch_subpolynomial 1 hd,
    muZero_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn hmu
  have hpow : muZero n ≤ muZero n ^ 2 := by nlinarith
  have hc : microPartitions n ≤ localSearch 1 n := by
    exact (Nat.choose_le_two_pow _ _).trans (by simpa [localSearch] using Nat.pow_le_pow_right (by norm_num : 0 < 2) hpow)
  exact (show (microPartitions n : ℝ) ≤ localSearch 1 n by exact_mod_cast hc).trans hn

theorem initial_ratio_le {n : ℕ} (hmu : 50 ≤ mu n) :
    (actualSwitch n 0 : ℝ) / mu n ≤ initialTheta + 1 / mu n := by
  have hq := initialIndex_le_cap (blockCount (inputBits n)) hmu
  have hc := (initialCap_bounds (mu n)).2
  have hq' : actualSwitch n 0 ≤ initialCap (mu n) := by
    simpa only [actualSwitch, residual_zero] using hq
  have hbound : (25 : ℝ) * actualSwitch n 0 < (mu n : ℝ) + 25 := by exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left 25 hq') hc
  have hmuR : (0 : ℝ) < mu n := by exact_mod_cast (by omega : 0 < mu n)
  rw [div_le_iff₀ hmuR]
  have hid : (initialTheta + 1 / (mu n : ℝ)) * mu n = (mu n : ℝ) / 25 + 1 := by
    unfold initialTheta
    field_simp
  rw [hid]
  linarith

theorem initial_upper_mem {n : ℕ} (hmu : 50 ≤ mu n) :
    initialTheta + 1 / (mu n : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by
  have hm : (50 : ℝ) ≤ mu n := by exact_mod_cast hmu
  have hp : (0 : ℝ) < mu n := by linarith
  have hu : 1 / (mu n : ℝ) ≤ 1 / 50 := one_div_le_one_div_of_le (by norm_num) hm
  constructor
  · unfold initialTheta; positivity
  · unfold initialTheta; linarith

theorem initial_query_log_bound {n : ℕ} (hmu : 50 ≤ mu n) :
    Real.log (queryTerms n 0 : ℝ) ≤
      (mu n : ℝ) * Real.log 2 * entropy (initialTheta + 1 / (mu n : ℝ)) := by
  have hm : 0 < mu n := by omega
  have ht := (actual_switch_certified (j := 0) hm (by omega)).1
  rw [residual_zero] at ht
  have hupper := initial_upper_mem hmu
  have hmono := Real.binEntropy_strictMonoOn.monotoneOn
    (by simpa only [one_div] using ht)
    (by simpa only [one_div] using hupper) (initial_ratio_le hmu)
  have hprod := hm
  rw [actual_totalSize] at hprod
  have hq := (switchIndex_spec (Nat.pos_of_mul_pos_right hprod)
    (actual_depth_condition (n := n) (j := 0) (by omega))
    (actual_residual_pos hm (by omega)) (actual_residual_even n 0)).1
  have hb := (BinomialEntropy.log_choose_entropy_bounds
    (hq.trans (Nat.div_le_self _ _))).2
  change Real.log (queryTerms n 0 : ℝ) ≤
    (residualSize n 0 : ℝ) * Real.binEntropy ((actualSwitch n 0 : ℝ) / residualSize n 0) at hb
  rw [residual_zero] at hb
  have hmul := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (α := ℝ) (mu n))
  have hid : (mu n : ℝ) * Real.log 2 * entropy (initialTheta + 1 / (mu n : ℝ)) =
      (mu n : ℝ) * Real.binEntropy (initialTheta + 1 / (mu n : ℝ)) := by
    unfold entropy
    field_simp
  rw [hid]
  exact hb.trans hmul

theorem initial_entropy_tendsto :
    Tendsto (fun n : ℕ => entropy (initialTheta + 1 / (mu n : ℝ))) atTop
      (𝓝 (entropy initialTheta)) := by
  have hu := TrimScales.mu_cast_tendsto_atTop.inv_tendsto_atTop.const_add initialTheta
  simp only [add_zero] at hu
  have hc : Continuous entropy := Real.binEntropy_continuous.div_const _
  simpa only [Function.comp_def, one_div, Pi.inv_apply] using hc.continuousAt.tendsto.comp hu

theorem initial_query_eventually_le {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (queryTerms n 0 : ℝ) ≤
      (n : ℝ) ^ (entropy initialTheta / 5 + d) := by
  have hm := mu_log_ratio_tendsto.const_mul (Real.log 2)
  have hid : Real.log 2 * (1 / (5 * Real.log 2)) = (1 / 5 : ℝ) := by field_simp
  rw [hid] at hm
  have hh := hm.mul initial_entropy_tendsto
  have hrate : Tendsto
      (fun n : ℕ => ((mu n : ℝ) * Real.log 2 * entropy (initialTheta + 1 / (mu n : ℝ))) /
        Real.log n) atTop (𝓝 (entropy initialTheta / 5)) := by
    convert hh using 1
    · funext n
      ring
    · ring
  have hs := hrate.eventually (gt_mem_nhds (by linarith : entropy initialTheta / 5 < entropy initialTheta / 5 + d))
  filter_upwards [hs, TrimScales.mu_tendsto_atTop.eventually (eventually_ge_atTop 50),
    eventually_ge_atTop (2 : ℕ)] with n hn hmu hge
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hb := initial_query_log_bound hmu
  exact Real.le_rpow_of_log_le (by exact_mod_cast (by omega : 0 < n))
    (hb.trans ((div_lt_iff₀ hlog).mp hn).le)

def unroundedBandCount (n : ℕ) : ℝ := (n : ℝ) / BandScales.bandSize n

theorem unroundedBandCount_pos {n : ℕ} (hn : 0 < n) : 0 < unroundedBandCount n := by
  exact div_pos (by exact_mod_cast hn) (by exact_mod_cast BandScales.bandSize_pos n)

theorem unroundedBandCount_log_rate :
    Tendsto (fun n : ℕ => Real.log (unroundedBandCount n) / Real.log n) atTop
      (𝓝 (1 - (E + bandShift) / 5)) := by
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh := hone.sub BandScales.bandSize_log_rate
  change Tendsto (fun n : ℕ => (1 : ℝ) - Real.log (BandScales.bandSize n : ℝ) / Real.log n)
    atTop (𝓝 (1 - (E - 1 / 20) / 5)) at hh
  change Tendsto _ _ (𝓝 (1 - (E - 1 / 20) / 5))
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hbR : (BandScales.bandSize n : ℝ) ≠ 0 := by exact_mod_cast (BandScales.bandSize_pos n).ne'
  have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  simp only [unroundedBandCount, Real.log_div hnR hbR, sub_div, div_self hlog]

theorem bandCount_ge_unrounded (n : ℕ) : unroundedBandCount n ≤ (bandCount n : ℝ) := by
  have hb : (0 : ℝ) < BandScales.bandSize n := by exact_mod_cast BandScales.bandSize_pos n
  rw [unroundedBandCount, div_le_iff₀ hb]
  have hn : (n : ℝ) ≤ (BandScales.bandSize n : ℝ) * bandCount n :=
    by exact_mod_cast (bandCount_mul_bounds n).1
  simpa only [mul_comm] using hn

theorem unroundedBandCount_eventually_ge_one :
    ∀ᶠ n : ℕ in atTop, 1 ≤ unroundedBandCount n := by
  have ha : (0 : ℝ) < 1 - (E + bandShift) / 5 := by
    have he := E_bounds.2
    dsimp [bandShift]
    linarith
  have hs := unroundedBandCount_log_rate.eventually (lt_mem_nhds ha)
  filter_upwards [hs, eventually_ge_atTop (2 : ℕ)] with n hn hge
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hb : 0 < Real.log (unroundedBandCount n) := (div_pos_iff.mp hn).elim
    (fun h => h.1) (fun h => False.elim (not_lt_of_ge hlog.le h.2))
  exact ((Real.log_pos_iff (unroundedBandCount_pos (by omega : 0 < n)).le).mp hb).le

theorem bandCount_eventually_le_twice :
    ∀ᶠ n : ℕ in atTop, (bandCount n : ℝ) ≤ 2 * unroundedBandCount n := by
  filter_upwards [unroundedBandCount_eventually_ge_one] with n hn
  have hb : (0 : ℝ) < BandScales.bandSize n := by exact_mod_cast BandScales.bandSize_pos n
  have hu : (BandScales.bandSize n : ℝ) * bandCount n < (n : ℝ) + BandScales.bandSize n :=
    by exact_mod_cast (bandCount_mul_bounds n).2
  have hsmall : (bandCount n : ℝ) < unroundedBandCount n + 1 := by
    rw [unroundedBandCount]
    have hid : (n : ℝ) / BandScales.bandSize n + 1 =
      ((n : ℝ) + BandScales.bandSize n) / BandScales.bandSize n := by field_simp
    rw [hid, lt_div_iff₀ hb]
    simpa only [mul_comm] using hu
  linarith

theorem bandCount_log_rate :
    Tendsto (fun n : ℕ => Real.log (bandCount n : ℝ) / Real.log n) atTop
      (𝓝 (1 - (E + bandShift) / 5)) := by
  have he := Asymptotics.log_nat_tendsto_atTop.inv_tendsto_atTop.const_mul (Real.log 2)
  have hh := unroundedBandCount_log_rate.add he
  simp only [mul_zero, add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' unroundedBandCount_log_rate hh
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (unroundedBandCount_pos (by omega)) (bandCount_ge_unrounded n))
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  · filter_upwards [bandCount_eventually_le_twice, eventually_ge_atTop (2 : ℕ)] with n hn hge
    have hp : (0 : ℝ) < bandCount n :=
      lt_of_lt_of_le (unroundedBandCount_pos (by omega)) (bandCount_ge_unrounded n)
    have hlog := Real.log_le_log hp hn
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (unroundedBandCount_pos (by omega : 0 < n)).ne'] at hlog
    have hd := div_le_div_of_nonneg_right hlog
      (show 0 ≤ Real.log (n : ℝ) from Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    simpa only [add_div, Pi.inv_apply, div_eq_mul_inv, add_mul, add_comm] using hd

end
end ThreeSum.HierarchyScales
end

section
/-! unit: Submission.ThreeSum.MassScales (from Submission/Submission/ThreeSum/MassScales.lean) -/

/-!
# Actual wanted-incidence and false-mass majorants

The numerator of the wanted bound retains all raw A occurrences, all three
arithmetic lifts, and every schedule occurrence.  The false bound uses the
actual candidate count, integer band count, score loss, and modulus loss.
No asymptotic premise about an input-dependent mass is assumed here: the
transfer lemmas take the explicit finite inequalities from the counting
and prime-chain algorithms.
-/

namespace ThreeSum.MassScales

open Filter Real ThreeSum.Parameters ThreeSum.Scales ThreeSum.TrimScales
  ThreeSum.BandScales ThreeSum.CostLedger ThreeSum.HierarchyScales
open scoped Topology

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def wantedNumerator (n : ℕ) : ℕ :=
  9 * scheduleCount n * typedOutputs n * bandCount n ^ 2 * bandSize n

def rawTripleBound (n : ℕ) : ℕ := 3 * bandCount n ^ 2 * bandSize n ^ 3

def falseNumerator (k n : ℕ) : ℕ :=
  candidateCount n * rawTripleBound n * scoreLoss k n * primeLoss radix n

theorem scheduleCount_pos (n : ℕ) : 0 < scheduleCount n :=
  Nat.pow_pos (localLength_pos _)

theorem bandCount_pos {n : ℕ} (hn : 0 < n) : 0 < bandCount n :=
  Nat.pos_of_mul_pos_left (hn.trans_le (bandCount_mul_bounds n).1)

theorem rawTripleBound_pos {n : ℕ} (hn : 0 < n) : 0 < rawTripleBound n := by
  have hB := bandCount_pos hn
  have hb := bandSize_pos n
  unfold rawTripleBound
  positivity

theorem wantedNumerator_pos {n : ℕ} (hn : 0 < n) : 0 < wantedNumerator n := by
  have hS := scheduleCount_pos n
  have hM := typedOutputs_pos n
  have hB := bandCount_pos hn
  have hb := bandSize_pos n
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hS) hM)
    (Nat.pow_pos hB)) hb

theorem scoreLoss_pos (k n : ℕ) : 0 < scoreLoss k n := by
  unfold scoreLoss
  positivity

theorem primeLoss_pos (n : ℕ) : 0 < primeLoss radix n := by
  have hy := primeWindow_ge_two n
  unfold primeLoss
  positivity

theorem candidateCount_eventually_pos : ∀ᶠ n : ℕ in atTop, 0 < candidateCount n := by
  filter_upwards [actual_candidates_nonempty] with n hn
  exact Finset.card_pos.mpr hn

theorem falseNumerator_eventually_pos (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < falseNumerator k n := by
  filter_upwards [candidateCount_eventually_pos, eventually_ge_atTop (1 : ℕ)] with n hC hn
  have ht := rawTripleBound_pos (by omega : 0 < n)
  have hs := scoreLoss_pos k n
  have hp := primeLoss_pos n
  unfold falseNumerator
  positivity

noncomputable section

def wantedMajorant (n : ℕ) : ℝ := (wantedNumerator n : ℝ) / radix n

def falseMajorant (k n : ℕ) : ℝ := (falseNumerator k n : ℝ) / radix n

theorem nat_log_rate_const (c : ℕ) :
    Tendsto (fun n : ℕ => Real.log (c : ℝ) / Real.log n) atTop (𝓝 0) := by
  simpa only [mul_zero, Pi.inv_apply, div_eq_mul_inv] using
    Asymptotics.log_nat_tendsto_atTop.inv_tendsto_atTop.const_mul (Real.log (c : ℝ))

theorem nat_log_rate_mul {f g : ℕ → ℕ} {a b : ℝ}
    (hf : Tendsto (fun n : ℕ => Real.log (f n : ℝ) / Real.log n) atTop (𝓝 a))
    (hg : Tendsto (fun n : ℕ => Real.log (g n : ℝ) / Real.log n) atTop (𝓝 b))
    (hp : ∀ᶠ n : ℕ in atTop, 0 < f n ∧ 0 < g n) :
    Tendsto (fun n : ℕ => Real.log ((f n * g n : ℕ) : ℝ) / Real.log n) atTop (𝓝 (a + b)) := by
  apply (hf.add hg).congr'
  filter_upwards [hp] with n hn
  have hfR : (f n : ℝ) ≠ 0 := by exact_mod_cast hn.1.ne'
  have hgR : (g n : ℝ) ≠ 0 := by exact_mod_cast hn.2.ne'
  simp only [Nat.cast_mul, Real.log_mul hfR hgR, add_div]

theorem nat_log_rate_pow {f : ℕ → ℕ} {a : ℝ}
    (hf : Tendsto (fun n : ℕ => Real.log (f n : ℝ) / Real.log n) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log ((f n ^ k : ℕ) : ℝ) / Real.log n) atTop (𝓝 ((k : ℝ) * a)) := by
  simpa only [Nat.cast_pow, Real.log_pow, mul_div_assoc] using hf.const_mul (k : ℝ)

theorem candidateCount_le_window (n : ℕ) : candidateCount n ≤ 4 * primeWindow n := by
  unfold candidateCount PrimeDensity.candidates
  calc
    _ ≤ (Nat.primesLE (4 * primeWindow n)).card := Finset.card_le_card Finset.sdiff_subset
    _ ≤ 4 * primeWindow n := by
      rw [Nat.primesLE_eq_filter_Ioc_zero]
      exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem candidateCount_log_rate :
    Tendsto (fun n : ℕ => Real.log (candidateCount n : ℝ) / Real.log n) atTop (𝓝 0) := by
  have hu := nat_log_rate_mul (nat_log_rate_const 4) primeWindow_log_ratio_tendsto_zero (by
    filter_upwards [] with n
    have hy := primeWindow_ge_two n
    omega)
  simp only [zero_add] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [candidateCount_eventually_pos, eventually_ge_atTop (1 : ℕ)] with n hC hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hC))
      (Real.log_nonneg (by exact_mod_cast hn))
  · filter_upwards [candidateCount_eventually_pos, eventually_ge_atTop (1 : ℕ)] with n hC hn
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hC) (by exact_mod_cast candidateCount_le_window n))
      (Real.log_nonneg (by exact_mod_cast hn))

theorem bandSize_log_rate_shift :
    Tendsto (fun n : ℕ => Real.log (bandSize n : ℝ) / Real.log n) atTop
      (𝓝 ((E + bandShift) / 5)) := by
  simpa only [bandShift, sub_eq_add_neg] using BandScales.bandSize_log_rate

theorem wantedNumerator_log_rate :
    Tendsto (fun n : ℕ => Real.log (wantedNumerator n : ℝ) / Real.log n) atTop
      (𝓝 (2 + 2 * E / 5 - (E + bandShift) / 5)) := by
  have h1 := nat_log_rate_mul (nat_log_rate_const 9) scheduleCount_log_rate (by
    filter_upwards [] with n
    exact ⟨by norm_num, scheduleCount_pos n⟩)
  have h2 := nat_log_rate_mul h1 typedOutputs_log_ratio_tendsto (by
    filter_upwards [] with n
    exact ⟨Nat.mul_pos (by norm_num) (scheduleCount_pos n), typedOutputs_pos n⟩)
  have h3 := nat_log_rate_mul h2 (nat_log_rate_pow bandCount_log_rate 2) (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact ⟨Nat.mul_pos (Nat.mul_pos (by norm_num) (scheduleCount_pos n)) (typedOutputs_pos n),
      Nat.pow_pos (bandCount_pos (by omega))⟩)
  have h4 := nat_log_rate_mul h3 bandSize_log_rate_shift (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    refine ⟨?_, bandSize_pos n⟩
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (scheduleCount_pos n))
      (typedOutputs_pos n)) (Nat.pow_pos (bandCount_pos (by omega))))
  convert h4 using 1 <;> simp only [wantedNumerator, Nat.cast_ofNat] <;> ring

theorem rawTripleBound_log_rate :
    Tendsto (fun n : ℕ => Real.log (rawTripleBound n : ℝ) / Real.log n) atTop
      (𝓝 (2 + (E + bandShift) / 5)) := by
  have h1 := nat_log_rate_mul (nat_log_rate_const 3) (nat_log_rate_pow bandCount_log_rate 2) (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact ⟨by norm_num, Nat.pow_pos (bandCount_pos (by omega))⟩)
  have h2 := nat_log_rate_mul h1 (nat_log_rate_pow bandSize_log_rate_shift 3) (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact ⟨Nat.mul_pos (by norm_num) (Nat.pow_pos (bandCount_pos (by omega))),
      Nat.pow_pos (bandSize_pos n)⟩)
  convert h2 using 1 <;> simp only [rawTripleBound, Nat.cast_ofNat] <;> ring

theorem falseNumerator_log_rate (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log (falseNumerator k n : ℝ) / Real.log n) atTop
      (𝓝 (2 + (E + bandShift) / 5)) := by
  have h1 := nat_log_rate_mul candidateCount_log_rate rawTripleBound_log_rate (by
    filter_upwards [candidateCount_eventually_pos, eventually_ge_atTop (1 : ℕ)] with n hC hn
    exact ⟨hC, rawTripleBound_pos (by omega)⟩)
  have h2 := nat_log_rate_mul h1 (scoreLoss_log_ratio_tendsto_zero k) (by
    filter_upwards [candidateCount_eventually_pos, eventually_ge_atTop (1 : ℕ)] with n hC hn
    exact ⟨Nat.mul_pos hC (rawTripleBound_pos (by omega)), scoreLoss_pos k n⟩)
  have h3 := nat_log_rate_mul h2 primeLoss_log_ratio_tendsto_zero (by
    filter_upwards [candidateCount_eventually_pos, eventually_ge_atTop (1 : ℕ)] with n hC hn
    exact ⟨Nat.mul_pos (Nat.mul_pos hC (rawTripleBound_pos (by omega))) (scoreLoss_pos k n),
      primeLoss_pos n⟩)
  simpa only [falseNumerator, zero_add, add_zero] using h3

theorem wantedMajorant_log_rate :
    Tendsto (fun n : ℕ => Real.log (wantedMajorant n) / Real.log n) atTop
      (𝓝 (2 - (1 / 2 + bandShift) / 5)) := by
  have hh := wantedNumerator_log_rate.sub radix_log_ratio_tendsto
  have hid : (2 + 2 * E / 5 - (E + bandShift) / 5) - (E + 1 / 2) / 5 =
      2 - (1 / 2 + bandShift) / 5 := by ring
  rw [hid] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hN : (wantedNumerator n : ℝ) ≠ 0 := by exact_mod_cast (wantedNumerator_pos (by omega : 0 < n)).ne'
  have hR : (radix n : ℝ) ≠ 0 := by exact_mod_cast (radix_pos n).ne'
  simp only [wantedMajorant, Real.log_div hN hR, sub_div]

theorem falseMajorant_log_rate (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log (falseMajorant k n) / Real.log n) atTop
      (𝓝 (2 - (1 / 2 - bandShift) / 5)) := by
  have hh := (falseNumerator_log_rate k).sub radix_log_ratio_tendsto
  have hid : (2 + (E + bandShift) / 5) - (E + 1 / 2) / 5 =
      2 - (1 / 2 - bandShift) / 5 := by ring
  rw [hid] at hh
  apply hh.congr'
  filter_upwards [falseNumerator_eventually_pos k] with n hn
  have hN : (falseNumerator k n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hR : (radix n : ℝ) ≠ 0 := by exact_mod_cast (radix_pos n).ne'
  simp only [falseMajorant, Real.log_div hN hR, sub_div]

theorem wantedMajorant_eventually_le {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, wantedMajorant n ≤ (n : ℝ) ^ (2 - (1 / 2 + bandShift) / 5 + d) :=
  eventually_real_le_rpow_of_log_rate wantedMajorant_log_rate hd

theorem falseMajorant_eventually_le (k : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, falseMajorant k n ≤ (n : ℝ) ^ (2 - (1 / 2 - bandShift) / 5 + d) :=
  eventually_real_le_rpow_of_log_rate (falseMajorant_log_rate k) hd

theorem wanted_mass_le {n W : ℕ} (hW : W * radix n ≤ wantedNumerator n) :
    (W : ℝ) ≤ wantedMajorant n := by
  rw [wantedMajorant, le_div_iff₀ (show (0 : ℝ) < radix n by exact_mod_cast radix_pos n)]
  exact_mod_cast hW

theorem false_mass_le {n k P H H1 : ℕ}
    (hscore : P * H ≤ scoreLoss k n * H1)
    (hinit : H1 ≤ candidateCount n * rawTripleBound n)
    (hmod : radix n ≤ primeLoss radix n * P) :
    (H : ℝ) ≤ falseMajorant k n := by
  have hbound : H * radix n ≤ falseNumerator k n := by
    calc
      H * radix n ≤ primeLoss radix n * (P * H) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left H hmod
      _ ≤ primeLoss radix n * (scoreLoss k n * H1) := Nat.mul_le_mul_left _ hscore
      _ ≤ primeLoss radix n * (scoreLoss k n * (candidateCount n * rawTripleBound n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinit)
      _ = falseNumerator k n := by unfold falseNumerator; ring
  rw [falseMajorant, le_div_iff₀ (show (0 : ℝ) < radix n by exact_mod_cast radix_pos n)]
  exact_mod_cast hbound

end
end ThreeSum.MassScales
end


