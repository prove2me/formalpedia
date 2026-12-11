-- Prove2me | Definitions.hex_ba.hex_6f.Def_SQChunk074li
-- name    : SQChunk074li
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:57:13.305903+00:00
-- url     : https://prove2.me/theorems/ba6fb42b-f7c3-530d-a6e0-404658c04253
-- title:
--   SQChunk074li
-- statement:
--   SQChunk074li is the next block chunk after SQChunk074lh in the square-exponent development (chain ...lg->lh->li). Its sole first import is the published SERVER module Definitions.Def_SQChunk074lh (PUBLISHED run520 1st poll, job 459b58de-2999-4193-9133-6697389894fe, theorem_id 28ef5d35-8a78-505b-b9a8-2674c11291df, server sha f466cd30 == posted; server name verified from lh poll definitions = SQChunk074lh exactly as staged L1, no repoint). Bytes verbatim from prestage keeper; hb-free, zero local notation in this file (local notation CODE is canary-cleared family-wide per SQ074le PUBLISHED run516, PASS-WITH-NOTE post-as-is — noted here though li itself needs none), no waiver needed this turn (future waiver ledger: 074lc done; 075a hb750k+075b hb900k CONFIRMED embed verbatim; 081a hb550000->parent_ext CONFIRMED-NECESSARY embed verbatim per report-sq081waivers.md re-trial-5; 076b/c/d+077c+078d UNNECESSARY gate-drop-on-fresh-restage; 097a UNPROVEN record-or-HOLD, never strip/raise). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/local notation absent); gate520 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074li (4.5s) WALL 7.30s <=120s peakRSS 7383356KiB pinned v4.33.1 shared-cache squareexp sandbox (sandbox byte-identical, sha asserted; sandbox-clear 0s cwd-scoped bounded scan), FULL64 recomputed fresh == metadata handoffs/sq074li-prestage/Def_SQChunk074li/metadata.json (c7c34a05).

import Definitions.hex_28.hex_ef.Def_SQChunk074lh

set_option autoImplicit false

/-!
# Choosing one repeatable block of encoded phases

Use the same gadget, subdivision and reset rotor for the quantitative
reduction and for the encoded sequence. The neighbor allowance after
reset is chosen before fixing the incoming allowance.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Packing

def SubroundRule (F : Type) [Field F] : Prop :=
  ∀ (P : Gadget F) Δ, 3 ≤ Δ → ∀ d, ∃ d' K, 0 < K ∧
    Phase F Δ (Δ ^ degreePower) d d' P.b K P.ratio 1

def ResetRule (F : Type) [Field F] : Prop :=
  ∀ (y w Δ : ℕ) (R : Rotor F (2 ^ y) w) (c : ℝ), 0 < w → 3 ≤ Δ → 4 * coreBins Δ ≤ 2 ^ y →
    1 ≤ c → (Fintype.card R.E : ℝ) ≤ c * (2 : ℝ) ^ y * w →
    ∃ d', ∀ d, ∃ K, 0 < K ∧ Phase F Δ 3 d d' 1 K (2 * resetWidth c w) (2 * resetWidth c w)

variable {F : Type} [Field F]
namespace Sequence

variable {Δ Δ' d d' b n K K' : ℕ} {ρ C : ℝ}

theorem enlarge (q : Sequence F K Δ Δ' d d' b n ρ C) (hk : K ≤ K') :
    Sequence F K' Δ Δ' d d' b n ρ C := by
  induction q with
  | one g hb hp hu hρ hc hm => exact .one g hb hp (hu.trans hk) hρ hc (hm.trans (Nat.cast_le.mpr hk))
  | comp _ _ ih ih' => exact ih.comp ih'
  | relax _ hΔ hd hρ hc ih => exact ih.relax hΔ hd hρ hc

private theorem single {k : ℕ} (q : Phase F Δ Δ' d d' b k ρ C) (hb : 0 < b) (hk : 0 < k)
    (hρ : 0 ≤ ρ) (hc : 0 ≤ C) : ∃ K, Sequence F K Δ Δ' d d' b 1 ρ C :=
  ⟨max k ⌈4 + ρ + C⌉₊, .one q hb hk (le_max_left _ _) hρ hc
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))⟩

private theorem contractions (φ : SubroundRule F) (P : Gadget F) (Δ d : ℕ)
    (hΔ : 3 ≤ Δ) (t : ℕ) (ht : 0 < t) :
    ∃ d' K, Sequence F K Δ (Δ ^ (degreePower ^ t)) d d' (P.b ^ t) t (P.ratio ^ t) t := by
  have hp : 0 < degreePower := by decide
  have group (Δ d : ℕ) (hΔ : 3 ≤ Δ) :
      ∃ d' K, Sequence F K Δ (Δ ^ degreePower) d d' P.b 1 P.ratio 1 := by
    obtain ⟨d', k, hk, hq⟩ := φ P Δ hΔ d
    exact ⟨d', single hq P.pos hk P.ratio_bounds.1 zero_le_one⟩
  induction t, ht using Nat.le_induction with
  | base => simpa only [pow_one, Nat.cast_one] using group Δ d hΔ
  | succ t _ ih =>
    obtain ⟨e, K, p⟩ := ih
    obtain ⟨d', K', q⟩ := group (Δ ^ (degreePower ^ t)) e (hΔ.trans (Nat.le_self_pow (by positivity) _))
    refine ⟨d', max K K', ?_⟩
    have h := (p.enlarge (le_max_left K K')).comp (q.enlarge (le_max_right K K'))
    rw [← pow_mul Δ (degreePower ^ t) degreePower, ← pow_succ degreePower, ← pow_succ P.b,
      ← pow_succ' P.ratio] at h
    refine h.relax le_rfl le_rfl le_rfl ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (mul_le_of_le_one_left (Nat.cast_nonneg _) P.ratio_bounds.2.le) _

private theorem iterate (p : Sequence F K Δ Δ d d b n (1 / 2) C) (hC : 0 ≤ C)
    (j : ℕ) (hj : 0 < j) : Sequence F K Δ Δ d d (b ^ j) (n * j) ((1 / 2) ^ j) (2 * C) := by
  induction j, hj using Nat.le_induction with
  | base =>
    simp only [Nat.succ_eq_add_one, Nat.zero_add, pow_one, mul_one]
    exact p.relax le_rfl le_rfl le_rfl (by linarith)
  | succ j _ ih =>
    rw [pow_succ b, Nat.mul_succ, pow_succ' (1 / 2 : ℝ)]
    exact (ih.comp p).relax le_rfl le_rfl le_rfl (by linarith)

end Sequence

theorem sequence_recipe (ht : ¬Tagged.Hard F) (hgroup : SubroundRule F) (hreset : ResetRule F) :
    ∃ (P : Recipe F) (K d : ℕ), 0 < K ∧ 3 ≤ d ∧ 4 ^ (P.n * (K + 2) + K + 2) ≤ P.H ∧
      ∀ j : ℕ, 0 < j → Sequence F K 8 8 d d (P.b ^ j) (P.n * j) ((1 / 2) ^ j) P.C := by
  obtain ⟨P⟩ := gadget_exists F
  obtain ⟨t, y, w, R, c, ht, hw, hc, hsize, en, hdecay⟩ :=
    choose_rotor (.inr ht) 8 degreePower P.ratio 250 P.ratio_bounds.1 P.ratio_bounds.2 (by norm_num)
  let D := 8 ^ (degreePower ^ t)
  have : 0 < degreePower := by decide
  have hD : 3 ≤ D := (show 3 ≤ 8 by decide).trans (Nat.le_self_pow (by positivity) _)
  have enough : 4 * coreBins D ≤ 2 ^ y := by simpa only [coreBins, mul_assoc] using en D le_rfl
  have hR : (Fintype.card R.E : ℝ) ≤ c * (2 : ℝ) ^ y * w :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsize
  let r := 2 * resetWidth c w
  have hr : 0 ≤ r := by unfold r resetWidth; positivity
  have bound : r ≤ 250 * (1 + c + Nat.clog 2 w) := by
    unfold r resetWidth
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 w)]
  have decrease := (mul_le_mul_of_nonneg_right bound (pow_nonneg P.ratio_bounds.1 t)).trans hdecay
  let b := P.b ^ t * 1
  let n := t + 1
  let e := degreePower ^ t * (900 + 2 ^ y + 1)
  let C := r * t + r
  obtain ⟨X, g⟩ := Reduction.subrounds P 8 (by decide) t ht
  obtain ⟨Y, q⟩ := Reduction.reset R (by positivity) hw hD enough c (by linarith) (by simpa using hR)
  let H₀ := Reduction.fee X (P.ratio ^ t) t * Y
  have step : Reduction F 8 3 b n e H₀ (1 / 2) C :=
    ((g F).comp (q F)).relax le_rfl decrease le_rfl
  obtain ⟨d', reset⟩ := hreset y w D R c hw hD enough hc hR
  let d := max 3 d'
  obtain ⟨v, k, hg⟩ := Sequence.contractions hgroup P 8 d (by decide) t ht
  obtain ⟨k', hk, hq⟩ := reset v
  obtain ⟨l, hl⟩ := Sequence.single hq (by decide) hk hr hr
  let K := max k l + 1
  have seq : Sequence F K 8 8 d d b n (1 / 2) C :=
    ((hg.enlarge (show k ≤ K by unfold K; omega)).comp (hl.enlarge (by unfold K; omega))).relax
      (by decide) (le_max_right _ _) decrease le_rfl
  let H := max (Reduction.fee H₀ (1 / 2) C) (4 ^ (n * (K + 2) + K + 2))
  let recipe : Recipe F := ⟨b, n, e, H, 2 * C, fun j hj =>
    (step.iterate (by decide) (by unfold e; positivity) j hj).relax
      (Nat.pow_le_pow_left (le_max_left _ _) j) le_rfl le_rfl⟩
  exact ⟨recipe, K, d, by unfold K; omega, le_max_left _ _, le_max_right _ _, seq.iterate step.loss⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # Checking headroom at each phase boundary -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Assembly Packing

variable {F : Type} {x y : Wire} {S : Setup F x y} {T : Template F}
  {L : Limits} {P : Budget} {u d i k b v : ℕ}

theorem Enough.pos (H : Enough S L) : 0 < L.A := lt_of_lt_of_le (by positivity) H.basic

namespace Inside

variable (D : Inside S L T P u d i) (H : Enough S L) (h : i ≤ L.steps)
include D h

theorem hosts : T.scheme.m ≤ L.host :=
  D.upper.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

theorem seats : T.scheme.m + T.scheme.h ≤ L.seats S.h := by
  have ht := D.upper
  rw [mul_add] at ht
  have hh := D.height
  have hi := Nat.mul_le_mul_right L.K h
  unfold Limits.seats
  omega

theorem tags : P.tag ≤ L.maxTag :=
  D.tag.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

include H

theorem loads : P.load ≤ L.K ^ L.steps * L.start.load :=
  D.load.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right H.positive h))

theorem base : Phase.base S L.r P ≤ L.A := by
  have := D.loads H h
  have := H.basic
  unfold Phase.base
  omega

theorem rate : Phase.rate S T L.r P ≤ 3 * L.A ^ L.K := by
  have ha := (D.base H h).trans (Nat.le_self_pow H.positive.ne' L.A)
  have hs := D.spans
  have ht := (Nat.clog_mono_right 2 (Nat.add_le_add_left D.bits 1)).trans H.logarithm
  unfold Phase.rate
  omega

theorem short : Phase.short S T L.r P ≤ L.small := by
  have := D.rate H h
  have := D.tags h
  have := D.bits
  have := D.counters
  unfold Phase.short Limits.small
  omega

omit h
theorem speed (hn : i + 1 ≤ L.steps) (k : ℕ) (hk : k ≤ L.K) :
    k * P.reach ≤ L.K ^ L.steps * L.start.reach := calc
  _ ≤ L.K * (L.K ^ i * L.start.reach) := Nat.mul_le_mul hk D.origins
  _ = L.K ^ (i + 1) * L.start.reach := by rw [pow_succ', mul_assoc]
  _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right H.positive hn)

theorem charge (hn : i + 1 ≤ L.steps) (hσ : 0 ≤ L.σ) (hk : 2 ≤ L.K) :
    P.mass + 2 * P.width ≤ S.cap := by
  let Z := S.fringe.Z + L.σ
  let A := L.start.mass + L.start.width + Z
  have hZ : 0 ≤ Z := add_nonneg S.fringe.total_nonneg hσ
  have hp : P.mass + P.width + Z ≤ (L.K ^ i : ℕ) * A := D.potential
  have ha : 0 ≤ A := by
    have ht : (0 : ℝ) < (L.K ^ i : ℕ) := Nat.cast_pos.mpr (pow_pos H.positive _)
    exact nonneg_of_mul_nonneg_right ((add_nonneg (add_nonneg D.mass D.width) hZ).trans hp) ht
  calc
    _ ≤ (L.K : ℝ) * (P.mass + P.width + Z) := by
      have hK : (2 : ℝ) ≤ L.K := by exact_mod_cast hk
      nlinarith only [mul_le_mul_of_nonneg_right hK (add_nonneg (add_nonneg D.mass D.width) hZ), D.mass, hZ]
    _ ≤ (L.K : ℝ) * ((L.K ^ i : ℕ) * A) := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = (L.K ^ (i + 1) : ℕ) * A := by rw [pow_succ', Nat.cast_mul, mul_assoc]
    _ ≤ (L.K ^ L.steps : ℕ) * A :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.pow_le_pow_right H.positive hn)) ha
    _ ≤ _ := H.history

theorem input (hσ : 0 ≤ L.σ) (hn : i + 1 ≤ L.steps) (hk : k ≤ L.K) (hK : 2 ≤ L.K) (hpos : 0 < k)
    (hu : u = b * v) (hv : 0 < v) (hd : S.z ∣ v) (hU : u ∣ S.U) (hU' : u ≤ S.U) :
    Phase.Input S T P L.w L.r b u v d k L.σ := by
  have hi : i ≤ L.steps := by omega
  refine ⟨H.trivalent, H.zpos, hv, hd, hu, hU, hU', D.capacity, ?_, by have := D.height; omega,
    hk.trans H.room, hpos, D.degree, D.core, D.single, H.names, D.lower, ?_, ?_, ?_, D.reach, D.width, D.mass,
    D.charge H hn hσ hK, ?_⟩
  · have ht := (Nat.mul_le_mul_right L.r hn).trans H.height
    have hh := D.height
    rw [Nat.succ_mul] at ht
    omega
  · exact (Nat.add_le_add (D.hosts hi) (Nat.mul_le_mul_right _ hk)).trans H.upper
  · have hs : 0 < L.small := by unfold Limits.small; have := H.pos; positivity
    exact ((Nat.pow_le_pow_left (D.short H hi) k).trans (Nat.pow_le_pow_right hs hk)).trans H.labels
  · exact (Nat.mul_le_mul_left 3 (D.speed H hn k hk)).trans H.origins
  · refine le_trans ?_ H.slack
    have hh := Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.mul_le_mul_right S.z (D.loads H hi)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (D.seats hi))
    exact_mod_cast hh

end Inside
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end


