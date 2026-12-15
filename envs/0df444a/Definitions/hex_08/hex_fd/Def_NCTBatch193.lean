-- Prove2me | Definitions.hex_08.hex_fd.Def_NCTBatch193
-- name    : NCTBatch193
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:43:13.740864+00:00
-- url     : https://prove2.me/theorems/08fd929d-23d2-5f9d-8523-139dde08fc2c
-- title:
--   Extracting polynomial measurements in answer reduction
-- statement:
--   A successful strategy for the shorter answers yields low-degree measurements with controlled consistency losses. For completeness, the typed verifier can use the proof associated with an honest answer.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/AnswerReduction/SoundPoly.lean
--   Companion modules in the same revision include MIPRE.Background.AnswerReduction.SoundExtract, MIPRE.Background.AnswerReduction.TypedComplete, MIPRE.Background.AnswerReduction.Stages, MIPRE.Background.AnswerReduction.SoundRelations.

import Definitions.hex_83.hex_49.Def_NCTBatch180
import Definitions.hex_f5.hex_03.Def_NCTBatch128
import Definitions.hex_e7.hex_a0.Def_NCTBatch095
import Definitions.hex_c3.hex_75.Def_NCTBatch051
import Definitions.hex_0f.hex_a5.Def_NCTBatch063
import Definitions.hex_7c.hex_69.Def_NCTBatch111
import Definitions.hex_ed.hex_fa.Def_NCTBatch049
import Definitions.hex_fc.hex_fb.Def_NCTBatch037

/- MIPRE.Background.AnswerReduction.SoundExtract -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Soundness of answer reduction: the extracted low-degree measurements

Piece AR-5c of `planning/answer-reduction.md` (`claim:ar-3`, `claim:ar-4`): the quantum soundness
of the seeded CL test applied to each per-seed strategy of
`MIPRE/Background/AnswerReduction/SoundIsolate`, giving for each copy and each oracle half a pair of
projective measurements of polynomials, one in each player's algebra (`GA1`, `GB1` for copies
`1`–`5`, `JA`, `JB` for the sixth copy), each consistent with the other player's point
measurements and with each other, at the error `δ_sim` of that seed's failure.

The soundness of the seeded test is a hypothesis on the model, `hL : LIDT.Simul.SoundIn M`, in
the shape of `LIDT.Simul.clSoundness`: that theorem is its tensor-product instance
(`LIDT.Simul.soundIn_tensor`), and its commuting-operator form is Phase 6 of
`planning/mipco-track.md`. The extracted measurements are the ones it provides, chosen per seed.

The errors are averaged over the seeds by Jensen's inequality (`sum_deltaSim_le`): `δ_sim` is
concave in the failure, so the average error is at most the error of the average failure, which
is at most `324` times the typed failure.
-/

noncomputable section

namespace MIPRE.LIDT.Simul

open Finset

/-- **Jensen's inequality for `ε ↦ ε^b`**, `0 ≤ b ≤ 1`, on a finite family with average at most
`E`. -/
theorem sum_rpow_le {ι : Type*} [Fintype ι] {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ε : ι → ℝ)
    (hε : ∀ i, 0 ≤ ε i) {E : ℝ} (hE : ∑ i, ε i ≤ Fintype.card ι * E) :
    ∑ i, ε i ^ b ≤ Fintype.card ι * E ^ b := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    simp
  · set N : ℝ := (Fintype.card ι : ℝ) with hNdef
    have hN : 0 < N := by rw [hNdef]; exact_mod_cast h
    have hJ := (Real.concaveOn_rpow hb0 hb1).le_map_sum (t := univ) (w := fun _ => N⁻¹)
      (p := ε) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef, mul_inv_cancel₀ hN.ne'])
      (fun i _ => Set.mem_Ici.mpr (hε i))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
    have havg : N⁻¹ * ∑ i, ε i ≤ E := by
      rw [inv_mul_le_iff₀ hN]
      exact hE
    have h0 : 0 ≤ N⁻¹ * ∑ i, ε i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hε i)
    have hpow := Real.rpow_le_rpow h0 havg hb0
    calc ∑ i, ε i ^ b = N * (N⁻¹ * ∑ i, ε i ^ b) := by field_simp
      _ ≤ N * (N⁻¹ * ∑ i, ε i) ^ b := by gcongr
      _ ≤ N * E ^ b := by gcongr

/-- **`δ_sim` averages**: the average of `δ_sim` over a family of failures is at most `δ_sim` of
any bound on their average. -/
theorem sum_deltaSim_le {ι : Type*} [Fintype ι] (q m d r : ℕ) (ε : ι → ℝ) (hε : ∀ i, 0 ≤ ε i)
    {E : ℝ} (hE : ∑ i, ε i ≤ Fintype.card ι * E) :
    ∑ i, deltaSim q m d r (ε i) ≤ Fintype.card ι * deltaSim q m d r E := by
  have hb0 := clB_pos
  have hb1 := clB_lt_one
  have h := sum_rpow_le hb0.le hb1.le ε hε hE
  have hA : 0 ≤ simA * ((d * m * r : ℕ) : ℝ) ^ simA := by
    have := forty_le_simA
    positivity
  simp only [deltaSim]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left h hA
  nlinarith

theorem deltaSim_nonneg (q m d r : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ deltaSim q m d r ε := by
  have := forty_le_simA
  have h1 : 0 ≤ ε ^ clB := Real.rpow_nonneg hε _
  have h2 : 0 ≤ (q : ℝ) ^ (-clB) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h3 : 0 ≤ (2 : ℝ) ^ (-(clB * m * d)) := Real.rpow_nonneg (by norm_num) _
  have h4 : 0 ≤ ((d * m * r : ℕ) : ℝ) ^ simA := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold deltaSim
  positivity

end MIPRE.LIDT.Simul

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.LIDT SAT Pcp

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ) (P : PcpParams) (hk : 1 ≤ P.k)
  [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)} {hm' : P.m' ∣ Fintype.card (Fq P hk)}
  (S : LIDT.CL.Sel (Fq P hk) P.m hm) (S' : LIDT.CL.Sel (Fq P hk) P.m' hm')
  (check : (Fin (V.sampler.dim n) → 𝔽₂) → (Fin P.m' → Fq P hk) → (Fin (P.m' + 6) → Fq P hk) →
    Bool) (B : ℕ) (T : M.ProjStrat (typedGame V n P hk S S' check B))
  (hL : LIDT.Simul.SoundIn M)

/-- The failure of the per-seed strategy of copy `i ≤ 5` at role `r` and oracle half `y`. -/
def eps1 (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) : ℝ :=
  1 - (copyStrategy V n P hk S S' check B T r i y).value

/-- The failure of the sixth copy's per-seed strategy at oracle half `y`. -/
def eps6 (y : Fin (V.sampler.dim n) → 𝔽₂) : ℝ :=
  1 - (copyStrategy6 V n P hk S S' check B T y).value

theorem eps1_nonneg (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) :
    0 ≤ eps1 V n P hk S S' check B T r i y :=
  sub_nonneg.mpr (BipartiteModel.ProjStrat.value_le_one _)

theorem eps6_nonneg (y : Fin (V.sampler.dim n) → 𝔽₂) : 0 ≤ eps6 V n P hk S S' check B T y :=
  sub_nonneg.mpr (BipartiteModel.ProjStrat.value_le_one _)

/-- The polynomial measurements of copy `i ≤ 5`: tuples of one polynomial in `m` variables. -/
abbrev Poly1 (P : PcpParams) (hk : 1 ≤ P.k) :=
  Fin 1 → LIDT.LowIndDegPoly (F := Fq P hk) (m := P.m) (d := dPcp)

/-- The polynomial measurements of the sixth copy: `m' + 6` polynomials in `m'` variables. -/
abbrev Poly6 (P : PcpParams) (hk : 1 ≤ P.k) :=
  Fin (P.m' + 6) → LIDT.LowIndDegPoly (F := Fq P hk) (m := P.m') (d := dPcp)

omit [NeZero P.m] in
theorem card_fq : Fintype.card (Fq P hk) = 2 ^ P.k := (shoupBinField P.k hk).card_carrier

omit [NeZero P.m] in
theorem one_le_dPcp : 1 ≤ dPcp := by
  show 1 ≤ PcpParams.d
  simp [PcpParams.d]

include hL in
theorem exists_ext1 (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) :
    ∃ GA : POVMIn (Poly1 P hk) 𝒜, ∃ GB : POVMIn (Poly1 P hk) ℬ,
      IsPVMIn GA.op ∧ IsPVMIn GB.op ∧
      M.inconsistency (uniform (Fin P.m → Fq P hk))
          (Simul.tuplePOVMAIn hm (copyStrategy V n P hk S S' check B T r i y))
          (Simul.evalTuplePOVMIn GB)
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (eps1 V n P hk S S' check B T r i y)
        ∧ M.inconsistency (uniform (Fin P.m → Fq P hk)) (Simul.evalTuplePOVMIn GA)
          (Simul.tuplePOVMBIn hm (copyStrategy V n P hk S S' check B T r i y))
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (eps1 V n P hk S S' check B T r i y)
        ∧ M.inconsistency (uniform Unit) (fun _ => GA) (fun _ => GB)
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1
            (eps1 V n P hk S S' check B T r i y) :=
  hL (card_fq P hk) hm one_le_dPcp le_rfl (copyStrategy V n P hk S S' check B T r i y) _
    (eps1_nonneg V n P hk S S' check B T r i y) (by rw [eps1]; linarith)

include hL in
theorem exists_ext6 (y : Fin (V.sampler.dim n) → 𝔽₂) :
    ∃ GA : POVMIn (Poly6 P hk) 𝒜, ∃ GB : POVMIn (Poly6 P hk) ℬ,
      IsPVMIn GA.op ∧ IsPVMIn GB.op ∧
      M.inconsistency (uniform (Fin P.m' → Fq P hk))
          (Simul.tuplePOVMAIn hm' (copyStrategy6 V n P hk S S' check B T y))
          (Simul.evalTuplePOVMIn GB)
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
            (eps6 V n P hk S S' check B T y)
        ∧ M.inconsistency (uniform (Fin P.m' → Fq P hk)) (Simul.evalTuplePOVMIn GA)
          (Simul.tuplePOVMBIn hm' (copyStrategy6 V n P hk S S' check B T y))
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
            (eps6 V n P hk S S' check B T y)
        ∧ M.inconsistency (uniform Unit) (fun _ => GA) (fun _ => GB)
          ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
            (eps6 V n P hk S S' check B T y) :=
  hL (card_fq P hk) hm' one_le_dPcp (by omega) (copyStrategy6 V n P hk S S' check B T y) _
    (eps6_nonneg V n P hk S S' check B T y) (by rw [eps6]; linarith)

/-- **Alice's polynomial measurement** of copy `i ≤ 5` at role `r` and oracle half `y`. -/
def GA1 (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) : POVMIn (Poly1 P hk) 𝒜 :=
  (exists_ext1 V n P hk S S' check B T hL r i y).choose

/-- **Bob's polynomial measurement** of copy `i ≤ 5` at role `r` and oracle half `y`. -/
def GB1 (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) : POVMIn (Poly1 P hk) ℬ :=
  (exists_ext1 V n P hk S S' check B T hL r i y).choose_spec.choose

/-- **Alice's simultaneous polynomial measurement** of the sixth copy at oracle half `y`. -/
def JA (y : Fin (V.sampler.dim n) → 𝔽₂) : POVMIn (Poly6 P hk) 𝒜 :=
  (exists_ext6 V n P hk S S' check B T hL y).choose

/-- **Bob's simultaneous polynomial measurement** of the sixth copy at oracle half `y`. -/
def JB (y : Fin (V.sampler.dim n) → 𝔽₂) : POVMIn (Poly6 P hk) ℬ :=
  (exists_ext6 V n P hk S S' check B T hL y).choose_spec.choose

/-- The polynomial measurements of copies `1`–`5` are projective. -/
theorem ext1_proj (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) :
    IsPVMIn (GA1 V n P hk S S' check B T hL r i y).op ∧
      IsPVMIn (GB1 V n P hk S S' check B T hL r i y).op :=
  ⟨(exists_ext1 V n P hk S S' check B T hL r i y).choose_spec.choose_spec.1,
    (exists_ext1 V n P hk S S' check B T hL r i y).choose_spec.choose_spec.2.1⟩

/-- The simultaneous polynomial measurements of the sixth copy are projective. -/
theorem ext6_proj (y : Fin (V.sampler.dim n) → 𝔽₂) :
    IsPVMIn (JA V n P hk S S' check B T hL y).op ∧ IsPVMIn (JB V n P hk S S' check B T hL y).op :=
  ⟨(exists_ext6 V n P hk S S' check B T hL y).choose_spec.choose_spec.1,
    (exists_ext6 V n P hk S S' check B T hL y).choose_spec.choose_spec.2.1⟩

/-- The three conclusions for copies `1`–`5`. -/
theorem ext1_spec (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂) :
    M.inconsistency (uniform (Fin P.m → Fq P hk))
        (Simul.tuplePOVMAIn hm (copyStrategy V n P hk S S' check B T r i y))
        (Simul.evalTuplePOVMIn (GB1 V n P hk S S' check B T hL r i y))
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (eps1 V n P hk S S' check B T r i y)
      ∧ M.inconsistency (uniform (Fin P.m → Fq P hk))
        (Simul.evalTuplePOVMIn (GA1 V n P hk S S' check B T hL r i y))
        (Simul.tuplePOVMBIn hm (copyStrategy V n P hk S S' check B T r i y))
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (eps1 V n P hk S S' check B T r i y)
      ∧ M.inconsistency (uniform Unit) (fun _ => GA1 V n P hk S S' check B T hL r i y)
          (fun _ => GB1 V n P hk S S' check B T hL r i y)
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1
          (eps1 V n P hk S S' check B T r i y) :=
  (exists_ext1 V n P hk S S' check B T hL r i y).choose_spec.choose_spec.2.2

/-- The three conclusions for the sixth copy. -/
theorem ext6_spec (y : Fin (V.sampler.dim n) → 𝔽₂) :
    M.inconsistency (uniform (Fin P.m' → Fq P hk))
        (Simul.tuplePOVMAIn hm' (copyStrategy6 V n P hk S S' check B T y))
        (Simul.evalTuplePOVMIn (JB V n P hk S S' check B T hL y))
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
          (eps6 V n P hk S S' check B T y)
      ∧ M.inconsistency (uniform (Fin P.m' → Fq P hk))
        (Simul.evalTuplePOVMIn (JA V n P hk S S' check B T hL y))
        (Simul.tuplePOVMBIn hm' (copyStrategy6 V n P hk S S' check B T y))
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
          (eps6 V n P hk S S' check B T y)
      ∧ M.inconsistency (uniform Unit) (fun _ => JA V n P hk S S' check B T hL y)
          (fun _ => JB V n P hk S S' check B T hL y)
        ≤ Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
          (eps6 V n P hk S S' check B T y) :=
  (exists_ext6 V n P hk S S' check B T hL y).choose_spec.choose_spec.2.2

/-- **The averaged error of copies `1`–`5`**, at a role pair where the copy is tested. -/
theorem sum_deltaSim1_le {r : Role} {i : Fin 5} (hr : LDStep r i) :
    ∑ x₀, Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1
        (eps1 V n P hk S S' check B T r i ((roleFamily (V.sampler.cl n) r).eval x₀))
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) *
        Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (324 * (1 - T.value)) :=
  Simul.sum_deltaSim_le _ _ _ _ _ (fun _ => eps1_nonneg V n P hk S S' check B T _ _ _)
    (sum_one_sub_value_copyStrategy_le V n P hk S S' check B T hr)

/-- **The averaged error of the sixth copy.** -/
theorem sum_deltaSim6_le :
    ∑ x₀, Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
        (eps6 V n P hk S S' check B T ((roleFamily (V.sampler.cl n) .oracle).eval x₀))
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) *
        Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6) (324 * (1 - T.value)) :=
  Simul.sum_deltaSim_le _ _ _ _ _ (fun _ => eps6_nonneg V n P hk S S' check B T _)
    (sum_one_sub_value_copyStrategy6_le V n P hk S S' check B T)

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.TypedComplete -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Completeness of the typed answer-reduced game

Piece AR-4 of `planning/answer-reduction.md`: a value-`1` PCC strategy of the input verifier gives
one of the (doubled) typed answer-reduced game (`exists_typedGame_perfectPCC`), for any PCP proofs
of the accepted answer pairs — the paper's completeness argument for `thm:ar`
(`ld_compiler.tex`), with the PCP's completeness left as a hypothesis (`ProofGood`), discharged in
`MIPRE/Background/AnswerReduction/Complete`.

The strategy is the oracularized game's honest strategy (`SeededGame.oracleStrategy`, the
oracularization's completeness), read through the question map that keeps a question's role and
its oracle half (`SyncStrategy.pushQ`), and answered honestly (`honestAns`) from data computed from
the role, the oracle half and the outcome (`hdata`):

* an oracle answering the pair `(a, b)` at seed `x` holds the PCP proof `pfOf x a b` (`ofProof`);
* an isolated player answering `a` holds the low-degree encoding of `a` at its own copy
  (`ofAnswer`), and zero elsewhere.

Two questions of positive weight are read off one seed; their oracle halves are then an
oracularized question pair of positive weight, and their PCP halves questions of one PCP vector.
There the oracularized predicate's checks are exactly the consistency `accepts_honestAns` needs.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.LIDT MIPRE.LowDegree SAT Pcp Cost

/-! ## The oracularized question distribution -/

theorem SeededGame.oDist_oquestion_pos {W A : Type*} [Fintype W] [DecidableEq W]
    (G : SeededGame W A) (r₁ r₂ : Role) (z : W) :
    0 < G.oDist (G.oquestion r₁ z) (G.oquestion r₂ z) := by
  rw [SeededGame.oDist]
  have hc : (0 : ℝ) < Fintype.card (Role × Role × W) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(r₁, r₂, z)⟩)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun s : Role × Role × W =>
    (Fintype.card (Role × Role × W) : ℝ)⁻¹ *
      if (G.oquestion s.1 s.2.2, G.oquestion s.2.1 s.2.2) =
        (G.oquestion r₁ z, G.oquestion r₂ z) then 1 else 0)
    (fun s _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)) (mem_univ (r₁, r₂, z)))
  rw [if_pos rfl, mul_one]
  positivity

theorem SampledGame.exists_of_dist_pos {Sd X Y : Type*} [Fintype Sd] [Fintype X] [Fintype Y]
    {qA : Sd → X} {qB : Sd → Y} {x : X} {y : Y} (h : 0 < SampledGame.dist qA qB x y) :
    ∃ s, qA s = x ∧ qB s = y := by
  by_contra hc
  push Not at hc
  refine absurd (Finset.sum_eq_zero fun s _ => ?_) (ne_of_gt (pos_of_mul_pos_right h
    (inv_nonneg.mpr (Nat.cast_nonneg _))))
  have hne : (qA s, qB s) ≠ (x, y) := fun he => hc s (Prod.ext_iff.mp he).1 (Prod.ext_iff.mp he).2
  simp [hne]

/-! ## The players' data -/

variable {P : PcpParams} (hk : 1 ≤ P.k)

/-- The embedding of the `i`-th block of `m` coordinates into the `m'` of the sixth copy. -/
def blockEmb (i : Fin 5) : Fin P.m → Fin P.m' := fun j => ⟨i * P.m + j, by
  have h1 : (i : ℕ) * P.m ≤ 4 * P.m := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp i.isLt)
  have h2 : (j : ℕ) < P.m := j.isLt
  simp only [PcpParams.m']
  omega⟩

theorem blockEmb_injective (i : Fin 5) : Function.Injective (blockEmb (P := P) i) := by
  intro j j' h
  simp only [blockEmb, Fin.mk.injEq, Nat.add_left_cancel_iff] at h
  exact Fin.ext h

/-- **An oracle's data**, from a PCP proof: the answer polynomials, and for the sixth copy the
answer polynomials read on their blocks followed by the constraint polynomials. -/
def ofProof (pf : PcpProof P (Fq P hk)) : HPolys P (Fq P hk) where
  g := pf.g
  c j := if h : (j : ℕ) < 5 then MvPolynomial.rename (blockEmb ⟨j, h⟩) (pf.g ⟨j, h⟩)
    else pf.c ⟨j - 5, by have := j.isLt; omega⟩

/-- **An isolated player's data**: the low-degree encoding of its answer at its own copy `v`. -/
def ofAnswer (v : Fin 5) (a : BitStr) : HPolys P (Fq P hk) where
  g j := if j = v then ldEnc (answerVec (Fq P hk) P.m a) else 0
  c _ := 0

/-- A PCP proof is good for the pair `(a, b)` at seed `x`: its first two answer polynomials encode
`a` and `b`, and every point's evaluations pass the check. -/
def ProofGood {X : Type*} (check : X → (Fin P.m' → Fq P hk) → (Fin (P.m' + 6) → Fq P hk) → Bool)
    (x : X) (a b : BitStr) (pf : PcpProof P (Fq P hk)) : Prop :=
  pf.g 0 = ldEnc (answerVec (Fq P hk) P.m a) ∧ pf.g 1 = ldEnc (answerVec (Fq P hk) P.m b) ∧
    ∀ z, check x z (fun j => MvPolynomial.eval z ((ofProof hk pf).c j)) = true

theorem degreeOf_rename_le {m m' d : ℕ} {f : Fin m → Fin m'} (hf : Function.Injective f)
    {p : MvPolynomial (Fin m) (Fq P hk)} (hp : ∀ i, p.degreeOf i ≤ d) (i' : Fin m') :
    (MvPolynomial.rename f p).degreeOf i' ≤ d := by
  classical
  by_cases h : ∃ i, f i = i'
  · obtain ⟨i, rfl⟩ := h
    rw [MvPolynomial.degreeOf_rename_of_injective hf]
    exact hp i
  · push Not at h
    rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    rw [MvPolynomial.support_rename_of_injective hf] at hs
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa using h)]
    exact Nat.zero_le _

theorem lowDeg_ofProof (pf : PcpProof P (Fq P hk)) : (ofProof hk pf).LowDeg := by
  refine ⟨fun j i => pf.degreeOf_g j i, fun j i => ?_⟩
  simp only [ofProof]
  split_ifs
  · exact degreeOf_rename_le hk (blockEmb_injective _) (pf.degreeOf_g _) i
  · exact pf.degreeOf_c _ i

theorem lowDeg_ofAnswer (v : Fin 5) (a : BitStr) : (ofAnswer hk (P := P) v a).LowDeg := by
  refine ⟨fun j i => ?_, fun _ i => by simp [ofAnswer]⟩
  simp only [ofAnswer]
  split_ifs
  · exact (degreeOf_ldEnc_le _ i).trans (by decide)
  · simp

theorem oracle_ofProof {X : Type*}
    {check : X → (Fin P.m' → Fq P hk) → (Fin (P.m' + 6) → Fq P hk) → Bool} {x : X}
    {a b : BitStr} {pf : PcpProof P (Fq P hk)} (h : ProofGood hk check x a b pf) :
    (ofProof hk pf).Oracle (check x) := by
  refine ⟨fun j z => ?_, h.2.2⟩
  simp only [ofProof, HPolys.idx6, j.isLt, dite_true, MvPolynomial.eval_rename]
  rfl

/-! ## The answer length -/

theorem cnt_le (t : PcpTy) : cnt P t ≤ (P.m' + 6) * (P.m' * 7 + 1) := by
  have hm := P.five_mul_m_le
  have h5 : 5 ≤ P.m' := by simp only [PcpParams.m']; omega
  obtain ⟨i, τ⟩ := t
  unfold cnt
  split_ifs <;> cases τ <;> simp only [dPcp, PcpParams.d] <;> nlinarith

/-- **Honest answers fit the answer cut** `32 (k + 1)(m' + 7)^2`. -/
theorem length_enc_honestAns_le [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)}
    {hm' : P.m' ∣ Fintype.card (Fq P hk)} (S : LIDT.CL.Sel (Fq P hk) P.m hm)
    (S' : LIDT.CL.Sel (Fq P hk) P.m' hm') (H : HPolys P (Fq P hk)) (t : PcpTy)
    (y : Coord P → Fq P hk) :
    (enc (fld P hk) (honestAns S S' H t y)).length ≤
      32 * ((P.k + 1) * (P.m' + 7) * (P.m' + 7)) := by
  have h1 := length_enc_le (fld P hk) (honestAns S S' H t y)
  rw [length_elems (fld P hk) (ansFmt_honestAns S S' H t y)] at h1
  have h2 := cnt_le (P := P) t
  have h3 : (P.k + 1) * cnt P t ≤ (P.k + 1) * ((P.m' + 6) * (P.m' * 7 + 1)) :=
    Nat.mul_le_mul_left _ h2
  nlinarith

/-! ## The players' data, from the oracularized strategy's outcomes -/

section Game

variable {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ) (P : PcpParams) (hk : 1 ≤ P.k) {B : ℕ}
  (pfOf : (Fin (V.sampler.dim n) → 𝔽₂) → BitStr → BitStr → PcpProof P (Fq P hk))

/-- **A player's data**, from its role, the oracle half of its question and the oracularized
strategy's outcome. -/
def hdata : Role → (Fin (V.sampler.dim n) → 𝔽₂) → OAns (Verifier.Answers B) → HPolys P (Fq P hk)
  | .oracle, x, .pair a b => ofProof hk (pfOf x a.1 b.1)
  | .alice, _, .single a => ofAnswer hk 0 a.1
  | .bob, _, .single b => ofAnswer hk 1 b.1
  | _, _, _ => ⟨0, 0⟩

theorem lowDeg_hdata (r : Role) (x : Fin (V.sampler.dim n) → 𝔽₂) (u : OAns (Verifier.Answers B)) :
    (hdata V n P hk pfOf r x u).LowDeg := by
  have h0 : (⟨0, 0⟩ : HPolys P (Fq P hk)).LowDeg :=
    ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  cases r <;> cases u
  · exact lowDeg_ofProof hk _
  · exact h0
  · exact h0
  · exact lowDeg_ofAnswer hk _ _
  · exact h0
  · exact lowDeg_ofAnswer hk _ _

variable {check : (Fin (V.sampler.dim n) → 𝔽₂) → (Fin P.m' → Fq P hk) →
  (Fin (P.m' + 6) → Fq P hk) → Bool}

/-- **The oracularized predicate's checks are the consistency of the data**, on a question pair
read off one seed, when every accepted pair's proof is good. -/
theorem consistent_of_oaccepts
    (hpf : ∀ x (a b : Verifier.Answers B), (V.seeded n B).D ((V.sampler.cl n .alice).eval x)
      ((V.sampler.cl n .bob).eval x) a b = true → ProofGood hk check x a.1 b.1 (pfOf x a.1 b.1))
    (r₁ r₂ : Role) (x₀ : Fin (V.sampler.dim n) → 𝔽₂) {u v : OAns (Verifier.Answers B)}
    (h : (V.seeded n B).oaccepts ((V.seeded n B).oquestion r₁ x₀) ((V.seeded n B).oquestion r₂ x₀)
      u v = true) :
    Consistent r₁ r₂ (hdata V n P hk pfOf r₁ ((V.seeded n B).oquestion r₁ x₀).2 u)
      (hdata V n P hk pfOf r₂ ((V.seeded n B).oquestion r₂ x₀).2 v) := by
  simp only [SeededGame.oaccepts, Bool.and_eq_true, SeededGame.oquestion_fst] at h
  obtain ⟨⟨⟨⟨⟨⟨hsu, hsv⟩, hgu⟩, hgv⟩, heq⟩, hov⟩, -⟩ := h
  refine ⟨fun hr => ?_, fun w hr hw => ?_⟩
  · subst hr
    simp only [if_true, decide_eq_true_eq] at heq
    rw [heq]
  · subst hr
    have key : ∀ (c : Verifier.Answers B) (v' : Fin 5) (a b : Verifier.Answers B),
        (c = if v' = 0 then a else b) → (v' = 0 ∨ v' = 1) → u = .pair a b →
        (ofAnswer hk v' c.1).g v' = (hdata V n P hk pfOf .oracle x₀ u).g v' := by
      rintro c v' a b hc hv' rfl
      simp only [SeededGame.gameCheck, SeededGame.oquestion] at hgu
      have hg := hpf x₀ a b hgu
      simp only [ofAnswer, if_true, hdata, ofProof]
      rcases hv' with rfl | rfl
      · rw [hg.1, hc, if_pos rfl]
      · rw [hg.2.1, hc, if_neg (by decide)]
    cases r₂ with
    | oracle => simp [roleIdx] at hw
    | alice =>
      simp only [roleIdx, Option.some.injEq] at hw
      subst hw
      rcases u with ⟨a, b⟩ | a <;> rcases v with ⟨c, d⟩ | c <;>
        simp only [SeededGame.shapeOk, Bool.false_eq_true] at hsu hsv
      simp only [SeededGame.oquestion, SeededGame.oracleVsPlayer, decide_eq_true_eq] at hov
      exact key c 0 a b (by rw [if_pos rfl, hov]) (.inl rfl) rfl
    | bob =>
      simp only [roleIdx, Option.some.injEq] at hw
      subst hw
      rcases u with ⟨a, b⟩ | a <;> rcases v with ⟨c, d⟩ | c <;>
        simp only [SeededGame.shapeOk, Bool.false_eq_true] at hsu hsv
      simp only [SeededGame.oquestion, SeededGame.oracleVsPlayer, decide_eq_true_eq] at hov
      exact key c 1 a b (by rw [if_neg (by decide), hov]) (.inr rfl) rfl

/-- An oracle's data passes its PCP check, at a question pair the oracularized predicate
accepts. -/
theorem oracle_hdata
    (hpf : ∀ x (a b : Verifier.Answers B), (V.seeded n B).D ((V.sampler.cl n .alice).eval x)
      ((V.sampler.cl n .bob).eval x) a b = true → ProofGood hk check x a.1 b.1 (pfOf x a.1 b.1))
    (r₂ : Role) (x₀ : Fin (V.sampler.dim n) → 𝔽₂) {u v : OAns (Verifier.Answers B)}
    (h : (V.seeded n B).oaccepts ((V.seeded n B).oquestion .oracle x₀)
      ((V.seeded n B).oquestion r₂ x₀) u v = true) :
    (hdata V n P hk pfOf .oracle x₀ u).Oracle (check x₀) := by
  simp only [SeededGame.oaccepts, Bool.and_eq_true, SeededGame.oquestion_fst] at h
  obtain ⟨⟨⟨⟨⟨⟨hsu, -⟩, hgu⟩, -⟩, -⟩, -⟩, -⟩ := h
  rcases u with ⟨a, b⟩ | a
  · simp only [SeededGame.gameCheck, SeededGame.oquestion] at hgu
    exact oracle_ofProof hk (hpf x₀ a b hgu)
  · simp [SeededGame.shapeOk] at hsu

theorem SeededGame.oaccepts_comm {W A : Type*} [Fintype W] [DecidableEq W] [Fintype A]
    [DecidableEq A] (G : SeededGame W A) (p q : Role × W) (u v : OAns A) :
    G.oaccepts p q u v = G.oaccepts q p v u := by
  unfold SeededGame.oaccepts
  rw [show (if p.1 = q.1 then decide (u = v) else true) =
      (if q.1 = p.1 then decide (v = u) else true) by
    by_cases h : p.1 = q.1
    · rw [if_pos h, if_pos h.symm]
      exact decide_eq_decide.mpr eq_comm
    · rw [if_neg h, if_neg (Ne.symm h)]]
  cases SeededGame.shapeOk p.1 u <;> cases SeededGame.shapeOk q.1 v <;>
    cases G.gameCheck p u <;> cases G.gameCheck q v <;>
    cases SeededGame.oracleVsPlayer p q u v <;> cases SeededGame.oracleVsPlayer q p v u <;>
    simp

end Game

section Strategy

variable {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ) (P : PcpParams) (hk : 1 ≤ P.k) {B : ℕ}
  (pfOf : (Fin (V.sampler.dim n) → 𝔽₂) → BitStr → BitStr → PcpProof P (Fq P hk))
  [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)} {hm' : P.m' ∣ Fintype.card (Fq P hk)}
  (S : LIDT.CL.Sel (Fq P hk) P.m hm) (S' : LIDT.CL.Sel (Fq P hk) P.m' hm')

/-- **The honest answer** to a typed question, from the oracularized strategy's outcome. -/
def honestQ (p : Detyping.Question ArTy (Fin (dim V n P))) (u : OAns (Verifier.Answers B)) :
    Ans P (Fq P hk) :=
  honestAns S S' (hdata V n P hk pfOf p.1.1 (oraclePart V n P p.2) u) p.1.2 (pcpPart V n P hk p.2)

/-- Two typed questions of positive weight are read off one seed. -/
theorem exists_of_typedGame_mu_pos
    {check : (Fin (V.sampler.dim n) → 𝔽₂) → (Fin P.m' → Fq P hk) →
      (Fin (P.m' + 6) → Fq P hk) → Bool} {Bout : ℕ}
    {p q : Detyping.Question ArTy (Fin (dim V n P))}
    (h : 0 < (typedGame V n P hk S S' check Bout).μ p q) :
    ∃ t₁ t₂ z, p = (t₁, (cl V n P hk S S' t₁).eval z) ∧ q = (t₂, (cl V n P hk S S' t₂).eval z) := by
  change 0 < SampledGame.dist
    (CL.Detyping.typedQuestion (E := graph) (fun _ => cl V n P hk S S') false)
    (CL.Detyping.typedQuestion (E := graph) (fun _ => cl V n P hk S S') true) p q at h
  obtain ⟨s, hp, hq⟩ := SampledGame.exists_of_dist_pos h
  exact ⟨s.1.val.1, s.1.val.2, s.2, hp.symm, hq.symm⟩

variable {V n P hk S S'} in
theorem oraclePart_cl (t : ArTy) (z : Fin (dim V n P) → 𝔽₂) :
    oraclePart V n P ((cl V n P hk S S' t).eval z) =
      ((V.seeded n B).oquestion t.1 (oraclePart V n P z)).2 := by
  rw [oraclePart_eval, ← SeededGame.roleFamily_question (V.sampler.cl n) (V.game n B).D t.1]

/-- **Completeness of the typed answer-reduced game**: a value-`1` PCC strategy of `𝒱_n`, and
good PCP proofs of the pairs it accepts, give a value-`1` PCC strategy of the doubled typed game
at any answer cut above `32 (k + 1)(m' + 7)^2`. -/
theorem exists_typedGame_perfectPCC
    {check : (Fin (V.sampler.dim n) → 𝔽₂) → (Fin P.m' → Fq P hk) →
      (Fin (P.m' + 6) → Fq P hk) → Bool} (Bout : ℕ)
    (hBout : 32 * ((P.k + 1) * (P.m' + 7) * (P.m' + 7)) ≤ Bout) (hV : V.HasPerfectPCC n B)
    (hpf : ∀ x (a b : Verifier.Answers B), (V.seeded n B).D ((V.sampler.cl n .alice).eval x)
      ((V.sampler.cl n .bob).eval x) a b = true → ProofGood hk check x a.1 b.1 (pfOf x a.1 b.1)) :
    ∃ R : SyncStrategy (typedGame V n P hk S S' check Bout).doubled, R.IsPCC ∧ R.value = 1 := by
  obtain ⟨T, hT, hval⟩ := hV
  let g : Bool × Detyping.Question ArTy (Fin (dim V n P)) → Role × V.Questions n :=
    fun p => (p.2.1.1, oraclePart V n P p.2.2)
  let f : Bool × Detyping.Question ArTy (Fin (dim V n P)) → OAns (Verifier.Answers B) →
      Verifier.Answers Bout := fun p u =>
    ⟨enc (fld P hk) (honestQ V n P hk pfOf S S' p.2 u),
      (length_enc_honestAns_le hk S S' _ _ _).trans hBout⟩
  have hsupp : ∀ p q : Bool × Detyping.Question ArTy (Fin (dim V n P)),
      0 < (typedGame V n P hk S S' check Bout).doubled.μ p q →
      p.1 = false ∧ q.1 = true ∧ ∃ t₁ t₂ z, p.2 = (t₁, (cl V n P hk S S' t₁).eval z) ∧
        q.2 = (t₂, (cl V n P hk S S' t₂).eval z) := by
    intro p q h
    rw [Game.doubled_μ] at h
    split_ifs at h with hb
    · exact ⟨hb.1, hb.2, exists_of_typedGame_mu_pos V n P hk S S' h⟩
    · exact absurd h (lt_irrefl 0)
  have hg : ∀ (b : Bool) (t : ArTy) (z : Fin (dim V n P) → 𝔽₂),
      g (b, (t, (cl V n P hk S S' t).eval z)) =
        (V.seeded n B).oquestion t.1 (oraclePart V n P z) := by
    intro b t z
    exact Prod.ext (SeededGame.oquestion_fst _ _ _).symm (oraclePart_cl t z)
  refine ⟨((V.seeded n B).oracleStrategy T hT).pushQ _ g f,
    SyncStrategy.isPCC_pushQ ((V.seeded n B).isPCC_oracleStrategy T hT) _ g f ?_,
    SyncStrategy.value_pushQ_eq_one _ _ g f ?_ ?_⟩
  · rintro ⟨b₁, p⟩ ⟨b₂, q⟩ hpq
    obtain ⟨-, -, t₁, t₂, z, rfl, rfl⟩ := hsupp _ _ hpq
    rw [hg, hg]
    exact SeededGame.oDist_oquestion_pos _ _ _ _
  · intro x y hxy a b hD
    exact (V.seeded n B).oracleOp_mul_eq_zero T hT hval hxy hD
  · rintro ⟨b₁, p⟩ ⟨b₂, q⟩ hpq
    obtain ⟨hb₁, hb₂, t₁, t₂, z, hp, hq⟩ := hsupp _ _ hpq
    simp only at hb₁ hb₂ hp hq
    subst hb₁ hb₂ hp hq
    rw [hg, hg]
    refine ⟨SeededGame.oDist_oquestion_pos _ _ _ _, fun u v _ _ hD => ?_⟩
    simp only [Game.doubled_D, true_and, if_true]
    change typedPred V n P hk S S' check Bout _ _ (f _ u) (f _ v) = true
    have hD' : (V.seeded n B).oaccepts ((V.seeded n B).oquestion t₁.1 (oraclePart V n P z))
        ((V.seeded n B).oquestion t₂.1 (oraclePart V n P z)) u v = true := hD
    have hD'' := hD'
    rw [SeededGame.oaccepts_comm] at hD''
    refine typedPred_enc V n P hk S S' check ?_ _ _
    simp only [decodeQ, honestQ, pcpPart_eval]
    rw [oraclePart_cl (B := B) t₁ z, oraclePart_cl (B := B) t₂ z]
    obtain ⟨r₁, i₁⟩ := t₁
    obtain ⟨r₂, i₂⟩ := t₂
    refine accepts_honestAns S S' check (r₁, i₁) (r₂, i₂) _ _ _ _ _
      (lowDeg_hdata V n P hk pfOf _ _ _) (lowDeg_hdata V n P hk pfOf _ _ _) ?_ ?_
      (consistent_of_oaccepts V n P hk pfOf hpf r₁ r₂ _ hD')
      (consistent_of_oaccepts V n P hk pfOf hpf r₂ r₁ _ hD'')
    · rintro (rfl : r₁ = .oracle)
      exact oracle_hdata V n P hk pfOf hpf r₂ _ hD'
    · rintro (rfl : r₂ = .oracle)
      exact oracle_hdata V n P hk pfOf hpf r₁ _ hD''

end Strategy

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.Stages -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The queries of a copy of the PCP sampler, run by run

Piece AR-3d of `planning/answer-reduction.md`. A copy of the seeded test in the PCP sampler is a
run `[o, o + sz)` of the concatenated registers with a seed `c` (`regsAt`). This file writes
what its presentation's queries return in the three runs of `MIPRE/Background/AnswerReduction/
Layout` (`ptOf6`, `dirOf6`, `seedsOf`), which is the form a program computes:

* the marginals (`comps_marginal`): the seed on the seed run, the cut-down direction placed at
  `o` on the direction run for a diagonal line, the line's base point placed at `o` on the point
  run;
* the stage maps from a prefix (`comps_map_zero`, `comps_map_one`, `comps_map_two`);
* the factor spaces, run by run (`mem_coordSet_*`, `mem_dirSet_*`, `mem_finalSet_*`).
-/

noncomputable section

namespace MIPRE.AnswerReduction.Pcp

open Finset MIPRE.LIDT MIPRE.LIDT.CL SAT MIPRE.CL

/-! ## Placing and slicing vectors -/

section Vec

variable {F : Type*} [Zero F]

/-- A vector of length `sz` placed at offset `o` of `Fin N`, zero elsewhere. -/
def placeV {N sz : ℕ} (o : ℕ) (w : Fin sz → F) : Fin N → F :=
  fun r => if h : o ≤ r ∧ (r : ℕ) < o + sz then w ⟨r - o, by omega⟩ else 0

/-- The run `[o, o + sz)` of a vector of length `N`. -/
def sliceV {N : ℕ} (o sz : ℕ) (h : o + sz ≤ N) (v : Fin N → F) : Fin sz → F :=
  fun j => v ⟨o + j, by omega⟩

end Vec

variable (P : PcpParams) {F : Type*} [Field F]

/-! ## The runs of the three kinds of vectors a copy writes -/

@[simp] theorem ptOf6_add (x y : Coord P → F) : ptOf6 P (x + y) = ptOf6 P x + ptOf6 P y := rfl
@[simp] theorem dirOf6_add (x y : Coord P → F) : dirOf6 P (x + y) = dirOf6 P x + dirOf6 P y :=
  rfl
@[simp] theorem seedsOf_add (x y : Coord P → F) : seedsOf P (x + y) = seedsOf P x + seedsOf P y :=
  rfl
@[simp] theorem ptOf6_zero : ptOf6 P (0 : Coord P → F) = 0 := rfl
@[simp] theorem dirOf6_zero : dirOf6 P (0 : Coord P → F) = 0 := rfl
@[simp] theorem seedsOf_zero : seedsOf P (0 : Coord P → F) = 0 := rfl

variable (o sz : ℕ) (c : Fin 6) (h : o + sz ≤ P.m')

omit [Field F] in
theorem dirOf_regsAt (x : Coord P → F) :
    (regsAt P o sz c h).dirOf x = sliceV o sz h (dirOf6 P x) := rfl

theorem pt6_eq_iff (r : Fin P.m') (j : Fin sz) :
    (regsAt P o sz c h).pt j = pt6 P r ↔ (r : ℕ) = o + j := by
  constructor
  · intro he
    have := pt6_injective P he
    rw [← this]
  · intro he
    change pt6 P _ = _
    congr 1
    exact Fin.ext he.symm

theorem dir6_eq_iff (r : Fin P.m') (j : Fin sz) :
    (regsAt P o sz c h).dir j = dir6 P r ↔ (r : ℕ) = o + j := by
  constructor
  · intro he
    have := dir6_injective P he
    rw [← this]
  · intro he
    change dir6 P _ = _
    congr 1
    exact Fin.ext he.symm

theorem ptOf6_putPt (w : Fin sz → F) :
    ptOf6 P ((regsAt P o sz c h).putPt w) = placeV o w := by
  funext r
  simp only [ptOf6, placeV]
  split_ifs with hr
  · have := (regsAt P o sz c h).putPt_pt w ⟨r - o, by omega⟩
    rw [← this]
    exact congrArg ((regsAt P o sz c h).putPt w) ((pt6_eq_iff P o sz c h r ⟨r - o, by omega⟩).mpr
      (by show (r : ℕ) = o + (r - o); omega)).symm
  · exact (regsAt P o sz c h).putPt_of_not (fun j hj => hr (by
      have := (pt6_eq_iff P o sz c h r j).mp hj
      omega)) w

theorem dirOf6_putDir (w : Fin sz → F) :
    dirOf6 P ((regsAt P o sz c h).putDir w) = placeV o w := by
  funext r
  simp only [dirOf6, placeV]
  split_ifs with hr
  · have := (regsAt P o sz c h).putDir_dir w ⟨r - o, by omega⟩
    rw [← this]
    exact congrArg ((regsAt P o sz c h).putDir w) ((dir6_eq_iff P o sz c h r ⟨r - o, by omega⟩).mpr
      (by show (r : ℕ) = o + (r - o); omega)).symm
  · exact (regsAt P o sz c h).putDir_of_not (fun j hj => hr (by
      have := (dir6_eq_iff P o sz c h r j).mp hj
      omega)) w

theorem dirOf6_putPt (w : Fin sz → F) : dirOf6 P ((regsAt P o sz c h).putPt w) = 0 := by
  funext r
  exact (regsAt P o sz c h).putPt_of_not (fun j hj => (regs6 P).pt_ne_dir _ _ hj) w

theorem seedsOf_putPt (w : Fin sz → F) : seedsOf P ((regsAt P o sz c h).putPt w) = 0 := by
  funext c'
  exact (regsAt P o sz c h).putPt_of_not (fun j => pt6_ne_coord P _ c') w

theorem ptOf6_putDir (w : Fin sz → F) : ptOf6 P ((regsAt P o sz c h).putDir w) = 0 := by
  funext r
  exact (regsAt P o sz c h).putDir_of_not (fun j hj => (regs6 P).pt_ne_dir _ _ hj.symm) w

theorem seedsOf_putDir (w : Fin sz → F) : seedsOf P ((regsAt P o sz c h).putDir w) = 0 := by
  funext c'
  exact (regsAt P o sz c h).putDir_of_not (fun j => dir6_ne_coord P _ c') w

theorem mem_coordSet_pt6 (r : Fin P.m') : pt6 P r ∉ (regsAt P o sz c h).coordSet := by
  simp only [Regs.coordSet, mem_singleton]
  exact pt6_ne_coord P r c

theorem mem_coordSet_dir6 (r : Fin P.m') : dir6 P r ∉ (regsAt P o sz c h).coordSet := by
  simp only [Regs.coordSet, mem_singleton]
  exact dir6_ne_coord P r c

theorem mem_coordSet_coord (c' : Fin 6) :
    Coord.coord c' ∈ (regsAt P o sz c h).coordSet ↔ c' = c := by
  simp only [Regs.coordSet, mem_singleton]
  change Coord.coord c' = Coord.coord c ↔ c' = c
  simp

theorem mem_dirSet_pt6 (r : Fin P.m') : pt6 P r ∉ (regsAt P o sz c h).dirSet := by
  simp only [Regs.dirSet, mem_image, mem_univ, true_and, not_exists]
  exact fun j hj => (regs6 P).pt_ne_dir _ _ hj.symm

theorem mem_dirSet_dir6 (r : Fin P.m') :
    dir6 P r ∈ (regsAt P o sz c h).dirSet ↔ o ≤ r ∧ (r : ℕ) < o + sz := by
  simp only [Regs.dirSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have := (dir6_eq_iff P o sz c h r j).mp hj
    omega
  · intro hr
    exact ⟨⟨r - o, by omega⟩, (dir6_eq_iff P o sz c h r ⟨r - o, by omega⟩).mpr
      (by show (r : ℕ) = o + (r - o); omega)⟩

theorem mem_dirSet_coord (c' : Fin 6) : Coord.coord c' ∉ (regsAt P o sz c h).dirSet := by
  simp only [Regs.dirSet, mem_image, mem_univ, true_and, not_exists]
  exact fun j => dir6_ne_coord P _ c'

theorem mem_finalSet_pt6 (r : Fin P.m') : pt6 P r ∈ (regsAt P o sz c h).finalSet := by
  simp only [Regs.finalSet, mem_sdiff, mem_univ, true_and]
  exact ⟨mem_coordSet_pt6 P o sz c h r, mem_dirSet_pt6 P o sz c h r⟩

theorem mem_finalSet_dir6 (r : Fin P.m') :
    dir6 P r ∈ (regsAt P o sz c h).finalSet ↔ ¬ (o ≤ r ∧ (r : ℕ) < o + sz) := by
  simp only [Regs.finalSet, mem_sdiff, mem_univ, true_and, mem_dirSet_dir6]
  exact ⟨fun h' => h'.2, fun h' => ⟨mem_coordSet_dir6 P o sz c h r, h'⟩⟩

theorem mem_finalSet_coord (c' : Fin 6) :
    Coord.coord c' ∈ (regsAt P o sz c h).finalSet ↔ c' ≠ c := by
  simp only [Regs.finalSet, mem_sdiff, mem_univ, true_and, mem_coordSet_coord]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', mem_dirSet_coord P o sz c h c'⟩⟩

theorem seedsOf_proj_coordSet (x : Coord P → F) :
    seedsOf P (proj (regsAt P o sz c h).coordSet x) = Pi.single c (seedsOf P x c) := by
  funext c'
  simp only [seedsOf, proj_apply, mem_coordSet_coord]
  by_cases hc : c' = c
  · subst hc; simp
  · simp [hc]

theorem ptOf6_proj_coordSet (x : Coord P → F) :
    ptOf6 P (proj (regsAt P o sz c h).coordSet x) = 0 := by
  funext r
  simp [ptOf6, mem_coordSet_pt6]

theorem dirOf6_proj_coordSet (x : Coord P → F) :
    dirOf6 P (proj (regsAt P o sz c h).coordSet x) = 0 := by
  funext r
  simp [dirOf6, mem_coordSet_dir6]

/-! ## The queries, run by run -/

/-- The three runs of a vector. -/
def comps (x : Coord P → F) : (Fin P.m' → F) × (Fin P.m' → F) × (Fin 6 → F) :=
  (ptOf6 P x, dirOf6 P x, seedsOf P x)

theorem comps_add (x y : Coord P → F) : comps P (x + y) = comps P x + comps P y := rfl

variable [Fintype F] [DecidableEq F] [NeZero sz] {hsz : sz ∣ Fintype.card F} (S : Sel F sz hsz)

/-- The seed run of a line type's first stage. -/
def seedPart (t : Ty) (s : F) : Fin 6 → F := if t = .point then 0 else Pi.single c s

/-- The direction a diagonal line type's second stage writes, before placing. -/
def dirPart (t : Ty) (s : F) (d : Fin sz → F) : Fin sz → F :=
  if t = .dline then zeroBelow (S.χ s) d else 0

omit [Fintype F] [DecidableEq F] [NeZero sz] in
theorem comps_seedLin (t : Ty) (x : Coord P → F) :
    comps P ((regsAt P o sz c h).seedLin t x) = (0, 0, seedPart c t (seedsOf P x c)) := by
  rw [Regs.seedLin_apply]
  unfold seedPart
  split_ifs
  · rfl
  · simp only [comps, ptOf6_proj_coordSet, dirOf6_proj_coordSet, seedsOf_proj_coordSet]

theorem comps_secondLin (t : Ty) (s : F) (x : Coord P → F) :
    comps P ((regsAt P o sz c h).secondLin S t s x) =
      (0, placeV o (dirPart sz S t s (sliceV o sz h (dirOf6 P x))), 0) := by
  rw [Regs.secondLin_apply]
  unfold dirPart
  split_ifs
  · simp only [comps, ptOf6_putDir, dirOf6_putDir, seedsOf_putDir, dirOf_regsAt]
  · simp only [comps, ptOf6_zero, dirOf6_zero, seedsOf_zero, Prod.mk.injEq, and_true, true_and]
    funext r
    simp [placeV]

omit [Fintype F] [DecidableEq F] [NeZero sz] in
theorem comps_putPt (w : Fin sz → F) :
    comps P ((regsAt P o sz c h).putPt w) = (placeV o w, 0, 0) := by
  simp only [comps, ptOf6_putPt, dirOf6_putPt, seedsOf_putPt]

/-- **The marginals, run by run**, from the first level on. -/
theorem comps_marginal (t : Ty) {j : ℕ} (hj : 1 ≤ j) (x : Coord P → F) :
    comps P ((((regsAt P o sz c h).pres S t).truncate j).eval x) =
      (if 3 ≤ j then placeV o (Regs.ptMap S t (seedsOf P x c)
          (dirPart sz S t (seedsOf P x c) (sliceV o sz h (dirOf6 P x))) (sliceV o sz h (ptOf6 P x)))
        else 0,
       if 2 ≤ j then placeV o (dirPart sz S t (seedsOf P x c) (sliceV o sz h (dirOf6 P x)))
        else 0,
       seedPart c t (seedsOf P x c)) := by
  rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | h3
  · rw [Regs.eval_truncate_one, comps_seedLin]
    simp only [show ¬ (3 ≤ 1) by omega, show ¬ (2 ≤ 1) by omega, if_false]
  · rw [Regs.eval_truncate_two, comps_add, comps_seedLin, comps_secondLin,
      show x (regsAt P o sz c h).coord = seedsOf P x c from rfl]
    simp only [show ¬ (3 ≤ 2) by omega, le_refl, if_true, if_false, Prod.mk_add_mk, zero_add,
      add_zero]
  · rw [Regs.eval_truncate_three_le _ _ _ h3, Regs.eval_pres, comps_add, comps_add,
      comps_seedLin, comps_secondLin, comps_putPt,
      show x (regsAt P o sz c h).coord = seedsOf P x c from rfl]
    simp only [h3, show 2 ≤ j by omega, if_true, Prod.mk_add_mk, zero_add, add_zero]
    rfl

/-- The first stage map, run by run. -/
theorem comps_map_zero (t : Ty) (u y : Coord P → F) :
    comps P (((regsAt P o sz c h).pres S t).mapOfPrefix 0 u y) =
      (0, 0, seedPart c t (seedsOf P y c)) := by
  rw [Regs.mapOfPrefix_zero]
  exact comps_seedLin P o sz c h t y

/-- The second stage map, run by run. -/
theorem comps_map_one (t : Ty) (u y : Coord P → F) :
    comps P (((regsAt P o sz c h).pres S t).mapOfPrefix 1 u y) =
      (0, placeV o (dirPart sz S t (seedsOf P u c) (sliceV o sz h (dirOf6 P y))), 0) := by
  rw [Regs.mapOfPrefix_one]
  exact comps_secondLin P o sz c h S t _ y

/-- The third stage map, run by run. -/
theorem comps_map_two (t : Ty) (u y : Coord P → F) :
    comps P (((regsAt P o sz c h).pres S t).mapOfPrefix 2 u y) =
      (placeV o (Regs.ptMap S t (seedsOf P u c) (sliceV o sz h (dirOf6 P u))
        (sliceV o sz h (ptOf6 P y))), 0, 0) := by
  rw [Regs.mapOfPrefix_two]
  change comps P ((regsAt P o sz c h).finalLin S t _ _ y) = _
  rw [Regs.finalLin_apply, comps_putPt]
  rfl

end MIPRE.AnswerReduction.Pcp

end

end

/- MIPRE.Background.AnswerReduction.SoundRelations -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Soundness of answer reduction: the cross relations

Piece AR-5d of `planning/answer-reduction.md` (`claim:ar-2`, the first item of `claim:ar-4`, and
the input of `claim:ar-5`). Every relation is a disagreement (`BipartiteModel.dis`) between a
family of Alice's measurements and a family of Bob's in the model, on the common index `(x, w)` of
an oracle half and a PCP vector, both uniform: the typed question of a type at `(x, w)` is `tq`,
and a point answer is read by `rd1` (copies `1`–`5`) or `rd6` (a component of the sixth copy's
answer).

The relations come from two sources:

* **the typed game**, at one type pair (`sum_dis_edge_le`): a subtest whose acceptance forces two
  readings to agree bounds their disagreement by the failure on that pair, at most `54²` times
  the typed failure after summing;
* **the extraction** (`sum_dis_MA1_GBe_le`, `sum_dis_JAe_MB6_le`, ...): the conclusions of the
  seeded test's soundness in the model, reindexed from a uniform point of the copy to the point
  the copy's registers carry in a uniform PCP vector, and averaged over the oracle halves.

They chain across the two players (`BipartiteModel.sum_dis_triangle`): Alice's evaluated `J`
against Bob's evaluated `G` for each of the five copies (`sum_dis_JAe_GBe_le`), and the mirror
image.
-/

noncomputable section

namespace MIPRE.LIDT.CL.Regs

open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n : ℕ} (R : Regs ι n)
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Field F] in
/-- **Uniform content gives a uniform point**: summing a function of the point the registers
carry over all vectors is summing it over all points, `q^{|ι| - n}` times. -/
theorem sum_ptOf {M : Type*} [AddCommMonoid M] (g : (Fin n → F) → M) :
    ∑ x : ι → F, g (R.ptOf x)
      = (Fintype.card F ^ (Fintype.card ι - n)) • ∑ u : Fin n → F, g u := by
  have h := MIPRE.CL.sum_comp_injective R.pt R.pt_injective g
  rw [Fintype.card_fin] at h
  exact h

omit [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F] in
include R in
theorem n_le_card : n ≤ Fintype.card ι := by
  have := Fintype.card_le_of_injective R.pt R.pt_injective
  rwa [Fintype.card_fin] at this

omit [Field F] [DecidableEq F] in
include R in
/-- The multiplicity of `sum_ptOf`, times the number of points, is the number of vectors. -/
theorem card_mul_card_points :
    Fintype.card F ^ (Fintype.card ι - n) * Fintype.card (Fin n → F)
      = Fintype.card (ι → F) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_add,
    Nat.sub_add_cancel (n_le_card R)]

/-- **A bound on the points gives a bound on the vectors**: if a nonnegative function of the point
averages at most `δ`, so does its value at the point a vector carries. -/
theorem sum_ptOf_le (g : (Fin n → F) → ℝ) {δ : ℝ}
    (hg : ∑ u, g u ≤ Fintype.card (Fin n → F) * δ) :
    ∑ x : ι → F, g (R.ptOf x) ≤ Fintype.card (ι → F) * δ := by
  rw [R.sum_ptOf, nsmul_eq_mul, ← card_mul_card_points R, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

end MIPRE.LIDT.CL.Regs

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.LIDT SAT Pcp

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ) (P : PcpParams) (hk : 1 ≤ P.k)
  [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)} {hm' : P.m' ∣ Fintype.card (Fq P hk)}
  (S : LIDT.CL.Sel (Fq P hk) P.m hm) (S' : LIDT.CL.Sel (Fq P hk) P.m' hm')
  (check : (Fin (V.sampler.dim n) → 𝔽₂) → (Fin P.m' → Fq P hk) → (Fin (P.m' + 6) → Fq P hk) →
    Bool) (B : ℕ)

/-! ## The index, the questions and the readings -/

/-- The role at which copy `i ≤ 5` is tested by its point: Alice's for copy `1`, Bob's for copy
`2`, an oracle's for copies `3`, `4`, `5`. -/
def roleOf (i : Fin 5) : Role :=
  if (i : ℕ) = 0 then .alice else if (i : ℕ) = 1 then .bob else .oracle

omit [NeZero P.m] in
theorem ldStep_roleOf (i : Fin 5) : LDStep (roleOf i) i := by
  unfold LDStep roleOf
  fin_cases i <;> simp [roleIdx]

/-- The typed question of type `u` at oracle half `x` and PCP vector `w`. -/
def tq (u : ArTy) (x : Fin (V.sampler.dim n) → 𝔽₂) (w : Coord P → Fq P hk) :
    Detyping.Question ArTy (Fin (dim V n P)) :=
  (u, (cl V n P hk S S' u).eval (Fin.append x (pcpBits P hk w)))

/-- The value a point answer of copy `i ≤ 5` carries, after parsing. -/
def rd1 (i : Fin 5) (a : Verifier.Answers B) : Fq P hk :=
  val1 (P := P) ((parse (fld P hk) (i.castSucc, .point) a.1).getD (.inl (.values 0)))

/-- The `j`-th value a `Point_6` answer carries, after parsing. -/
def rd6 (j : Fin (P.m' + 6)) (a : Verifier.Answers B) : Fq P hk :=
  val6 (P := P) j ((parse (fld P hk) ((5 : Fin 6), .point) a.1).getD (.inr (.values 0)))

/-- All the values a `Point_6` answer carries, after parsing. -/
def rd6all (a : Verifier.Answers B) : Fin (P.m' + 6) → Fq P hk :=
  vals6 (P := P) ((parse (fld P hk) ((5 : Fin 6), .point) a.1).getD (.inr (.values 0)))

omit [NeZero P.m] in
theorem valsOf_ans1 (u : Ans P (Fq P hk)) : Simul.valsOf (ans1 u) 0 = val1 u := by
  rcases u with (a | a | a) | a <;> rfl

omit [NeZero P.m] in
theorem valsOf_ans6 (u : Ans P (Fq P hk)) (j : Fin (P.m' + 6)) :
    Simul.valsOf (ans6 u) j = val6 j u := by
  rcases u with a | (a | a | a) <;> rfl

omit [NeZero P.m] in
theorem valsOf_ans6' (u : Ans P (Fq P hk)) : Simul.valsOf (ans6 u) = vals6 u := by
  rcases u with a | (a | a | a) <;> rfl

omit [NeZero P.m] in
theorem valsOf_readAns1 (i : Fin 5) (u : Fin P.m → Fq P hk) (a : Verifier.Answers B) :
    Simul.valsOf (readAns1 P hk B i (.point u) a) 0 = rd1 P hk B i a :=
  valsOf_ans1 P hk _

omit [NeZero P.m] in
theorem valsOf_readAns6 (u : Fin P.m' → Fq P hk) (a : Verifier.Answers B) (j : Fin (P.m' + 6)) :
    Simul.valsOf (readAns6 P hk B (.point u) a) j = rd6 P hk B j a :=
  valsOf_ans6 P hk _ j

/-- The component of the sixth copy's point answer that copy `i ≤ 5`'s point answer is checked
against. -/
def blk (i : Fin 5) : Fin (P.m' + 6) :=
  ⟨i, Nat.lt_add_left P.m' (Nat.lt_of_lt_of_le i.isLt (by norm_num))⟩

/-! ## What the typed predicate forces on one type pair -/

/-- **Step 2 or step 4(a)**: at the type pair of copy `i`'s point and the sixth copy's point, both
at the roles that test it, acceptance forces the two readings to agree. -/
theorem rd_eq_of_typedPred (i : Fin 5) (x : Fin (V.sampler.dim n) → 𝔽₂) (w : Coord P → Fq P hk)
    {a b : Verifier.Answers B}
    (h : typedPred V n P hk S S' check B (tq V n P hk S S' (roleOf i, (i.castSucc, .point)) x w)
      (tq V n P hk S S' (.oracle, ((5 : Fin 6), .point)) x w) a b = true) :
    rd1 P hk B i a = rd6 P hk B (blk P i) b := by
  obtain ⟨u, v, hu, hv, hacc⟩ := accepts_of_typedPred V n P hk S S' check h
  have hu' : parse (fld P hk) (i.castSucc, .point) a.1 = some u := hu
  have hv' : parse (fld P hk) ((5 : Fin 6), .point) b.1 = some v := hv
  simp only [rd1, rd6, hu', hv', Option.getD_some]
  simp only [accepts, Bool.and_eq_true] at hacc
  obtain ⟨⟨-, hs⟩, hs'⟩ := hacc
  fin_cases i <;>
    simp [side, decodeQ, tq, roleOf, roleIdx, blk, Bool.and_eq_true] at hs hs' ⊢
  all_goals first
    | exact hs
    | exact hs'.1.symm
    | exact (of_decide_eq_true hs'.1).symm

/-- The mirror image, with the sixth copy's point asked to Alice. -/
theorem rd_eq_of_typedPred' (i : Fin 5) (x : Fin (V.sampler.dim n) → 𝔽₂) (w : Coord P → Fq P hk)
    {a b : Verifier.Answers B}
    (h : typedPred V n P hk S S' check B (tq V n P hk S S' (.oracle, ((5 : Fin 6), .point)) x w)
      (tq V n P hk S S' (roleOf i, (i.castSucc, .point)) x w) a b = true) :
    rd6 P hk B (blk P i) a = rd1 P hk B i b := by
  obtain ⟨u, v, hu, hv, hacc⟩ := accepts_of_typedPred V n P hk S S' check h
  have hu' : parse (fld P hk) ((5 : Fin 6), .point) a.1 = some u := hu
  have hv' : parse (fld P hk) (i.castSucc, .point) b.1 = some v := hv
  simp only [rd1, rd6, hu', hv', Option.getD_some]
  simp only [accepts, Bool.and_eq_true] at hacc
  obtain ⟨⟨-, hs⟩, hs'⟩ := hacc
  fin_cases i <;>
    simp [side, decodeQ, tq, roleOf, roleIdx, blk, Bool.and_eq_true] at hs hs' ⊢
  all_goals first
    | exact hs'.symm
    | exact hs.1
    | exact of_decide_eq_true hs.1

/-! ## The measurement families on the index -/

variable (T : M.ProjStrat (typedGame V n P hk S S' check B)) (hL : LIDT.Simul.SoundIn M)

/-- The index of the relations: an oracle half and a PCP vector. -/
abbrev Idx := (Fin (V.sampler.dim n) → 𝔽₂) × (Coord P → Fq P hk)

/-- Alice's point measurement of copy `i ≤ 5` at the role that tests it, read. -/
def MA1 (i : Fin 5) (p : Idx V n P hk) : POVMIn (Fq P hk) 𝒜 :=
  (T.PA (tq V n P hk S S' (roleOf i, (i.castSucc, .point)) p.1 p.2)).map (rd1 P hk B i)

/-- Bob's point measurement of copy `i ≤ 5` at the role that tests it, read. -/
def MB1 (i : Fin 5) (p : Idx V n P hk) : POVMIn (Fq P hk) ℬ :=
  (T.PB (tq V n P hk S S' (roleOf i, (i.castSucc, .point)) p.1 p.2)).map (rd1 P hk B i)

/-- Alice's `Point_6` measurement, its `j`-th value read. -/
def MA6 (j : Fin (P.m' + 6)) (p : Idx V n P hk) : POVMIn (Fq P hk) 𝒜 :=
  (T.PA (tq V n P hk S S' (.oracle, ((5 : Fin 6), .point)) p.1 p.2)).map (rd6 P hk B j)

/-- Bob's `Point_6` measurement, its `j`-th value read. -/
def MB6 (j : Fin (P.m' + 6)) (p : Idx V n P hk) : POVMIn (Fq P hk) ℬ :=
  (T.PB (tq V n P hk S S' (.oracle, ((5 : Fin 6), .point)) p.1 p.2)).map (rd6 P hk B j)

/-- Alice's extracted polynomial of copy `i ≤ 5`, evaluated at the copy's point. -/
def GAe (i : Fin 5) (p : Idx V n P hk) : POVMIn (Fq P hk) 𝒜 :=
  (GA1 V n P hk S S' check B T hL (roleOf i) i
      ((roleFamily (V.sampler.cl n) (roleOf i)).eval p.1)).map
    fun g => (g 0).eval ((regs P i).ptOf p.2)

/-- Bob's extracted polynomial of copy `i ≤ 5`, evaluated at the copy's point. -/
def GBe (i : Fin 5) (p : Idx V n P hk) : POVMIn (Fq P hk) ℬ :=
  (GB1 V n P hk S S' check B T hL (roleOf i) i
      ((roleFamily (V.sampler.cl n) (roleOf i)).eval p.1)).map
    fun g => (g 0).eval ((regs P i).ptOf p.2)

/-- Alice's extracted `j`-th polynomial of the sixth copy, evaluated at its point. -/
def JAe (j : Fin (P.m' + 6)) (p : Idx V n P hk) : POVMIn (Fq P hk) 𝒜 :=
  (JA V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval p.1)).map
    fun f => (f j).eval ((regs6 P).ptOf p.2)

/-- Bob's extracted `j`-th polynomial of the sixth copy, evaluated at its point. -/
def JBe (j : Fin (P.m' + 6)) (p : Idx V n P hk) : POVMIn (Fq P hk) ℬ :=
  (JB V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval p.1)).map
    fun f => (f j).eval ((regs6 P).ptOf p.2)

/-! ## The relations from the typed game -/

omit [NeZero P.m] in
theorem card_idx : (Fintype.card (Fin (dim V n P) → 𝔽₂) : ℝ) = Fintype.card (Idx V n P hk) := by
  rw [← Fintype.card_congr (Fin.appendEquiv _ _), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_congr (pcpBitsEquiv P hk).symm]

/-- **One type pair of the typed game bounds a summed disagreement**: at most `54²` times the
typed failure, per index. -/
theorem sum_dis_edge_le (uv : ArTy × ArTy) {C : Type*} [Fintype C] [DecidableEq C]
    (f g : Verifier.Answers B → C)
    (hD : ∀ x w a b, typedPred V n P hk S S' check B (tq V n P hk S S' uv.1 x w)
      (tq V n P hk S S' uv.2 x w) a b = true → f a = g b) :
    ∑ p : Idx V n P hk, M.dis ((T.PA (tq V n P hk S S' uv.1 p.1 p.2)).map f)
        ((T.PB (tq V n P hk S S' uv.2 p.1 p.2)).map g)
      ≤ 2916 * Fintype.card (Idx V n P hk) * (1 - T.value) := by
  have h := sum_edges_le V n P hk S S' check B T (fun _ : Unit => uv) (fun _ _ _ => rfl)
  rw [card_arTy_sq, card_idx V n P hk, Fintype.sum_unique] at h
  push_cast at h
  refine le_trans ?_ h
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w _ => ?_
  rw [edgeFail, BipartiteModel.ProjStrat.failAt]
  exact M.dis_map_le_condFail f g fun a b h => hD x w a b h

/-- **Step 2 and step 4(a)**: Alice's point of copy `i` against Bob's `Point_6`. -/
theorem sum_dis_MA1_MB6_le (i : Fin 5) :
    ∑ p, M.dis (MA1 V n P hk S S' check B T i p) (MB6 V n P hk S S' check B T (blk P i) p)
      ≤ 2916 * Fintype.card (Idx V n P hk) * (1 - T.value) :=
  sum_dis_edge_le V n P hk S S' check B T ((roleOf i, (i.castSucc, .point)),
    (.oracle, ((5 : Fin 6), .point))) _ _
    fun x w _ _ h => rd_eq_of_typedPred V n P hk S S' check B i x w h

/-- The mirror image: Alice's `Point_6` against Bob's point of copy `i`. -/
theorem sum_dis_MA6_MB1_le (i : Fin 5) :
    ∑ p, M.dis (MA6 V n P hk S S' check B T (blk P i) p) (MB1 V n P hk S S' check B T i p)
      ≤ 2916 * Fintype.card (Idx V n P hk) * (1 - T.value) :=
  sum_dis_edge_le V n P hk S S' check B T ((.oracle, ((5 : Fin 6), .point)),
    (roleOf i, (i.castSucc, .point))) _ _
    fun x w _ _ h => rd_eq_of_typedPred' V n P hk S S' check B i x w h

/-! ## The relations from the extraction -/

theorem tuplePOVMA_copy (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂)
    (u : Fin P.m → Fq P hk) :
    (Simul.tuplePOVMAIn hm (copyStrategy V n P hk S S' check B T r i y) u).map (fun v => v 0)
      = (T.PA (arQ1 V n P hk S r i y (.point u))).map (rd1 P hk B i) := by
  unfold Simul.tuplePOVMAIn copyStrategy BipartiteModel.ProjStrat.adapt
  rw [POVMIn.map_map, POVMIn.map_map]
  exact congrArg (fun f => POVMIn.map f _) (funext fun a => valsOf_readAns1 P hk B i u a)

theorem tuplePOVMB_copy (r : Role) (i : Fin 5) (y : Fin (V.sampler.dim n) → 𝔽₂)
    (u : Fin P.m → Fq P hk) :
    (Simul.tuplePOVMBIn hm (copyStrategy V n P hk S S' check B T r i y) u).map (fun v => v 0)
      = (T.PB (arQ1 V n P hk S r i y (.point u))).map (rd1 P hk B i) := by
  unfold Simul.tuplePOVMBIn copyStrategy BipartiteModel.ProjStrat.adapt
  rw [POVMIn.map_map, POVMIn.map_map]
  exact congrArg (fun f => POVMIn.map f _) (funext fun a => valsOf_readAns1 P hk B i u a)

theorem tuplePOVMA_copy6 (y : Fin (V.sampler.dim n) → 𝔽₂) (u : Fin P.m' → Fq P hk)
    (j : Fin (P.m' + 6)) :
    (Simul.tuplePOVMAIn hm' (copyStrategy6 V n P hk S S' check B T y) u).map (fun v => v j)
      = (T.PA (arQ6 V n P hk S' .oracle y (.point u))).map (rd6 P hk B j) := by
  unfold Simul.tuplePOVMAIn copyStrategy6 BipartiteModel.ProjStrat.adapt
  rw [POVMIn.map_map, POVMIn.map_map]
  exact congrArg (fun f => POVMIn.map f _) (funext fun a => valsOf_readAns6 P hk B u a j)

theorem tuplePOVMB_copy6 (y : Fin (V.sampler.dim n) → 𝔽₂) (u : Fin P.m' → Fq P hk)
    (j : Fin (P.m' + 6)) :
    (Simul.tuplePOVMBIn hm' (copyStrategy6 V n P hk S S' check B T y) u).map (fun v => v j)
      = (T.PB (arQ6 V n P hk S' .oracle y (.point u))).map (rd6 P hk B j) := by
  unfold Simul.tuplePOVMBIn copyStrategy6 BipartiteModel.ProjStrat.adapt
  rw [POVMIn.map_map, POVMIn.map_map]
  exact congrArg (fun f => POVMIn.map f _) (funext fun a => valsOf_readAns6 P hk B u a j)

omit [NeZero P.m] in
theorem evalTuplePOVM_map {m' r : ℕ} {R : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R]
    (G : POVMIn (Fin r → LowIndDegPoly (F := Fq P hk) (m := m') (d := dPcp)) R)
    (u : Fin m' → Fq P hk) (j : Fin r) :
    (Simul.evalTuplePOVMIn G u).map (fun v => v j) = G.map fun g => (g j).eval u := by
  rw [Simul.evalTuplePOVMIn, POVMIn.map_map]

/-- The typed question of copy `i`'s point at `(x, w)` is the per-seed strategy's question of the
point the copy's registers carry. -/
theorem tq_point (i : Fin 5) (r : Role) (x : Fin (V.sampler.dim n) → 𝔽₂) (w : Coord P → Fq P hk) :
    tq V n P hk S S' (r, (i.castSucc, .point)) x w
      = arQ1 V n P hk S r i ((roleFamily (V.sampler.cl n) r).eval x) (.point ((regs P i).ptOf w)) :=
  cl_eval_append V n P hk S S' r i .point x w

/-- The typed question of the sixth copy's point at `(x, w)`. -/
theorem tq_point6 (r : Role) (x : Fin (V.sampler.dim n) → 𝔽₂) (w : Coord P → Fq P hk) :
    tq V n P hk S S' (r, ((5 : Fin 6), .point)) x w
      = arQ6 V n P hk S' r ((roleFamily (V.sampler.cl n) r).eval x) (.point ((regs6 P).ptOf w)) :=
  cl_eval_append6 V n P hk S S' r .point x w

omit [NeZero P.m] in
theorem card_idx_eq : (Fintype.card (Idx V n P hk) : ℝ)
    = Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * Fintype.card (Coord P → Fq P hk) := by
  rw [Fintype.card_prod, Nat.cast_mul]

omit [NeZero P.m] in
/-- **Averaging over the oracle halves.** -/
theorem sum_idx_le {F : Idx V n P hk → ℝ} (r : Role) (δ : (Fin (V.sampler.dim n) → 𝔽₂) → ℝ)
    {D : ℝ} (hx : ∀ x, ∑ w, F (x, w)
      ≤ Fintype.card (Coord P → Fq P hk) * δ ((roleFamily (V.sampler.cl n) r).eval x))
    (hD : ∑ x, δ ((roleFamily (V.sampler.cl n) r).eval x)
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * D) :
    ∑ p, F p ≤ Fintype.card (Idx V n P hk) * D := by
  rw [Fintype.sum_prod_type, card_idx_eq]
  calc ∑ x, ∑ w, F (x, w)
      ≤ ∑ x, (Fintype.card (Coord P → Fq P hk) : ℝ) *
          δ ((roleFamily (V.sampler.cl n) r).eval x) := Finset.sum_le_sum fun x _ => hx x
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left hD
          (by positivity : (0 : ℝ) ≤ Fintype.card (Coord P → Fq P hk))
        linarith

/-- **Alice's point of copy `i` against Bob's extracted polynomial**, from the extraction. -/
theorem sum_dis_MA1_GBe_le (i : Fin 5) :
    ∑ p, M.dis (MA1 V n P hk S S' check B T i p) (GBe V n P hk S S' check B T hL i p)
      ≤ Fintype.card (Idx V n P hk) *
        Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (324 * (1 - T.value)) := by
  refine sum_idx_le V n P hk (roleOf i)
    (fun y => Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1
      (eps1 V n P hk S S' check B T (roleOf i) i y)) (fun x => ?_)
    (sum_deltaSim1_le V n P hk S S' check B T (ldStep_roleOf i))
  set y := (roleFamily (V.sampler.cl n) (roleOf i)).eval x with hy
  obtain ⟨h1, -, -⟩ := ext1_spec V n P hk S S' check B T hL (roleOf i) i y
  have h1' := M.sum_dis_le_of_inconsistency T.ψ_unit _ _ h1
  have key : ∀ w, M.dis (MA1 V n P hk S S' check B T i (x, w))
      (GBe V n P hk S S' check B T hL i (x, w)) = M.dis
      ((T.PA (arQ1 V n P hk S (roleOf i) i y (.point ((regs P i).ptOf w)))).map
        (rd1 P hk B i))
      ((GB1 V n P hk S S' check B T hL (roleOf i) i y).map
        fun g => (g 0).eval ((regs P i).ptOf w)) := fun w => by
    simp only [MA1, GBe]
    rw [tq_point, ← hy]
  rw [Finset.sum_congr rfl fun w _ => key w]
  have h2 : ∑ u : Fin P.m → Fq P hk, M.dis
      ((T.PA (arQ1 V n P hk S (roleOf i) i y (.point u))).map (rd1 P hk B i))
      ((GB1 V n P hk S S' check B T hL (roleOf i) i y).map fun g => (g 0).eval u)
      ≤ (Fintype.card (Fin P.m → Fq P hk) : ℝ) * Simul.deltaSim (Fintype.card (Fq P hk)) P.m
        dPcp 1 (eps1 V n P hk S S' check B T (roleOf i) i y) := by
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) h1'
    rw [← tuplePOVMA_copy, ← evalTuplePOVM_map]
    exact M.dis_map_le _ _ _
  exact (regs P i).sum_ptOf_le _ h2

/-- **Alice's extracted polynomial of copy `i` against Bob's point**, from the extraction. -/
theorem sum_dis_GAe_MB1_le (i : Fin 5) :
    ∑ p, M.dis (GAe V n P hk S S' check B T hL i p) (MB1 V n P hk S S' check B T i p)
      ≤ Fintype.card (Idx V n P hk) *
        Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (324 * (1 - T.value)) := by
  refine sum_idx_le V n P hk (roleOf i)
    (fun y => Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1
      (eps1 V n P hk S S' check B T (roleOf i) i y)) (fun x => ?_)
    (sum_deltaSim1_le V n P hk S S' check B T (ldStep_roleOf i))
  set y := (roleFamily (V.sampler.cl n) (roleOf i)).eval x with hy
  obtain ⟨-, h2, -⟩ := ext1_spec V n P hk S S' check B T hL (roleOf i) i y
  have h2' := M.sum_dis_le_of_inconsistency T.ψ_unit _ _ h2
  have key : ∀ w, M.dis (GAe V n P hk S S' check B T hL i (x, w))
      (MB1 V n P hk S S' check B T i (x, w)) = M.dis
      ((GA1 V n P hk S S' check B T hL (roleOf i) i y).map
        fun g => (g 0).eval ((regs P i).ptOf w))
      ((T.PB (arQ1 V n P hk S (roleOf i) i y (.point ((regs P i).ptOf w)))).map
        (rd1 P hk B i)) := fun w => by
    simp only [MB1, GAe]
    rw [tq_point, ← hy]
  rw [Finset.sum_congr rfl fun w _ => key w]
  have h3 : ∑ u : Fin P.m → Fq P hk, M.dis
      ((GA1 V n P hk S S' check B T hL (roleOf i) i y).map fun g => (g 0).eval u)
      ((T.PB (arQ1 V n P hk S (roleOf i) i y (.point u))).map (rd1 P hk B i))
      ≤ (Fintype.card (Fin P.m → Fq P hk) : ℝ) * Simul.deltaSim (Fintype.card (Fq P hk)) P.m
        dPcp 1 (eps1 V n P hk S S' check B T (roleOf i) i y) := by
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) h2'
    rw [← tuplePOVMB_copy, ← evalTuplePOVM_map]
    exact M.dis_map_le _ _ _
  exact (regs P i).sum_ptOf_le _ h3

/-- **Alice's extracted `j`-th polynomial of the sixth copy against Bob's `Point_6`.** -/
theorem sum_dis_JAe_MB6_le (j : Fin (P.m' + 6)) :
    ∑ p, M.dis (JAe V n P hk S S' check B T hL j p) (MB6 V n P hk S S' check B T j p)
      ≤ Fintype.card (Idx V n P hk) *
        Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6) (324 * (1 - T.value)) := by
  refine sum_idx_le V n P hk .oracle
    (fun y => Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
      (eps6 V n P hk S S' check B T y)) (fun x => ?_)
    (sum_deltaSim6_le V n P hk S S' check B T)
  set y := (roleFamily (V.sampler.cl n) .oracle).eval x with hy
  obtain ⟨-, h2, -⟩ := ext6_spec V n P hk S S' check B T hL y
  have h2' := M.sum_dis_le_of_inconsistency T.ψ_unit _ _ h2
  have key : ∀ w, M.dis (JAe V n P hk S S' check B T hL j (x, w))
      (MB6 V n P hk S S' check B T j (x, w)) = M.dis
      ((JA V n P hk S S' check B T hL y).map fun f => (f j).eval ((regs6 P).ptOf w))
      ((T.PB (arQ6 V n P hk S' .oracle y (.point ((regs6 P).ptOf w)))).map
        (rd6 P hk B j)) := fun w => by
    simp only [MB6, JAe]
    rw [tq_point6, ← hy]
  rw [Finset.sum_congr rfl fun w _ => key w]
  have h3 : ∑ u : Fin P.m' → Fq P hk, M.dis
      ((JA V n P hk S S' check B T hL y).map fun f => (f j).eval u)
      ((T.PB (arQ6 V n P hk S' .oracle y (.point u))).map (rd6 P hk B j))
      ≤ (Fintype.card (Fin P.m' → Fq P hk) : ℝ) * Simul.deltaSim (Fintype.card (Fq P hk)) P.m'
        dPcp (P.m' + 6) (eps6 V n P hk S S' check B T y) := by
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) h2'
    rw [← tuplePOVMB_copy6, ← evalTuplePOVM_map]
    exact M.dis_map_le _ _ _
  exact (regs6 P).sum_ptOf_le _ h3

/-- **Alice's `Point_6` against Bob's extracted `j`-th polynomial of the sixth copy.** -/
theorem sum_dis_MA6_JBe_le (j : Fin (P.m' + 6)) :
    ∑ p, M.dis (MA6 V n P hk S S' check B T j p) (JBe V n P hk S S' check B T hL j p)
      ≤ Fintype.card (Idx V n P hk) *
        Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6) (324 * (1 - T.value)) := by
  refine sum_idx_le V n P hk .oracle
    (fun y => Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6)
      (eps6 V n P hk S S' check B T y)) (fun x => ?_)
    (sum_deltaSim6_le V n P hk S S' check B T)
  set y := (roleFamily (V.sampler.cl n) .oracle).eval x with hy
  obtain ⟨h1, -, -⟩ := ext6_spec V n P hk S S' check B T hL y
  have h1' := M.sum_dis_le_of_inconsistency T.ψ_unit _ _ h1
  have key : ∀ w, M.dis (MA6 V n P hk S S' check B T j (x, w))
      (JBe V n P hk S S' check B T hL j (x, w)) = M.dis
      ((T.PA (arQ6 V n P hk S' .oracle y (.point ((regs6 P).ptOf w)))).map
        (rd6 P hk B j))
      ((JB V n P hk S S' check B T hL y).map fun f => (f j).eval ((regs6 P).ptOf w)) :=
    fun w => by
    simp only [MA6, JBe]
    rw [tq_point6, ← hy]
  rw [Finset.sum_congr rfl fun w _ => key w]
  have h3 : ∑ u : Fin P.m' → Fq P hk, M.dis
      ((T.PA (arQ6 V n P hk S' .oracle y (.point u))).map (rd6 P hk B j))
      ((JB V n P hk S S' check B T hL y).map fun f => (f j).eval u)
      ≤ (Fintype.card (Fin P.m' → Fq P hk) : ℝ) * Simul.deltaSim (Fintype.card (Fq P hk)) P.m'
        dPcp (P.m' + 6) (eps6 V n P hk S S' check B T y) := by
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) h1'
    rw [← tuplePOVMA_copy6, ← evalTuplePOVM_map]
    exact M.dis_map_le _ _ _
  exact (regs6 P).sum_ptOf_le _ h3

/-! ## The chains -/

/-- The error of copies `1`–`5`'s extraction, at `324` times the typed failure. -/
def err1 : ℝ :=
  Simul.deltaSim (Fintype.card (Fq P hk)) P.m dPcp 1 (324 * (1 - T.value))

/-- The error of the sixth copy's extraction, at `324` times the typed failure. -/
def err6 : ℝ :=
  Simul.deltaSim (Fintype.card (Fq P hk)) P.m' dPcp (P.m' + 6) (324 * (1 - T.value))

/-- **Alice's evaluated `J` against Bob's evaluated `G`, on copy `i`**: through Bob's `Point_6`
and Alice's point of copy `i`. -/
theorem sum_dis_JAe_GBe_le (i : Fin 5) :
    ∑ p, M.dis (JAe V n P hk S S' check B T hL (blk P i) p) (GBe V n P hk S S' check B T hL i p)
      ≤ Fintype.card (Idx V n P hk) * (11 * (err6 V n P hk S S' check B T
        + 2916 * (1 - T.value) + err1 V n P hk S S' check B T)) := by
  refine le_trans (M.sum_dis_triangle T.ψ_unit (JAe V n P hk S S' check B T hL (blk P i))
    (MA1 V n P hk S S' check B T i) (MB6 V n P hk S S' check B T (blk P i))
    (GBe V n P hk S S' check B T hL i)) ?_
  have h1 := sum_dis_JAe_MB6_le V n P hk S S' check B T hL (blk P i)
  have h2 := sum_dis_MA1_MB6_le V n P hk S S' check B T i
  have h3 := sum_dis_MA1_GBe_le V n P hk S S' check B T hL i
  rw [err1, err6]
  nlinarith

/-- **Alice's evaluated `G` against Bob's evaluated `J`, on copy `i`**: through Bob's point of copy
`i` and Alice's `Point_6`. -/
theorem sum_dis_GAe_JBe_le (i : Fin 5) :
    ∑ p, M.dis (GAe V n P hk S S' check B T hL i p) (JBe V n P hk S S' check B T hL (blk P i) p)
      ≤ Fintype.card (Idx V n P hk) * (11 * (err1 V n P hk S S' check B T
        + 2916 * (1 - T.value) + err6 V n P hk S S' check B T)) := by
  refine le_trans (M.sum_dis_triangle T.ψ_unit (GAe V n P hk S S' check B T hL i)
    (MA6 V n P hk S S' check B T (blk P i)) (MB1 V n P hk S S' check B T i)
    (JBe V n P hk S S' check B T hL (blk P i))) ?_
  have h1 := sum_dis_GAe_MB1_le V n P hk S S' check B T hL i
  have h2 := sum_dis_MA6_MB1_le V n P hk S S' check B T i
  have h3 := sum_dis_MA6_JBe_le V n P hk S S' check B T hL (blk P i)
  rw [err1, err6]
  nlinarith

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.SoundPoly -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Soundness of answer reduction: from evaluations to polynomials

Piece AR-5d of `planning/answer-reduction.md`, the Schwartz--Zippel step of `lem:ar-ar`
(`eq:ld-strat-con-def`): the evaluated relations of `SoundRelations` between the sixth copy's
`J` and copy `i`'s `G` become relations between their polynomial outcomes. Copy `i`'s polynomial,
in `m` variables, is placed on its block of the sixth copy's `m'` variables
(`LowIndDegPoly.liftIdx` along `blockEmb i`); two distinct polynomials in `m'` variables of
individual degree `d` agree at a uniform point with probability at most `m' d / q`
(`sum_uniform_eval_eq_le`), so the polynomial outcomes of `J`'s `i`-th component and of the placed
`G` disagree with probability at most their evaluated disagreement plus `m' d / q`
(`disPolyA_le`, and its mirror image), in the model (`BipartiteModel.dis_le_sum_dis_map_add`).

This replaces the paper's giant sandwich `Λ` of `claim:ar-5`: the oracle's measurement here is
`J` itself, whose components are placed polynomials except with the probability this file bounds.
-/

noncomputable section

namespace MIPRE.LIDT

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

/-- **Schwartz--Zippel for coefficient vectors**: two distinct polynomials of individual degree `d`
in `n` variables agree at a uniform point with probability at most `n d / q`. -/
theorem sum_uniform_eval_eq_le {f g : LowIndDegPoly (F := F) (m := n) (d := d)} (hfg : f ≠ g) :
    ∑ u : Point F n, uniform (Point F n) u * (if f.eval u = g.eval u then 1 else 0)
      ≤ (n : ℝ) * d / Fintype.card F := by
  have h := card_eval_eq_zero_le (G := f - g) (sub_ne_zero.mpr hfg)
  have hcard : (Fintype.card (Point F n) : ℝ) = (Fintype.card F : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  calc ∑ u : Point F n, uniform (Point F n) u * (if f.eval u = g.eval u then 1 else 0)
      = ((univ.filter fun u : Point F n => (f - g).eval u = 0).card : ℝ)
          / (Fintype.card F : ℝ) ^ n := by
        simp only [uniform, ← Finset.mul_sum, LowIndDegPoly.eval_sub, sub_eq_zero,
          Finset.sum_boole, hcard]
        rw [inv_mul_eq_div]
    _ ≤ _ := h

end MIPRE.LIDT

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.LIDT SAT Pcp

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ) (P : PcpParams) (hk : 1 ≤ P.k)
  [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)} {hm' : P.m' ∣ Fintype.card (Fq P hk)}
  (S : LIDT.CL.Sel (Fq P hk) P.m hm) (S' : LIDT.CL.Sel (Fq P hk) P.m' hm')
  (check : (Fin (V.sampler.dim n) → 𝔽₂) → (Fin P.m' → Fq P hk) → (Fin (P.m' + 6) → Fq P hk) →
    Bool) (B : ℕ) (T : M.ProjStrat (typedGame V n P hk S S' check B)) (hL : LIDT.Simul.SoundIn M)

/-- A polynomial of copy `i`, placed on its block of the sixth copy's variables. -/
def liftBlk (i : Fin 5) (g : LowIndDegPoly (F := Fq P hk) (m := P.m) (d := dPcp)) :
    LowIndDegPoly (F := Fq P hk) (m := P.m') (d := dPcp) :=
  g.liftIdx (blockEmb (P := P) i)

omit [NeZero P.m] in
theorem eval_liftBlk (i : Fin 5) (g : LowIndDegPoly (F := Fq P hk) (m := P.m) (d := dPcp))
    (z : Fin P.m' → Fq P hk) : (liftBlk P hk i g).eval z = g.eval (P.block i z) :=
  LowIndDegPoly.eval_liftIdx (blockEmb_injective i) g z

/-- The error of the Schwartz--Zippel step, `m' d / q`. -/
def errSZ : ℝ := (P.m' : ℝ) * dPcp / Fintype.card (Fq P hk)

omit [NeZero P.m] in
theorem errSZ_nonneg : 0 ≤ errSZ P hk := by unfold errSZ; positivity

omit [NeZero P.m] in
/-- **The multiplicity of the sixth copy's point**: a uniform PCP vector carries a uniform point,
so averaging over one is averaging over the other. -/
theorem sum_ptOf6_div (D : (Fin P.m' → Fq P hk) → ℝ) :
    (∑ w : Coord P → Fq P hk, D ((regs6 P).ptOf w)) / Fintype.card (Coord P → Fq P hk)
      = ∑ z, uniform (Fin P.m' → Fq P hk) z * D z := by
  have hK : ((Fintype.card (Fq P hk) ^ (Fintype.card (Coord P) - P.m') : ℕ) : ℝ) ≠ 0 := by
    positivity
  rw [(regs6 P).sum_ptOf, nsmul_eq_mul, ← (regs6 P).card_mul_card_points, Nat.cast_mul,
    mul_div_mul_left _ _ hK, Finset.sum_div]
  simp only [uniform, inv_mul_eq_div]

/-- The outcome-level disagreement of Alice's `J`, component `i`, against Bob's `G` of copy `i`
placed on its block, at oracle half `x`. -/
def disPolyA (i : Fin 5) (x : Fin (V.sampler.dim n) → 𝔽₂) : ℝ :=
  M.dis ((JA V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval x)).map
      fun f => f (blk P i))
    ((GB1 V n P hk S S' check B T hL (roleOf i) i
      ((roleFamily (V.sampler.cl n) (roleOf i)).eval x)).map
      fun g => liftBlk P hk i (g 0))

/-- The mirror image: Alice's `G` of copy `i` placed on its block against Bob's `J`, component
`i`. -/
def disPolyB (i : Fin 5) (x : Fin (V.sampler.dim n) → 𝔽₂) : ℝ :=
  M.dis ((GA1 V n P hk S S' check B T hL (roleOf i) i
      ((roleFamily (V.sampler.cl n) (roleOf i)).eval x)).map
      fun g => liftBlk P hk i (g 0))
    ((JB V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval x)).map
      fun f => f (blk P i))

/-- **From evaluations to polynomials, Alice's `J`**: at each oracle half, the outcome-level
disagreement is at most the evaluated one, averaged over the PCP vectors, plus `m' d / q`. -/
theorem disPolyA_le (i : Fin 5) (x : Fin (V.sampler.dim n) → 𝔽₂) :
    disPolyA V n P hk S S' check B T hL i x
      ≤ (∑ w, M.dis (JAe V n P hk S S' check B T hL (blk P i) (x, w))
          (GBe V n P hk S S' check B T hL i (x, w))) / Fintype.card (Coord P → Fq P hk)
        + errSZ P hk := by
  have hν0 : ∀ z, 0 ≤ uniform (Fin P.m' → Fq P hk) z := fun z => by simp [uniform]
  have hν1 : ∑ z, uniform (Fin P.m' → Fq P hk) z = 1 := by simp [uniform, Finset.card_univ]
  have h := M.dis_le_sum_dis_map_add T.ψ_unit
    ((JA V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval x)).map
      fun f => f (blk P i))
    ((GB1 V n P hk S S' check B T hL (roleOf i) i
      ((roleFamily (V.sampler.cl n) (roleOf i)).eval x)).map
      fun g => liftBlk P hk i (g 0))
    hν0 hν1 (fun z f => f.eval z) (errSZ_nonneg P hk)
    (fun f f' hff' => sum_uniform_eval_eq_le hff')
  have hw : ∀ w, M.dis (JAe V n P hk S S' check B T hL (blk P i) (x, w))
      (GBe V n P hk S S' check B T hL i (x, w))
      = M.dis (((JA V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval
          x)).map fun f => f (blk P i)).map fun f => f.eval ((regs6 P).ptOf w))
        (((GB1 V n P hk S S' check B T hL (roleOf i) i
          ((roleFamily (V.sampler.cl n) (roleOf i)).eval x)).map
          fun g => liftBlk P hk i (g 0)).map fun f => f.eval ((regs6 P).ptOf w)) := fun w => by
    rw [POVMIn.map_map, POVMIn.map_map]
    have hf : (fun g : Poly1 P hk => (liftBlk P hk i (g 0)).eval ((regs6 P).ptOf w))
        = fun g => (g 0).eval ((regs P i).ptOf w) :=
      funext fun g => by rw [eval_liftBlk, block_ptOf_regs6]
    rw [hf]
    rfl
  rw [Finset.sum_congr rfl fun w _ => hw w, sum_ptOf6_div P hk (fun z => M.dis
    (((JA V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval
      x)).map fun f => f (blk P i)).map fun f => f.eval z)
    (((GB1 V n P hk S S' check B T hL (roleOf i) i
      ((roleFamily (V.sampler.cl n) (roleOf i)).eval x)).map
      fun g => liftBlk P hk i (g 0)).map fun f => f.eval z))]
  exact h

/-- **From evaluations to polynomials, Bob's `J`.** -/
theorem disPolyB_le (i : Fin 5) (x : Fin (V.sampler.dim n) → 𝔽₂) :
    disPolyB V n P hk S S' check B T hL i x
      ≤ (∑ w, M.dis (GAe V n P hk S S' check B T hL i (x, w))
          (JBe V n P hk S S' check B T hL (blk P i) (x, w))) / Fintype.card (Coord P → Fq P hk)
        + errSZ P hk := by
  have hν0 : ∀ z, 0 ≤ uniform (Fin P.m' → Fq P hk) z := fun z => by simp [uniform]
  have hν1 : ∑ z, uniform (Fin P.m' → Fq P hk) z = 1 := by simp [uniform, Finset.card_univ]
  have h := M.dis_le_sum_dis_map_add T.ψ_unit
    ((GA1 V n P hk S S' check B T hL (roleOf i) i
      ((roleFamily (V.sampler.cl n) (roleOf i)).eval x)).map
      fun g => liftBlk P hk i (g 0))
    ((JB V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval x)).map
      fun f => f (blk P i))
    hν0 hν1 (fun z f => f.eval z) (errSZ_nonneg P hk)
    (fun f f' hff' => sum_uniform_eval_eq_le hff')
  have hw : ∀ w, M.dis (GAe V n P hk S S' check B T hL i (x, w))
      (JBe V n P hk S S' check B T hL (blk P i) (x, w))
      = M.dis (((GA1 V n P hk S S' check B T hL (roleOf i) i
          ((roleFamily (V.sampler.cl n) (roleOf i)).eval x)).map
          fun g => liftBlk P hk i (g 0)).map fun f => f.eval ((regs6 P).ptOf w))
        (((JB V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval
          x)).map fun f => f (blk P i)).map fun f => f.eval ((regs6 P).ptOf w)) :=
      fun w => by
    rw [POVMIn.map_map, POVMIn.map_map]
    have hf : (fun g : Poly1 P hk => (liftBlk P hk i (g 0)).eval ((regs6 P).ptOf w))
        = fun g => (g 0).eval ((regs P i).ptOf w) :=
      funext fun g => by rw [eval_liftBlk, block_ptOf_regs6]
    rw [hf]
    rfl
  rw [Finset.sum_congr rfl fun w _ => hw w, sum_ptOf6_div P hk (fun z => M.dis
    (((GA1 V n P hk S S' check B T hL (roleOf i) i
      ((roleFamily (V.sampler.cl n) (roleOf i)).eval x)).map
      fun g => liftBlk P hk i (g 0)).map fun f => f.eval z)
    (((JB V n P hk S S' check B T hL ((roleFamily (V.sampler.cl n) .oracle).eval
      x)).map fun f => f (blk P i)).map fun f => f.eval z))]
  exact h

/-- **Summed over the oracle halves**, Alice's `J` against Bob's placed `G`. -/
theorem sum_disPolyA_le (i : Fin 5) :
    ∑ x, disPolyA V n P hk S S' check B T hL i x
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * (11 * (err6 V n P hk S S' check B T
        + 2916 * (1 - T.value) + err1 V n P hk S S' check B T) + errSZ P hk) := by
  have hW : (0 : ℝ) < Fintype.card (Coord P → Fq P hk) := by positivity
  have h := sum_dis_JAe_GBe_le V n P hk S S' check B T hL i
  rw [Fintype.sum_prod_type, card_idx_eq, mul_assoc] at h
  calc ∑ x, disPolyA V n P hk S S' check B T hL i x
      ≤ ∑ x, ((∑ w, M.dis (JAe V n P hk S S' check B T hL (blk P i) (x, w))
          (GBe V n P hk S S' check B T hL i (x, w))) / Fintype.card (Coord P → Fq P hk)
        + errSZ P hk) := Finset.sum_le_sum fun x _ => disPolyA_le V n P hk S S' check B T hL i x
    _ = (∑ x, ∑ w, M.dis (JAe V n P hk S S' check B T hL (blk P i) (x, w))
          (GBe V n P hk S S' check B T hL i (x, w))) / Fintype.card (Coord P → Fq P hk)
        + Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * errSZ P hk := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ _ := by
        have : (∑ x, ∑ w, M.dis (JAe V n P hk S S' check B T hL (blk P i) (x, w))
            (GBe V n P hk S S' check B T hL i (x, w))) / Fintype.card (Coord P → Fq P hk)
            ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * (11 * (err6 V n P hk S S' check B T
              + 2916 * (1 - T.value) + err1 V n P hk S S' check B T)) := by
          rw [div_le_iff₀ hW]
          linarith
        linarith

/-- **Summed over the oracle halves**, Alice's placed `G` against Bob's `J`. -/
theorem sum_disPolyB_le (i : Fin 5) :
    ∑ x, disPolyB V n P hk S S' check B T hL i x
      ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * (11 * (err1 V n P hk S S' check B T
        + 2916 * (1 - T.value) + err6 V n P hk S S' check B T) + errSZ P hk) := by
  have hW : (0 : ℝ) < Fintype.card (Coord P → Fq P hk) := by positivity
  have h := sum_dis_GAe_JBe_le V n P hk S S' check B T hL i
  rw [Fintype.sum_prod_type, card_idx_eq, mul_assoc] at h
  calc ∑ x, disPolyB V n P hk S S' check B T hL i x
      ≤ ∑ x, ((∑ w, M.dis (GAe V n P hk S S' check B T hL i (x, w))
          (JBe V n P hk S S' check B T hL (blk P i) (x, w))) / Fintype.card (Coord P → Fq P hk)
        + errSZ P hk) := Finset.sum_le_sum fun x _ => disPolyB_le V n P hk S S' check B T hL i x
    _ = (∑ x, ∑ w, M.dis (GAe V n P hk S S' check B T hL i (x, w))
          (JBe V n P hk S S' check B T hL (blk P i) (x, w))) / Fintype.card (Coord P → Fq P hk)
        + Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * errSZ P hk := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ _ := by
        have : (∑ x, ∑ w, M.dis (GAe V n P hk S S' check B T hL i (x, w))
            (JBe V n P hk S S' check B T hL (blk P i) (x, w))) / Fintype.card (Coord P → Fq P hk)
            ≤ Fintype.card (Fin (V.sampler.dim n) → 𝔽₂) * (11 * (err1 V n P hk S S' check B T
              + 2916 * (1 - T.value) + err6 V n P hk S S' check B T)) := by
          rw [div_le_iff₀ hW]
          linarith
        linarith

end MIPRE.AnswerReduction

end

end


