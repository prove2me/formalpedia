-- Prove2me | Definitions.hex_76.hex_af.Def_VSubmissionRecordOneNinthGlobalLowLight
-- name    : VSubmissionRecordOneNinthGlobalLowLight
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:07:34.582831+00:00
-- url     : https://prove2.me/theorems/76af0806-064b-5850-878b-4212e2c00b70
-- title:
--   Van der Waerden module Submission.Record.OneNinthGlobalLowLight
-- statement:
--   Module `Submission.Record.OneNinthGlobalLowLight` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_78.hex_08.Def_VSubmissionRecordOneNinthAdaptiveMesh
import Definitions.hex_ae.hex_1f.Def_VSubmissionRecordHighLightAggregate
import Definitions.hex_90.hex_9a.Def_VSubmissionRecordOneNinthHeavyReturn
import Definitions.hex_c6.hex_66.Def_VSubmissionRecordOneNinthOuterChoice
import Definitions.hex_dd.hex_6e.Def_VSubmissionRecordOneNinthCarry
import Definitions.hex_9b.hex_26.Def_VSubmissionRecordRunCodeGlobalPeriods
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open Filter Topology
open FiniteProbability

/-- All affine perturbation-key words for a one-ninth scale, lifted into the
single ambient key space used by the Bernoulli event. -/
noncomputable def oneNinthGlobalRunCodeKeyWords (k : ℕ) (s : OneNinthPrimeScale k) :
    Finset (Fin k → GlobalKeySpace
      (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)) :=
  (CyclicColoring.affineProgressions s.q s.D
    (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) k).image
    (fun ad => globalKeyWord
      (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
      (fun j : Fin k => ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2))

theorem oneNinthGlobalRunCodeKeyWords_contains_affine
    (k : ℕ) (s : OneNinthPrimeScale k)
    {ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D}
    (had : ad ∈ CyclicColoring.affineProgressions s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) k) :
    globalKeyWord
      (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
      (fun j : Fin k => ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2) ∈
      oneNinthGlobalRunCodeKeyWords k s := by
  unfold oneNinthGlobalRunCodeKeyWords
  exact Finset.mem_image.mpr ⟨ad, had, rfl⟩

/-- Every actual heavy-return class contributes its key word to the existing
finite family of affine run-code key words. This lets subsequent probability
bounds reuse the global key-word entropy and multiplicity estimates. -/
theorem oneNinthGlobalRunCodeKeyWords_contains_heavyReturnClass
    {k : ℕ} (s : OneNinthPrimeScale k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) (hd : d ≠ 0) :
    globalKeyWord
      (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)
      (fun z : Fin k => (a + j • d) +
        (z.val : CyclicGroup s.q s.D) * (h • d)) ∈
      oneNinthGlobalRunCodeKeyWords k s := by
  have had := OneNinthOuterChoice.heavyReturn_returnClass_mem_affineProgressions
    s R hk hd
  exact oneNinthGlobalRunCodeKeyWords_contains_affine (k := k) (s := s)
    (ad := (a + j • d, h • d)) had

theorem oneNinthGlobalRunCodeKeyWords_nonempty (k : ℕ)
    (s : OneNinthPrimeScale k) (hscale : fixedScale k < k) :
    (oneNinthGlobalRunCodeKeyWords k s).Nonempty := by
  unfold oneNinthGlobalRunCodeKeyWords
  exact (s.runCode_affineProgressions_nonempty hscale).image _

theorem oneNinthGlobalRunCodeKeyWords_fiber_card_le_two
    {k : ℕ} (s : OneNinthPrimeScale k) (hscale : fixedScale k < k)
    (w : Fin k → GlobalKeySpace
      (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x))
    (hw : w ∈ oneNinthGlobalRunCodeKeyWords k s) :
    ∀ a : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x),
      (Finset.univ.filter fun j : Fin k => w j = a).card ≤ 2 := by
  classical
  unfold oneNinthGlobalRunCodeKeyWords at hw
  obtain ⟨ad, had, hword⟩ := Finset.mem_image.mp hw
  have hd : ad.2 ≠ 0 := ((CyclicColoring.mem_affineProgressions ad).mp had).1
  intro a
  rw [← hword]
  exact globalKeyWord_fiber_card_le_two (k := k)
    (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
    (fun j : Fin k => ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2)
    (s.runCode_dilation_key_fiber_card_le_two hscale ad.1 ad.2 hd) a

/-- The ambient finite-key encoding preserves the multiplicity-two bound on
an actual heavy-return class, in the form consumed by global Bernoulli event
families. -/
theorem oneNinthGlobalRunCodeKeyWords_heavyReturnClass_fiber_card_le_two
    {k : ℕ} (s : OneNinthPrimeScale k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) (hscale : fixedScale k < k) (hd : d ≠ 0)
    (key : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)) :
    (Finset.univ.filter fun z : Fin k =>
      globalKeyOf (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x)
        ((a + j • d) + (z.val : CyclicGroup s.q s.D) * (h • d)) = key).card ≤ 2 := by
  let rawKey : CyclicGroup s.q s.D → (Fin s.D → s.mesh.Label) × ℤ := fun x =>
    perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x
  let word := globalKeyWord rawKey (fun z : Fin k =>
    (a + j • d) + (z.val : CyclicGroup s.q s.D) * (h • d))
  have hw : word ∈ oneNinthGlobalRunCodeKeyWords k s := by
    exact oneNinthGlobalRunCodeKeyWords_contains_heavyReturnClass s R hk hd
  exact oneNinthGlobalRunCodeKeyWords_fiber_card_le_two s hscale word hw key

/-- The actual affine key-word family, with the period coordinate included in
the union, retains an exponential low-light avoidance bound. The entropy
condition explicitly accounts for all periods `h ≤ H`. -/
theorem oneNinthGlobalRunCode_lowLight_period_union
    {k H M : ℕ} (s : OneNinthPrimeScale k)
    (keyWords : Finset (Fin k → GlobalKeySpace
      (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)))
    (hWords : keyWords = oneNinthGlobalRunCodeKeyWords k s)
    (hscale : fixedScale k < k)
    (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hmargin : Real.log ((keyWords.card * (H + 1) : ℕ) : ℝ) +
      (M : ℝ) * Real.log ((2 * H * k * k + 1 : ℕ) : ℝ) ≤ p * k / 8) :
    prob (bernoulliWeight p)
      (runCodePositionFlipPeriodFamily (H := H) (k := k) (M := M)
        keyWords target) ≤ Real.exp (-p * k / 8) := by
  have hN : 0 < keyWords.card := by
    rw [hWords]
    exact Finset.card_pos.mpr (oneNinthGlobalRunCodeKeyWords_nonempty k s hscale)
  apply runCodePositionFlipPeriodFamily_probability_exp_bound keyWords
    (fun w hw a => oneNinthGlobalRunCodeKeyWords_fiber_card_le_two s hscale w
      (hWords ▸ hw) a) target p hp hpHalf hN hmargin

/-- The exact run-code scale has enough entropy margin even after taking a
union over every period `h ≤ 2k`. The factor `2k+1` is charged from the
unused half of the low-light entropy budget by doubling the Bernoulli rate. -/
theorem eventually_oneNinth_globalRunCode_period_margin :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      let keyWords := oneNinthGlobalRunCodeKeyWords k s
      0 ≤ 2 * (k : ℝ) ^ (-fcB : ℝ) ∧
      2 * (k : ℝ) ^ (-fcB : ℝ) ≤ 1 / 2 ∧
      Real.log ((keyWords.card * (2 * k + 1) : ℕ) : ℝ) +
        (fixedScale k : ℝ) *
          Real.log ((4 * k * k * k + 1 : ℕ) : ℝ) ≤
        (2 * (k : ℝ) ^ (-fcB : ℝ)) * k / 8 := by
  have hlog := Scaling.eventually_rpow_log_le
    (a := 0) (b := (1 - fcB)) (C := 2) (eps := 1 / 8)
    (by linarith [fcBlt, fcAlt]) (by norm_num) (by norm_num)
  have hsmall := Scaling.eventually_rpow_le
    (a := -fcB) (b := 0) (C := 1) (eps := 1 / 4)
    (by linarith [fcBpos]) (by norm_num) (by norm_num)
  have hent := OneNinthPrimeScale.eventually_actual_keyWord_entropy_runCode_dilation
  have hsource := fixed_eventually_oneNinth_source_runCode_entropy_eight
    (C := 120) (η := fcE) (by norm_num) (by linarith [fcCe,fcEpos])
  have hscale := OneNinthPrimeScale.eventually_fixedScale_lt_k
  filter_upwards [hlog, hsmall, hent, hsource, hscale,
      eventually_ge_atTop (3 : ℕ)] with k hlog hsmall hent hsource hscale hk
  intro s
  let keyWords := oneNinthGlobalRunCodeKeyWords k s
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hp0 : 0 ≤ (k : ℝ) ^ (-fcB : ℝ) := Real.rpow_nonneg (by positivity) _
  have hp0small : (k : ℝ) ^ (-fcB : ℝ) ≤ 1 / 4 := by
    simpa only [Real.rpow_zero, one_mul, mul_one] using hsmall
  have hprate : (0 : ℝ) ≤ 2 * (k : ℝ) ^ (-fcB : ℝ) := by positivity
  have hprateHalf : 2 * (k : ℝ) ^ (-fcB : ℝ) ≤ 1 / 2 := by
    calc
      _ ≤ 2 * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hp0small (by norm_num)
      _ = 1 / 2 := by norm_num
  have hlogsmall : 2 * Real.log k ≤ (k : ℝ) ^ ((1 - fcB) : ℝ) / 8 := by
    have hh : 2 * Real.log k ≤ (1 / 8 : ℝ) * (k : ℝ) ^ ((1 - fcB) : ℝ) := by
      simpa [Real.rpow_zero] using hlog
    calc
      _ ≤ (1 / 8 : ℝ) * (k : ℝ) ^ ((1 - fcB) : ℝ) := hh
      _ = (k : ℝ) ^ ((1 - fcB) : ℝ) / 8 := by ring
  have hnat : 2 * k + 1 ≤ k * k := by nlinarith
  have hlogperiod : Real.log ((2 * k + 1 : ℕ) : ℝ) ≤
      (k : ℝ) ^ (-fcB : ℝ) * k / 8 := by
    have hreal : (2 * k + 1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      calc
        _ ≤ (k : ℝ) * k := by exact_mod_cast hnat
        _ = (k : ℝ) ^ 2 := by ring
    have hlogs := Real.log_le_log (by positivity : (0 : ℝ) < (2 * k + 1 : ℝ)) hreal
    rw [Real.log_pow] at hlogs
    have hpow : (k : ℝ) ^ (-fcB : ℝ) * k =
        (k : ℝ) ^ ((1 - fcB) : ℝ) := by
      calc
        _ = (k : ℝ) ^ (-fcB : ℝ) * (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (k : ℝ) ^ ((-fcB : ℝ) + 1) := by rw [← Real.rpow_add hkpos]
        _ = _ := by ring_nf
    have hlogs' : Real.log ((2 * k + 1 : ℕ) : ℝ) ≤ 2 * Real.log k := by
      exact_mod_cast hlogs
    calc
      Real.log ((2 * k + 1 : ℕ) : ℝ) ≤ 2 * Real.log k := hlogs'
      _ ≤ (k : ℝ) ^ ((1 - fcB) : ℝ) / 8 := hlogsmall
      _ = (k : ℝ) ^ (-fcB : ℝ) * k / 8 := by rw [hpow]
  have hNposRaw : 0 < ((CyclicColoring.affineProgressions s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) k).image
      (fun ad (j : Fin k) => perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
        (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2))).card := by
    exact Finset.card_pos.mpr <| (s.runCode_affineProgressions_nonempty hscale).image _
  have hglobalCard := affineProgression_globalKeyWord_card_eq (mesh := s.mesh)
    (q := s.q) (D := s.D)
    (dilation := OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) (k := k)
  have hNpos : 0 < keyWords.card := by
    change 0 < (oneNinthGlobalRunCodeKeyWords k s).card
    rw [oneNinthGlobalRunCodeKeyWords, ← hglobalCard]
    exact hNposRaw
  have hNentropyRaw := hent s
  have hNentropy : Real.log (keyWords.card : ℝ) ≤
      ((8 * fcC) + 8 * fcE) * (k : ℝ) ^ ((1 - fcA) : ℝ) *
        Real.log k + 120 * s.D * Real.log k := by
    change Real.log ((oneNinthGlobalRunCodeKeyWords k s).card : ℝ) ≤ _
    rw [oneNinthGlobalRunCodeKeyWords, ← hglobalCard]
    exact hNentropyRaw
  have hDceil : (s.D : ℝ) < (k : ℝ) ^ (fcA : ℝ) + 1 := by
    rw [s.hD]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
  have hDpow1 : 1 ≤ (k : ℝ) ^ (fcA : ℝ) :=
    Real.one_le_rpow (by linarith) fcApos.le
  have hDupper : (s.D : ℝ) ≤ 2 * (k : ℝ) ^ (fcA : ℝ) := by nlinarith
  have hNrun := hsource (keyWords.card) s.D (2 * k) (fixedScale k)
    (by exact_mod_cast hDupper) (by omega) (by rfl) hNentropy
  have hlogprod : Real.log ((keyWords.card * (2 * k + 1) : ℕ) : ℝ) =
      Real.log (keyWords.card : ℝ) + Real.log ((2 * k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine ⟨hprate, hprateHalf, ?_⟩
  rw [hlogprod]
  have hsum := add_le_add hNrun hlogperiod
  convert hsum using 1
  · rfl
  · ring
  · ring

/-- The exact run-code witness for a bad return progression embeds into the
single common-key event union whenever its period is within the cutoff. -/
theorem exactRunCode_bad_mem_globalPeriodFamily
    {L Key : Type*} [Fintype Key] [DecidableEq Key] [DecidableEq L]
    {H k M h : ℕ} (keyWords : Finset (Fin k → Key))
    (word : Fin k → L) (key : Fin k → Key) (s : Finset L)
    (code : ColoredRunDescriptions h k M) (color : L → Bool)
    (hkey : key ∈ keyWords) (hh : h ≤ H) (target : Bool) (ξ : Key → Bool)
    (hcode : ∀ i b, HasRunColor code i b ↔ word i ∈ s ∧ color (word i) = b)
    (hmono : ∀ i, word i ∈ s →
      flipColor (color (word i)) (ξ (key i)) = target)
    (hlarge : 2 * (runCodeHeavyPositions word s).card > k) :
    ξ ∈ runCodePositionFlipPeriodFamily (H := H) (k := k) (M := M)
      keyWords target := by
  apply runCodePositionFlipFamily_subset_periodFamily
    keyWords key hkey hh target
  exact exactRunCode_bad_mem_positionFlipFamily word key s code color
    hcode target ξ hmono hlarge

/-- A bad-run witness stated on the usual progression-local finite key image
lifts to the shared global key union without changing any flip on the
progression. -/
theorem exactRunCode_local_bad_mem_globalPeriodFamily
    {X Raw L : Type*} [Fintype X] [DecidableEq Raw] [DecidableEq L]
    {H k M h : ℕ} (rawKey : X → Raw) (point : Fin k → X)
    (keyWords : Finset (Fin k → GlobalKeySpace rawKey))
    (word : Fin k → L) (s : Finset L)
    (code : ColoredRunDescriptions h k M) (color : L → Bool)
    (hkey : globalKeyWord rawKey point ∈ keyWords) (hh : h ≤ H)
    (target : Bool)
    (ξ : FiniteKeyImage (fun i => rawKey (point i)) → Bool)
    (hcode : ∀ i b, HasRunColor code i b ↔ word i ∈ s ∧ color (word i) = b)
    (hmono : ∀ i, word i ∈ s →
      flipColor (color (word i)) (ξ (finiteKeyOf (fun i => rawKey (point i)) i)) = target)
    (hlarge : 2 * (runCodeHeavyPositions word s).card > k) :
    extendFiniteKeyAssignment rawKey point ξ ∈
      runCodePositionFlipPeriodFamily (H := H) (k := k) (M := M)
        keyWords target := by
  apply exactRunCode_bad_mem_globalPeriodFamily keyWords word
    (globalKeyWord rawKey point) s code color hkey hh target
    (extendFiniteKeyAssignment rawKey point ξ) hcode ?_ hlarge
  intro i hi
  change flipColor (color (word i))
    (extendFiniteKeyAssignment rawKey point ξ (globalKeyOf rawKey (point i))) = target
  rw [extendFiniteKeyAssignment_on_point]
  exact hmono i hi

/-- If the output of a local key-flip assignment makes the whole word a
single target color, then any exact heavy-run code of support above half the
positions forces that assignment into the shared period union. -/
theorem monochromatic_local_flip_mem_globalPeriodFamily
    {X Raw L : Type*} [Fintype X] [DecidableEq Raw] [DecidableEq L]
    {H k M h : ℕ} (rawKey : X → Raw) (point : Fin k → X)
    (keyWords : Finset (Fin k → GlobalKeySpace rawKey))
    (word : Fin k → L) (heavy : Finset L)
    (code : ColoredRunDescriptions h k M) (color : L → Bool)
    (hkey : globalKeyWord rawKey point ∈ keyWords) (hh : h ≤ H)
    (target : Bool)
    (ξ : FiniteKeyImage (fun i => rawKey (point i)) → Bool)
    (hcode : ∀ i b, HasRunColor code i b ↔ word i ∈ heavy ∧ color (word i) = b)
    (hlarge : 2 * (runCodeHeavyPositions word heavy).card > k)
    (hmono : ξ ∈ SparsePerturbation.targetEvent
      (fun i => (color (word i), finiteKeyOf (fun i => rawKey (point i)) i)) target) :
    extendFiniteKeyAssignment rawKey point ξ ∈
      runCodePositionFlipPeriodFamily (H := H) (k := k) (M := M)
        keyWords target := by
  apply exactRunCode_local_bad_mem_globalPeriodFamily rawKey point keyWords
    word heavy code color hkey hh target ξ hcode ?_ hlarge
  intro i hi
  have hxor := (SparsePerturbation.mem_targetEvent _ _ _).mp hmono i
  have hflip : flipColor (color (word i))
      (ξ (finiteKeyOf (fun i => rawKey (point i)) i)) =
      Bool.xor (color (word i)) (ξ (finiteKeyOf (fun i => rawKey (point i)) i)) := by
    cases color (word i) <;> cases ξ (finiteKeyOf (fun i => rawKey (point i)) i) <;> rfl
  rw [hflip]
  exact hxor

/-- Specialize the local-to-global bridge to the actual affine family used
in the one-ninth scale. -/
theorem oneNinth_actualAffine_local_bad_mem_globalPeriodFamily
    {L : Type*} [DecidableEq L] (k H M h : ℕ) (s : OneNinthPrimeScale k)
    {ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D}
    (had : ad ∈ CyclicColoring.affineProgressions s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) k)
    (hh : h ≤ H) (word : Fin k → L) (heavy : Finset L)
    (code : ColoredRunDescriptions h k M) (color : L → Bool)
    (ξ : FiniteKeyImage (fun j : Fin k => perturbationKey s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
      (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2)) → Bool)
    (hcode : ∀ i b, HasRunColor code i b ↔ word i ∈ heavy ∧ color (word i) = b)
    (hmono : ∀ i, word i ∈ heavy →
      flipColor (color (word i))
        (ξ (finiteKeyOf (fun j : Fin k => perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2)) i)) = false)
    (hlarge : 2 * (runCodeHeavyPositions word heavy).card > k) :
    extendFiniteKeyAssignment
      (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
      (fun j : Fin k => ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2) ξ ∈
      runCodePositionFlipPeriodFamily (H := H) (k := k) (M := M)
        (oneNinthGlobalRunCodeKeyWords k s) false := by
  let rawKey : CyclicGroup s.q s.D → (Fin s.D → s.mesh.Label) × ℤ :=
    fun x => perturbationKey s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x
  let point : Fin k → CyclicGroup s.q s.D :=
    fun j => ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2
  have hkey : globalKeyWord rawKey point ∈ oneNinthGlobalRunCodeKeyWords k s := by
    exact oneNinthGlobalRunCodeKeyWords_contains_affine k s had
  change extendFiniteKeyAssignment rawKey point ξ ∈ _
  exact exactRunCode_local_bad_mem_globalPeriodFamily rawKey point
    (oneNinthGlobalRunCodeKeyWords k s) word heavy code color hkey hh false ξ
    hcode (by
      intro i hi
      simpa [rawKey, point] using hmono i hi) hlarge

/-- In the actual one-ninth affine family, a monochromatic output on a
progression with an exact large heavy-run code lies in the global period
union. This is the event-inclusion interface needed by the low-light LLL. -/
theorem oneNinth_actualAffine_monochromatic_mem_globalPeriodFamily
    {L : Type*} [DecidableEq L] (k H M h : ℕ) (s : OneNinthPrimeScale k)
    {ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D}
    (had : ad ∈ CyclicColoring.affineProgressions s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) k)
    (hh : h ≤ H) (word : Fin k → L)
    (code : ColoredRunDescriptions h k M) (color : L → Bool)
    (ξ : FiniteKeyImage (fun j : Fin k => perturbationKey s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
      (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2)) → Bool)
    (hcode : ∀ i b, HasRunColor code i b ↔
      word i ∈ heavySupport word M ∧ color (word i) = b)
    (hlow : (lightPositions word M).card < (k : ℝ) / 2)
    (hmono : ξ ∈ SparsePerturbation.targetEvent
      (fun i => (color (word i), finiteKeyOf
        (fun j : Fin k => perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2)) i)) false) :
    extendFiniteKeyAssignment
      (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
      (fun j : Fin k => ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2) ξ ∈
      runCodePositionFlipPeriodFamily (H := H) (k := k) (M := M)
        (oneNinthGlobalRunCodeKeyWords k s) false := by
  let rawKey : CyclicGroup s.q s.D → (Fin s.D → s.mesh.Label) × ℤ :=
    fun x => perturbationKey s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x
  let point : Fin k → CyclicGroup s.q s.D :=
    fun j => ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2
  have hkey : globalKeyWord rawKey point ∈ oneNinthGlobalRunCodeKeyWords k s :=
    oneNinthGlobalRunCodeKeyWords_contains_affine k s had
  change extendFiniteKeyAssignment rawKey point ξ ∈ _
  have hlarge : 2 * (runCodeHeavyPositions word (heavySupport word M)).card > k :=
    runCodeHeavyPositions_large_of_lowLight word hlow
  apply monochromatic_local_flip_mem_globalPeriodFamily rawKey point
    (oneNinthGlobalRunCodeKeyWords k s) word (heavySupport word M) code color
    hkey hh false ξ hcode hlarge
  simpa [rawKey, point] using hmono

/-- A genuine one-ninth heavy-return supplies the run code automatically:
any monochromatic output on a low-light affine progression belongs to the
shared global event family. -/
theorem oneNinth_heavyReturn_monochromatic_mem_globalPeriodFamily
    {k H : ℕ} (s : OneNinthPrimeScale k) (hk : 64 ≤ k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU ad.1 ad.2 beta j h)
    (hh : h ≤ H)
    (had : ad ∈ CyclicColoring.affineProgressions s.q s.D
      (oneNinthSourceDilation k) k)
    (color : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label → Bool)
    (hlow : (lightPositions
      (fun i : Fin k => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2))
      (fixedScale k)).card < (k : ℝ) / 2)
    (ξ : FiniteKeyImage (fun i : Fin k => perturbationKey s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
      (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2)) → Bool)
    (hmono : ξ ∈ SparsePerturbation.targetEvent
      (fun i => (color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2)),
        finiteKeyOf (fun z : Fin k => perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
          (ad.1 + (z.val : CyclicGroup s.q s.D) * ad.2)) i)) false) :
    extendFiniteKeyAssignment
      (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
        (oneNinthSourceDilation k) x)
      (fun i : Fin k => ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2) ξ ∈
      runCodePositionFlipPeriodFamily (H := H) (k := k)
        (M := fixedScale k) (oneNinthGlobalRunCodeKeyWords k s) false := by
  obtain ⟨code, hcode₀⟩ := OneNinthOuterChoice.heavyReturn_runCode s R color hk
  let word : Fin k → FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label :=
    fun i => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2)
  have hcode : ∀ i b, HasRunColor code i b ↔
      word i ∈ heavySupport word (fixedScale k) ∧ color (word i) = b := by
    intro i b
    have h := hcode₀ i b
    simpa [word, mem_heavySupport_iff, wordMultiplicity,
      oneNinthSourceDilation] using h
  exact oneNinth_actualAffine_monochromatic_mem_globalPeriodFamily
    k H (fixedScale k) h s had hh word code color ξ hcode hlow
    (by simpa [word] using hmono)

/-- Expose the particular key-word/period component forced by a low-light
monochromatic heavy return, rather than only its membership in the total union.
This lets an ambient assignment be compared with its progression-local
restriction using equality on the keys actually sampled by that word. -/
theorem oneNinth_heavyReturn_monochromatic_mem_periodWord
    {k : ℕ} (s : OneNinthPrimeScale k) (hk : 64 ≤ k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU ad.1 ad.2 beta j h)
    (had : ad ∈ CyclicColoring.affineProgressions s.q s.D
      (oneNinthSourceDilation k) k)
    (color : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label → Bool)
    (hlow : (lightPositions
      (fun i : Fin k => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2))
      (fixedScale k)).card < (k : ℝ) / 2)
    (ξ : FiniteKeyImage (fun i : Fin k => perturbationKey s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
      (ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2)) → Bool)
    (hmono : ξ ∈ SparsePerturbation.targetEvent
      (fun i => (color (literalFullLabel s.mesh s.q s.D
        (oneNinthSourceDilation k) (oneNinthSourceUniformCount s) hU
        (ad.1 + i.val • ad.2)),
        finiteKeyOf (fun z : Fin k => perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k)
          (ad.1 + (z.val : CyclicGroup s.q s.D) * ad.2)) i)) false) :
      extendFiniteKeyAssignment
        (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
          (oneNinthSourceDilation k) x)
        (fun i : Fin k => ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2) ξ ∈
        runCodePositionFlipFamily (h := h) (k := k)
          (M := fixedScale k)
          (globalKeyWord
            (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
              (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
            (fun i : Fin k => ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2)) false := by
  obtain ⟨code, hcode₀⟩ := OneNinthOuterChoice.heavyReturn_runCode s R color hk
  let word : Fin k → FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label :=
    fun i => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2)
  have hcode : ∀ i b, HasRunColor code i b ↔
      word i ∈ heavySupport word (fixedScale k) ∧ color (word i) = b := by
    intro i b
    have h := hcode₀ i b
    simpa [word, mem_heavySupport_iff, wordMultiplicity,
      oneNinthSourceDilation] using h
  have hlarge : 2 * (runCodeHeavyPositions word
      (heavySupport word (fixedScale k))).card > k :=
    runCodeHeavyPositions_large_of_lowLight word hlow
  let rawKey : CyclicGroup s.q s.D → (Fin s.D → s.mesh.Label) × ℤ :=
    fun x => perturbationKey s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x
  let point : Fin k → CyclicGroup s.q s.D :=
    fun i => ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2
  have hkey : globalKeyWord rawKey point ∈ oneNinthGlobalRunCodeKeyWords k s := by
    simpa [rawKey, point, oneNinthSourceDilation] using
      oneNinthGlobalRunCodeKeyWords_contains_affine k s had
  change extendFiniteKeyAssignment rawKey point ξ ∈
    runCodePositionFlipFamily (h := h) (k := k) (M := fixedScale k)
      (globalKeyWord rawKey point) false
  apply exactRunCode_bad_mem_positionFlipFamily
    word (globalKeyWord rawKey point) (heavySupport word (fixedScale k))
    code color hcode false (extendFiniteKeyAssignment rawKey point ξ) ?_ hlarge
  intro i hi
  have hxor := (SparsePerturbation.mem_targetEvent _ _ _).mp hmono i
  have hflip : flipColor (color (word i))
      (ξ (finiteKeyOf (fun z : Fin k => rawKey (point z)) i)) =
      Bool.xor (color (word i))
        (ξ (finiteKeyOf (fun z : Fin k => rawKey (point z)) i)) := by
    cases color (word i) <;>
      cases ξ (finiteKeyOf (fun z : Fin k => rawKey (point z)) i) <;> rfl
  change flipColor (color (word i))
    (extendFiniteKeyAssignment rawKey point ξ (globalKeyOf rawKey (point i))) = false
  rw [extendFiniteKeyAssignment_on_point, hflip]
  exact hxor

/-- The exact parameter choices give the complete common-key, all-period
low-light probability estimate at the one-ninth scale. -/
theorem eventually_oneNinth_global_lowLight_period_union :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      prob (bernoulliWeight (2 * (k : ℝ) ^ (-fcB : ℝ)))
        (runCodePositionFlipPeriodFamily (H := 2 * k)
          (M := fixedScale k)
          (oneNinthGlobalRunCodeKeyWords k s) false) ≤
        Real.exp (-(2 * (k : ℝ) ^ (-fcB : ℝ)) * k / 8) := by
  filter_upwards [eventually_oneNinth_globalRunCode_period_margin,
      OneNinthPrimeScale.eventually_fixedScale_lt_k] with k hmargin hscale
  intro s
  have hmargin := hmargin s
  rcases hmargin with ⟨hp, hpHalf, hm⟩
  have hm' : Real.log (((oneNinthGlobalRunCodeKeyWords k s).card * (2 * k + 1) : ℕ) : ℝ) +
      (fixedScale k : ℝ) * Real.log ((2 * (2 * k) * k * k + 1 : ℕ) : ℝ) ≤
      (2 * (k : ℝ) ^ (-fcB : ℝ)) * k / 8 := by
    convert hm using 1
    push_cast
    ring_nf
  exact oneNinthGlobalRunCode_lowLight_period_union s
    (oneNinthGlobalRunCodeKeyWords k s) rfl hscale false
    (2 * (k : ℝ) ^ (-fcB : ℝ)) hp hpHalf hm'

/-- The checked low-light union bound is strictly below one, so a single
ambient key assignment avoids every low-light monochromatic run-code event
simultaneously. -/
theorem eventually_oneNinth_global_lowLight_avoided :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∃ ξ : (GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
        perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)) → Bool,
        ξ ∉ runCodePositionFlipPeriodFamily (H := 2 * k)
          (M := fixedScale k)
          (oneNinthGlobalRunCodeKeyWords k s) false := by
  filter_upwards [eventually_oneNinth_global_lowLight_period_union] with k hunion
  intro s
  let p : ℝ := 2 * (k : ℝ) ^ (-fcB : ℝ)
  have hkpos : (0 : ℝ) < k := by
    have h := s.k_lower
    exact_mod_cast (show 0 < k by omega)
  have hp : 0 < p := by
    dsimp [p]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hkpos _)
  have hexp' : Real.exp (-(2 * (k : ℝ) ^ (-fcB : ℝ)) * k / 8) < 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    have hrpow : 0 < (k : ℝ) ^ (-fcB : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hkpos) _
    nlinarith [hrpow]
  have hprob : prob (bernoulliWeight p)
      (runCodePositionFlipPeriodFamily (H := 2 * k)
        (M := fixedScale k)
        (oneNinthGlobalRunCodeKeyWords k s) false) < 1 := by
    have hbound := hunion s
    exact lt_of_le_of_lt hbound hexp'
  exact FiniteProbability.exists_not_mem_of_prob_lt_one
    (FiniteProbability.sum_bernoulliWeight p) _ hprob

/-- Combine low-light run-code events and high-light signature events on the
same ambient Bernoulli space. This is the exact finite-probability step needed
after the two quantitative estimates have been established. -/
theorem exists_ambient_assignment_avoiding_low_and_high_events
    {Key : Type*} [Fintype Key] [DecidableEq Key]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (lowEvents highEvents : Finset (Key → Bool))
    (lowBudget highBudget : ℝ)
    (hlow : prob (bernoulliWeight p) lowEvents ≤ lowBudget)
    (hhigh : prob (bernoulliWeight p) highEvents ≤ highBudget)
    (hbudget : lowBudget + highBudget < 1) :
    ∃ ξ : Key → Bool, ξ ∉ lowEvents ∧ ξ ∉ highEvents := by
  have hweight : ∀ ξ : Key → Bool, 0 ≤ bernoulliWeight p ξ :=
    fun ξ => bernoulliWeight_nonneg hp hp1 ξ
  have hunion := prob_union_le hweight lowEvents highEvents
  have hlt : prob (bernoulliWeight p) (lowEvents ∪ highEvents) < 1 := by
    calc
      _ ≤ prob (bernoulliWeight p) lowEvents +
          prob (bernoulliWeight p) highEvents := hunion
      _ ≤ lowBudget + highBudget := add_le_add hlow hhigh
      _ < 1 := hbudget
  obtain ⟨ξ, hξ⟩ := exists_not_mem_of_prob_lt_one
    (sum_bernoulliWeight (Key := Key) p) (lowEvents ∪ highEvents) hlt
  exact ⟨ξ, fun h => hξ (Finset.mem_union.mpr (Or.inl h)),
    fun h => hξ (Finset.mem_union.mpr (Or.inr h))⟩

/-- Simultaneous avoidance of three finite event families, with the same
finite Bernoulli assignment. The third family is kept explicit so rich-word
signatures can be combined with low-light and eligible high-light events. -/
theorem exists_ambient_assignment_avoiding_four_events
    {Key : Type*} [Fintype Key] [DecidableEq Key]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (events₀ events₁ events₂ events₃ : Finset (Key → Bool))
    (budget₀ budget₁ budget₂ budget₃ : ℝ)
    (h₀ : prob (bernoulliWeight p) events₀ ≤ budget₀)
    (h₁ : prob (bernoulliWeight p) events₁ ≤ budget₁)
    (h₂ : prob (bernoulliWeight p) events₂ ≤ budget₂)
    (h₃ : prob (bernoulliWeight p) events₃ ≤ budget₃)
    (hbudget : budget₀ + budget₁ + budget₂ + budget₃ < 1) :
    ∃ ξ : Key → Bool, ξ ∉ events₀ ∧ ξ ∉ events₁ ∧ ξ ∉ events₂ ∧ ξ ∉ events₃ := by
  have hweight : ∀ ξ : Key → Bool, 0 ≤ bernoulliWeight p ξ :=
    fun ξ => bernoulliWeight_nonneg hp hp1 ξ
  have h12 := prob_union_le hweight events₁ events₂
  have h12bound : prob (bernoulliWeight p) (events₁ ∪ events₂) ≤ budget₁ + budget₂ :=
    le_trans h12 (add_le_add h₁ h₂)
  have h123 := prob_union_le hweight (events₁ ∪ events₂) events₃
  have h123bound : prob (bernoulliWeight p) ((events₁ ∪ events₂) ∪ events₃) ≤
      budget₁ + budget₂ + budget₃ := by
    calc
      _ ≤ prob (bernoulliWeight p) (events₁ ∪ events₂) +
          prob (bernoulliWeight p) events₃ := h123
      _ ≤ budget₁ + budget₂ + budget₃ := by linarith [h12bound, h₃]
  obtain ⟨ξ, hξ₀, hξrest⟩ :=
    exists_ambient_assignment_avoiding_low_and_high_events p hp hp1
      events₀ ((events₁ ∪ events₂) ∪ events₃) budget₀
      (budget₁ + budget₂ + budget₃) h₀ h123bound (by linarith)
  refine ⟨ξ, hξ₀, ?_, ?_, ?_⟩
  · intro h
    exact hξrest (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h))))
  · intro h
    exact hξrest (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h))))
  · intro h
    exact hξrest (Finset.mem_union.mpr (Or.inr h))

/-- Simultaneous avoidance of three finite event families, with the same
finite Bernoulli assignment. The third family is kept explicit so rich-word
signatures can be combined with low-light and eligible high-light events. -/
theorem exists_ambient_assignment_avoiding_three_events
    {Key : Type*} [Fintype Key] [DecidableEq Key]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (lowEvents highEvents richEvents : Finset (Key → Bool))
    (lowBudget highBudget richBudget : ℝ)
    (hlow : prob (bernoulliWeight p) lowEvents ≤ lowBudget)
    (hhigh : prob (bernoulliWeight p) highEvents ≤ highBudget)
    (hrich : prob (bernoulliWeight p) richEvents ≤ richBudget)
    (hbudget : lowBudget + highBudget + richBudget < 1) :
    ∃ ξ : Key → Bool, ξ ∉ lowEvents ∧ ξ ∉ highEvents ∧ ξ ∉ richEvents := by
  have hweight : ∀ ξ : Key → Bool, 0 ≤ bernoulliWeight p ξ :=
    fun ξ => bernoulliWeight_nonneg hp hp1 ξ
  have hunion := prob_union_le hweight highEvents richEvents
  have hhighRich : prob (bernoulliWeight p) (highEvents ∪ richEvents) ≤
      highBudget + richBudget := by
    calc
      _ ≤ prob (bernoulliWeight p) highEvents +
          prob (bernoulliWeight p) richEvents := hunion
      _ ≤ highBudget + richBudget := add_le_add hhigh hrich
  obtain ⟨ξ, hξlow, hξrest⟩ :=
    exists_ambient_assignment_avoiding_low_and_high_events p hp hp1
      lowEvents (highEvents ∪ richEvents) lowBudget
      (highBudget + richBudget) hlow hhighRich (by linarith)
  refine ⟨ξ, hξlow, ?_, ?_⟩
  · intro h
    exact hξrest (Finset.mem_union.mpr (Or.inl h))
  · intro h
    exact hξrest (Finset.mem_union.mpr (Or.inr h))

/-- One-step composition of the low-light period union with the full
high-light signature union. The only remaining numerical obligation is the
explicit sum-of-budgets inequality. -/
theorem eventually_oneNinth_actual_low_high_budget :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∀ words : Finset (Fin k → FullLabel s.D
        (Fin (oneNinthSourceUniformCount s)) s.mesh.Label),
      0 < words.card →
      words.card ≤ oneNinthSourceWordBound s →
      Real.exp (-(2 * (k : ℝ) ^ (-fcB : ℝ)) * k / 8) < 1 / 4 ∧
      2 * ((words.card * (oneNinthGlobalRunCodeKeyWords k s).card : ℕ) : ℝ) *
          (2 * (k : ℝ) ^ (-fcB : ℝ)) ^ (k / 9) < 1 / 4 ∧
      2 * ((words.card * (oneNinthGlobalRunCodeKeyWords k s).card : ℕ) : ℝ) *
          (2 * (k : ℝ) ^ (-fcB : ℝ)) ^ (k / 400) < 1 / 4 := by
  have hwordSmall := eventually_oneNinthOuterWord_log_small
  have hkeySmall := eventually_oneNinth_globalRunCode_period_margin
  have hpowerSmall := Scaling.eventually_rpow_le
    (a := (1 - fcB)) (b := 1) (C := 1 / 4) (eps := 1 / 1280)
    (by linarith [fcBpos]) (by norm_num) (by norm_num)
  have hpowerLarge := Scaling.eventually_le_nat_rpow
    (t := (1 - fcB)) (by linarith [fcBlt,fcAlt]) 8
  filter_upwards [hwordSmall, hkeySmall, hpowerSmall, hpowerLarge,
      OneNinthPrimeScale.eventually_fixedScale_lt_k,
      Filter.eventually_ge_atTop (40000 : ℕ)] with k hwordSmall hkeySmall hpowerSmall hpowerLarge hscale hk
  intro s words hwordsPos hwordsCard
  let keyWords := oneNinthGlobalRunCodeKeyWords k s
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkeypos : 0 < keyWords.card := by
    dsimp [keyWords]
    exact Finset.card_pos.mpr (oneNinthGlobalRunCodeKeyWords_nonempty k s hscale)
  have hmargin := hkeySmall s
  dsimp [keyWords] at hmargin
  rcases hmargin with ⟨_, _, hm⟩
  have hlogProduct : Real.log ((keyWords.card * (2 * k + 1) : ℕ) : ℝ) =
      Real.log (keyWords.card : ℝ) + Real.log ((2 * k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  have hkeyLog : Real.log (keyWords.card : ℝ) ≤
      (2 * (k : ℝ) ^ (-fcB : ℝ)) * k / 8 := by
    have hlogPeriodNonneg : 0 ≤ Real.log ((2 * k + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1))
    have hproductBound : Real.log ((keyWords.card * (2 * k + 1) : ℕ) : ℝ) ≤
        (2 * (k : ℝ) ^ (-fcB : ℝ)) * k / 8 := by
      have hdescriptor : 0 ≤ (fixedScale k : ℝ) *
          Real.log ((4 * k * k * k + 1 : ℕ) : ℝ) := by
        have hlogNonneg : 0 ≤ Real.log ((4 * k * k * k + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * k * k * k + 1))
        exact mul_nonneg (by positivity) hlogNonneg
      nlinarith [hm, hdescriptor]
    rw [hlogProduct] at hproductBound
    linarith
  have hpowIdentity : (k : ℝ) ^ (-fcB : ℝ) * k =
      (k : ℝ) ^ ((1 - fcB) : ℝ) := by
    calc
      _ = (k : ℝ) ^ (-fcB : ℝ) * (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (k : ℝ) ^ ((-fcB : ℝ) + 1) := by rw [← Real.rpow_add hkpos]
      _ = _ := by ring_nf
  have hkeyLogSmall : Real.log (keyWords.card : ℝ) ≤ (k : ℝ) / 1280 := by
    calc
      _ ≤ (2 * (k : ℝ) ^ (-fcB : ℝ)) * k / 8 := hkeyLog
      _ = (1 / 4 : ℝ) * (k : ℝ) ^ ((1 - fcB) : ℝ) := by rw [← hpowIdentity]; ring
      _ ≤ (1 / 1280 : ℝ) * (k : ℝ) := by
        simpa [div_eq_mul_inv, mul_comm] using hpowerSmall
      _ = (k : ℝ) / 1280 := by ring
  have hwordsCardR : (words.card : ℝ) ≤ oneNinthSourceWordBoundReal s := by
    dsimp [oneNinthSourceWordBoundReal, oneNinthSourceUniformCount,
      oneNinthSourceDilation]
    exact_mod_cast hwordsCard
  have hwordLogSmall : Real.log (words.card : ℝ) ≤ (k : ℝ) / 1280 := by
    exact (Real.log_le_log (by exact_mod_cast hwordsPos) hwordsCardR).trans
      (hwordSmall s)
  have hp : (0 : ℝ) ≤ 2 * (k : ℝ) ^ (-fcB : ℝ) := by positivity
  have hpHalf : 2 * (k : ℝ) ^ (-fcB : ℝ) ≤ 1 / 2 := (hkeySmall s).2.1
  have hkHigh : 40 ≤ k := le_trans (by norm_num) hk
  have hhigh := oneNinth_highLight_entropy_budget hkHigh words.card keyWords.card
    hwordsPos hkeypos hwordLogSmall hkeyLogSmall
    (2 * (k : ℝ) ^ (-fcB : ℝ)) hp hpHalf
  have hlowArg : 2 ≤ (2 * (k : ℝ) ^ (-fcB : ℝ)) * k / 8 := by
    calc
      _ = (1 / 4 : ℝ) * ((k : ℝ) ^ (-fcB : ℝ) * k) := by ring
      _ = (1 / 4 : ℝ) * (k : ℝ) ^ ((1 - fcB) : ℝ) := by rw [hpowIdentity]
      _ ≥ 2 := by nlinarith [hpowerLarge]
  have hloghi : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hexpQuarter : Real.exp (-2 : ℝ) < 1 / 4 := by
    calc
      _ < Real.exp (-2 * Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 / 4 := by
        have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num,
            Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
          ring
        rw [show -2 * Real.log 2 = -Real.log 4 by rw [hlog4]; ring,
          Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        norm_num
  have hlow : Real.exp (-(2 * (k : ℝ) ^ (-fcB : ℝ)) * k / 8) < 1 / 4 := by
    calc
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith [hlowArg])
      _ < 1 / 4 := hexpQuarter
  have hrich := oneNinth_rich_entropy_budget hk words.card keyWords.card
    hwordsPos hkeypos hwordLogSmall hkeyLogSmall
    (2 * (k : ℝ) ^ (-fcB : ℝ)) hp hpHalf
  have hsum := add_lt_add (add_lt_add hlow hhigh) hrich
  have hsum' : Real.exp (-(2 * (k : ℝ) ^ (-fcB : ℝ)) * k / 8) +
      2 * ((words.card * keyWords.card : ℕ) : ℝ) *
        (2 * (k : ℝ) ^ (-fcB : ℝ)) ^ (k / 9) +
      2 * ((words.card * keyWords.card : ℕ) : ℝ) *
        (2 * (k : ℝ) ^ (-fcB : ℝ)) ^ (k / 400) < 1 := by
    norm_num at hsum
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [keyWords] using hlow
  · simpa [keyWords] using hhigh
  · simpa [keyWords] using hrich

theorem exists_ambient_assignment_avoiding_low_and_high_signatures
    (mesh : AdaptiveMesh) {n M Ms D k h₀ : ℕ} (hn : 0 < n)
    {Key : Type*} [Fintype Key] [DecidableEq Key]
    [DecidablePred (fun w : Fin k → FullLabel D (Fin n) mesh.Label =>
      IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms)
        (D := D) (k := k) (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w)]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (lowEvents : Finset (Key → Bool)) (lowBudget : ℝ)
    (wordFamily : Finset (Fin k → FullLabel D (Fin n) mesh.Label))
    (keyWords : Finset (Fin k → Key))
    (ω : FullLabel D (Fin n) mesh.Label → Bool)
    (havoid : ∀ w ∈ wordFamily,
      IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms)
        (D := D) (k := k) (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w →
      ω ∉ shortBad w Ms (1 / 3355443200 : ℝ))
    (hmult : ∀ key ∈ keyWords, ∀ a : Key,
      (Finset.univ.filter fun j : Fin k => key j = a).card ≤ 2)
    (hlow : prob (bernoulliWeight p) lowEvents ≤ lowBudget)
    (hbudget : lowBudget +
      2 * ((wordFamily.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 9) < 1) :
    ∃ ξ : Key → Bool, ξ ∉ lowEvents ∧
      ξ ∉ (((((wordFamily.filter fun w => IsEligibleActualShortWord mesh
          (n := n) (M := M) (Ms := Ms) (D := D) (k := k)
          (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w).product keyWords).image
        (fun wk j => (ω (wk.1 j), wk.2 j))).product Finset.univ).biUnion
        fun sb => SparsePerturbation.targetEvent sb.1 sb.2) := by
  classical
  let highEvents : Finset (Key → Bool) :=
    (((((wordFamily.filter fun w => IsEligibleActualShortWord mesh
        (n := n) (M := M) (Ms := Ms) (D := D) (k := k)
        (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w).product keyWords).image
      (fun wk j => (ω (wk.1 j), wk.2 j))).product Finset.univ).biUnion
      fun sb => SparsePerturbation.targetEvent sb.1 sb.2)
  have hhigh := highLight_wordFamily_keyFamily_union_bound mesh hn
    wordFamily keyWords ω havoid hmult p hp hp1
  exact exists_ambient_assignment_avoiding_low_and_high_events p hp hp1
    lowEvents highEvents lowBudget
    (2 * ((wordFamily.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 9))
    hlow (by simpa [highEvents] using hhigh) hbudget

/-- Signature-specialized three-family common-choice theorem. The high-light
family is restricted to eligible words, while `richWords` is an arbitrary
subfamily satisfying the one-percent balance condition. -/
theorem exists_ambient_assignment_avoiding_low_high_rich_signatures
    (mesh : AdaptiveMesh) {n M Ms D k h₀ : ℕ} (hn : 0 < n)
    {Key : Type*} [Fintype Key] [DecidableEq Key]
    [DecidablePred (fun w : Fin k → FullLabel D (Fin n) mesh.Label =>
      IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms)
        (D := D) (k := k) (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w)]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (lowEvents extraEvents : Finset (Key → Bool))
    (lowBudget highBudget richBudget extraBudget : ℝ)
    (wordFamily : Finset (Fin k → FullLabel D (Fin n) mesh.Label))
    (richWords : Finset (Fin k → FullLabel D (Fin n) mesh.Label))
    (keyWords : Finset (Fin k → Key))
    (ω : FullLabel D (Fin n) mesh.Label → Bool)
    (havoid : ∀ w ∈ wordFamily,
      IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms)
        (D := D) (k := k) (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w →
      ω ∉ shortBad w Ms (1 / 3355443200 : ℝ))
    (hmult : ∀ key ∈ keyWords, ∀ a : Key,
      (Finset.univ.filter fun j : Fin k => key j = a).card ≤ 2)
    (hrich : ∀ w ∈ richWords, ∀ b : Bool,
      k ≤ 100 * (Finset.univ.filter fun j : Fin k => ω (w j) = b).card)
    (hhighBudget : 2 * ((wordFamily.card * keyWords.card : ℕ) : ℝ) *
      p ^ (k / 9) ≤ highBudget)
    (hrichBudget : 2 * ((richWords.card * keyWords.card : ℕ) : ℝ) *
      p ^ (k / 400) ≤ richBudget)
    (hlow : prob (bernoulliWeight p) lowEvents ≤ lowBudget)
    (hextra : prob (bernoulliWeight p) extraEvents ≤ extraBudget)
    (hbudget : lowBudget + highBudget + richBudget + extraBudget < 1) :
    ∃ ξ : Key → Bool, ξ ∉ lowEvents ∧
      ξ ∉ (((((wordFamily.filter fun w => IsEligibleActualShortWord mesh
          (n := n) (M := M) (Ms := Ms) (D := D) (k := k)
          (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w).product keyWords).image
        (fun wk j => (ω (wk.1 j), wk.2 j))).product Finset.univ).biUnion
        fun sb => SparsePerturbation.targetEvent sb.1 sb.2) ∧
      ξ ∉ (((richWords.product keyWords).image
        (fun wk j => (ω (wk.1 j), wk.2 j))).product Finset.univ).biUnion
        (fun sb => SparsePerturbation.targetEvent sb.1 sb.2) ∧
      ξ ∉ extraEvents := by
  classical
  let highEvents : Finset (Key → Bool) :=
    (((((wordFamily.filter fun w => IsEligibleActualShortWord mesh
        (n := n) (M := M) (Ms := Ms) (D := D) (k := k)
        (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w).product keyWords).image
      (fun wk j => (ω (wk.1 j), wk.2 j))).product Finset.univ).biUnion
      fun sb => SparsePerturbation.targetEvent sb.1 sb.2)
  let richEvents : Finset (Key → Bool) :=
    (((richWords.product keyWords).image
      (fun wk j => (ω (wk.1 j), wk.2 j))).product Finset.univ).biUnion
      (fun sb => SparsePerturbation.targetEvent sb.1 sb.2)
  have hhigh := highLight_wordFamily_keyFamily_union_bound mesh hn
    wordFamily keyWords ω havoid hmult p hp hp1
  have hrichProb := rich_wordFamily_signature_union_bound
    richWords keyWords ω hmult hrich p hp hp1
  have hhighBound : prob (bernoulliWeight p) highEvents ≤ highBudget := by
    calc
      _ ≤ 2 * ((wordFamily.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 9) := by
        simpa [highEvents] using hhigh
      _ ≤ highBudget := hhighBudget
  have hrichBound : prob (bernoulliWeight p) richEvents ≤ richBudget := by
    calc
      _ ≤ 2 * ((richWords.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 400) := by
        simpa [richEvents] using hrichProb
      _ ≤ richBudget := hrichBudget
  have hξ := exists_ambient_assignment_avoiding_four_events p hp hp1
    lowEvents highEvents richEvents extraEvents lowBudget highBudget richBudget
    extraBudget hlow hhighBound hrichBound hextra hbudget
  rcases hξ with ⟨ξ, hlowξ, hhighξ, hrichξ, hextraξ⟩
  exact ⟨ξ, hlowξ, by simpa [highEvents] using hhighξ,
    by simpa [richEvents] using hrichξ, hextraξ⟩

end OAI.QuantitativeVanDerWaerden


