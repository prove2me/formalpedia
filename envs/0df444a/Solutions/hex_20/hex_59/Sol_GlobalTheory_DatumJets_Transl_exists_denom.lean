-- Prove2me | solution 1 for GlobalTheory.DatumJets.Transl.exists_denom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:07:09.456949+00:00
-- url     : https://prove2.me/submissions/bcacd1e2-72db-4743-84db-b370a801f520

import Mathlib
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeBadPrimesLevelsHypotheses
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelJetsOfTranslateJets
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespond
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumJetsTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.MomT
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recSeam HostTie AnTie badS)
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (StdOver)
noncomputable section
open GlobalTheory GlobalTheory.DatumJets GlobalTheory.DatumJets.Transl
open GlobalTheory.LiftTypePrime GlobalTheory.MomT.PtMoments
theorem solution {E W : Type} [Field E] [NumberField E] [AddCommGroup W] [Module (𝓞 E) W] {p : ℕ} (hp : p.Prime)
    {M M' : Submodule (𝓞 E) W} (hM : M.FG)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal → M ≤ localization₂ P.asIdeal M') :
    ∃ s : ℕ, Nat.Coprime s p ∧ ∀ x ∈ M, (s : 𝓞 E) • x ∈ M' := by
  have key : ∀ x : W, ∃ s : ℕ, Nat.Coprime s p ∧ (x ∈ M → (s : 𝓞 E) • x ∈ M') := fun x => by
    by_cases hx : x ∈ M
    swap
    · exact ⟨1, by simp, fun h => absurd h hx⟩
    by_contra hn
    let I : Ideal (𝓞 E) := M'.comap (LinearMap.toSpanSingleton (𝓞 E) W x)
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).2 hpZ
    have hI : I.comap (algebraMap ℤ (𝓞 E)) ≤ Ideal.span {(p : ℤ)} := fun z hz => by
      rw [Ideal.mem_span_singleton, Int.natCast_dvd]
      by_contra hz'
      refine hn ⟨z.natAbs, ((Nat.Prime.coprime_iff_not_dvd hp).2 hz').symm, fun _ => ?_⟩
      have hz1 : (z : 𝓞 E) • x ∈ M' := hz
      rcases Int.natAbs_eq z with h1 | h1
      · rw [h1, Int.cast_natCast] at hz1; exact hz1
      · rw [h1, Int.cast_neg, Int.cast_natCast, neg_smul, neg_mem_iff] at hz1; exact hz1
    obtain ⟨Q, hQ, hQp, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(p : ℤ)}) I hI
    have hpQ : (p : 𝓞 E) ∈ Q := by
      have : (p : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 E)) := hQc ▸ Ideal.mem_span_singleton_self _
      simpa using this
    have hQ0 : Q ≠ ⊥ := by
      rintro rfl
      exact hp.ne_zero (by simpa using hpQ)
    obtain ⟨c, hc, hcx⟩ : ∃ c : 𝓞 E, c ∉ Q ∧ c • x ∈ M' := h ⟨Q, hQp, hQ0⟩ hpQ hx
    exact hc (hQ hcx)
  choose f hf hfx using key
  obtain ⟨S, rfl⟩ := hM
  refine ⟨∏ x ∈ S, f x, Nat.Coprime.prod_left fun x _ => hf x, fun x hx => ?_⟩
  refine (Submodule.span_le (p := M'.comap (((∏ x ∈ S, f x : ℕ) : 𝓞 E) • LinearMap.id))).2 (fun y hy => ?_) hx
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem f (Finset.mem_coe.1 hy)
  change ((∏ x ∈ S, f x : ℕ) : 𝓞 E) • y ∈ M'
  rw [hc, mul_comm, Nat.cast_mul, mul_smul]
  exact M'.smul_mem _ (hfx y (Submodule.subset_span hy))
