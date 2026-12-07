-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.evalMod_sigma_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:49:26.24699+00:00
-- url     : https://prove2.me/submissions/8c007444-38b0-474f-90f2-bbd7881577c6

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_e0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUnique
import Theorems.hex_8f.hex_af.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_exists_near_ideal
import Theorems.hex_89.hex_82.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_finiteRing_sq_sub_mul_sq_eq_of_card
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
namespace GlobalTheory.CompanionTheory.LTPer
theorem _root_.solution : ∀ {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B} {R : Type} [CommRing R], PerEnv S F ϖ →
    ∀ (h : R →+* B), (∀ c, h c ∈ S) → ∀ (π : R), h π = ϖ → ∀ (q : ℕ), 2 ≤ q → (∃ s ∈ S, (q : B) = ϖ * s) →
    ∀ (φ : PowerSeries R), PowerSeries.constantCoeff φ = 0 →
      PowerSeries.subst φ (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) = PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) φ →
    ∀ (σ : B →+* B), (∀ s ∈ S, σ s ∈ S) → (∀ k, ∀ x ∈ F k, σ x ∈ F k) → σ ϖ = ϖ →
    ∀ (v : ℕ → B), (∀ n, v n ∈ S) → (∀ n, v (n + 1) ^ q = v n) →
      (∃ M : ℕ, 0 < M ∧ Near S ϖ (F 1) 1 (v 0 ^ M)) →
    ∀ Q ∈ S, (∀ n, ∃ a ∈ S, Q - ltIter ϖ q n (v n) = ϖ ^ (n + 1) * a) →
      (∀ n, EvalMod S F ϖ h φ (v n) (σ (v n)) 1) → ∀ m, EvalMod S F ϖ h φ Q (σ Q) m := by
  intro B _ S F ϖ R _ env h hS π hπ q hq2 hqs φ h0 hc σ hσS _ hσϖ v hvS hv hM Q hQS hQ hE m k
  obtain ⟨s, hsS, hs⟩ := hqs
  obtain ⟨M, _, s0, hs0, hf0⟩ := hM
  obtain ⟨I, hI⟩ := GlobalTheory.CompanionTheory.LTPer.QGal.exists_near_ideal (S := S) env.mem (F k) m
  obtain ⟨h', hh⟩ : ∃ h' : R →+* S, ∀ c, (h' c : B) = h c := ⟨h.codRestrict S hS, fun _ => rfl⟩
  letI : Algebra R (S ⧸ I) := ((Ideal.Quotient.mk I).comp h').toAlgebra
  exact GlobalTheory.CompanionTheory.LTPer.QGal.finiteRing_sq_sub_mul_sq_eq_of_card env k m (Ideal.Quotient.mk I)
    (fun x => Ideal.Quotient.eq_zero_iff_mem.trans (hI x)) h h' hh (fun _ => rfl) π hπ q hq2 s hsS hs φ h0 hc
    σ hσS hσϖ v hvS hv M s0 hs0 hf0 Q hQS hQ hE
end GlobalTheory.CompanionTheory.LTPer
