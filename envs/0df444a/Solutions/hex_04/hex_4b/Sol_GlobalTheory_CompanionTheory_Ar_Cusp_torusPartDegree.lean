-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.torusPartDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:33.522957+00:00
-- url     : https://prove2.me/submissions/7b88a364-31c3-4ed5-936f-c3e69f20c0a1

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_51.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_mem_oSpan_iff
import Theorems.hex_2f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_exists_psi
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_eigSp_comp
import Theorems.hex_d2.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_eigComp_comp
import Theorems.hex_76.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_genIndex_tor
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_86.hex_29.Thm_GlobalTheory_T_eigen_lattices_different_statement_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.Ar.Cusp
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements TorPart
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution : ∀ (E L Ψ : Type) [Field E] [NumberField E] [Field L] [NumberField L] [Fintype Ψ] (V : Type) [AddCommGroup V] [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V) (r : ℕ) (v : Fin r → V), 2 * Fintype.card Ψ = Module.finrank ℚ E → IsOFamily A.ρ A.I v → ∀ s, logIdx (A.tor s) (fun a => eigComp A.ρ (A.σ s) (v a)) / Module.finrank ℚ L = -(r * Real.log (|(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ)))) + Real.log (((oSpan A.ρ v).relIndex A.I : ℕ) : ℝ) / Module.finrank ℚ E := by
  intro E L Ψ _ _ _ _ _ V _ _ _ _ A r v hΨ hv s
  classical

  have hres : Function.Bijective (fun t : E →+* L => t.comp (algebraMap (𝓞 E) E)) := by
    refine ⟨fun a b h => IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) h, fun g => ?_⟩
    obtain ⟨q, rfl⟩ := A.σ_bij.2 g
    exact ⟨IsFractionRing.lift (A.σ_inj q), RingHom.ext fun x => IsFractionRing.lift_algebraMap (A.σ_inj q) x⟩
  have hfin1 : Finite (𝓞 E →+* L) := Finite.of_surjective A.σ A.σ_bij.2
  have hfin2 : Finite (E →+* L) := Finite.of_injective _ hres.1
  letI : Fintype (E →+* L) := Fintype.ofFinite _
  have hcard : Fintype.card (E →+* L) = Module.finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective _ hres),
      ← Nat.card_congr (Equiv.ofBijective _ A.σ_bij), ← hΨ, Nat.card_eq_fintype_card,
      Fintype.card_sum]
    ring
  obtain ⟨t, ht⟩ := hres.2 (A.σ s)
  change t.comp (algebraMap (𝓞 E) E) = A.σ s at ht
  have hsur : ∀ σ' : 𝓞 E →+* L, ∃ u : E →+* L, u.comp (algebraMap (𝓞 E) E) = σ' := hres.2
  have hcomp : (fun a => eigComp A.ρ (A.σ s) (v a)) = fun a => HT.eigProj A.ρ t (v a) := by
    funext a
    rw [← ht, eigComp_comp hcard hsur]
  have htor : A.tor s = Submodule.span (𝓞 L) (A.I : Set V) ⊓ (HT.eigSp A.ρ t).restrictScalars (𝓞 L) := by
    rw [LinPt.tor, ← ht, eigSp_comp]
  have hnL : (Module.finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hnE : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hd : |(discr E : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast discr_ne_zero E)
  have hdp : 0 < |(discr E : ℝ)| := lt_of_le_of_ne (abs_nonneg _) hd.symm
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hI0 : A.I = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := exists_psi hcard A.ρ hv hy
      rw [Subsingleton.elim x 0, map_zero]
      exact AddSubgroup.zero_mem _
    have hO : oSpan A.ρ v = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨c, rfl⟩ := (mem_oSpan_iff A.ρ v y).1 hy
      simp
    have hF : A.tor s = ⊥ := by
      rw [htor, hI0, eq_bot_iff]
      rintro y ⟨hy, -⟩
      simpa using hy
    simp [logIdx, hF, hO, hI0]
  · have hg := genIndex_tor GlobalTheory.T.eigen_lattices_different_statement_holds hcard A.ρ hr hv A.I_stable A.I_basis t
    have hi : (((oSpan A.ρ v).relIndex A.I : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hv.2.2
    have hip : 0 < (((oSpan A.ρ v).relIndex A.I : ℕ) : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) hi.symm
    have hbase : 0 < (((oSpan A.ρ v).relIndex A.I : ℕ) : ℝ) / |(discr E : ℝ)| ^ r :=
      div_pos hip (pow_pos hdp r)
    have key : ∀ p q : ℕ, (p : ℝ) / q = ((((oSpan A.ρ v).relIndex A.I : ℕ) : ℝ) / |(discr E : ℝ)| ^ r) ^
        ((Module.finrank ℚ L : ℝ) / Module.finrank ℚ E) →
        (Real.log p - Real.log q) / Module.finrank ℚ L =
          -(r * Real.log (|(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ)))) +
            Real.log (((oSpan A.ρ v).relIndex A.I : ℕ) : ℝ) / Module.finrank ℚ E := by
      intro p q h
      have hR := Real.rpow_pos_of_pos hbase ((Module.finrank ℚ L : ℝ) / Module.finrank ℚ E)
      rw [← h] at hR
      have hp : (p : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hR
        exact lt_irrefl _ hR
      have hq : (q : ℝ) ≠ 0 := by
        intro h0
        rw [h0, div_zero] at hR
        exact lt_irrefl _ hR
      have hlog := congrArg Real.log h
      rw [Real.log_div hp hq, Real.log_rpow hbase, Real.log_div hi (pow_ne_zero _ hd), Real.log_pow] at hlog
      rw [Real.log_rpow hdp, hlog]
      field_simp
      ring
    rw [hcomp, htor, logIdx]
    exact key _ _ hg
end GlobalTheory.CompanionTheory.Ar.Cusp
