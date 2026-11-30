-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.FactS.preimage_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:07:53.735077+00:00
-- url     : https://prove2.me/submissions/82304f59-3c31-41fe-a5ac-fcee76849768

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_cb.hex_bd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ProperActionOrbitMeasureStatement
import Definitions.hex_a0.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupProjectionsStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_df.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresInvariantStatement
import Definitions.hex_2f.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSetsStatement
import Definitions.hex_f5.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramMatrixLocalGlobalStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
import Definitions.hex_f3.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilOrbitalMeasure
import Theorems.hex_9e.hex_fd.Thm_GlobalTheory_CompanionTheory_SW_FactS_lat_natMul
import Theorems.hex_02.hex_97.Thm_GlobalTheory_CompanionTheory_SW_FactS_exists_scale
import Theorems.hex_e1.hex_c7.Thm_GlobalTheory_T_adelic_tuple_compact_sets
import Theorems.hex_0c.hex_d8.Thm_GlobalTheory_T_adelic_tuple_projections


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.FactS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.FactS
theorem _root_.solution (σ : E →ₐ[F] E) (hσ : IsCMExt F E σ) {d : ℕ} (b : Module.Basis (Fin d) F E)
    {n M : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (I : Measure (Fin n → Fin M → AF F ⊗[F] E))
    [IsLocallyFiniteMeasure I]
    (K : Set ((Fin n → Fin M → Ainf F ⊗[F] E) × ∀ v : S, Fin n → Fin M → Fv F v.1 ⊗[F] E))
    (hK : IsCompact K) : I (pr S ⁻¹' K ∩ intOff b S) < ⊤ := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, hsz⟩ := GlobalTheory.T.adelic_tuple_projections F E σ hσ d b n M
  have hK₀ : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hKv : ∀ v : S, IsCompact ((fun x => x.2 v) '' K) := fun v =>
    hK.image ((continuous_apply v).comp continuous_snd)
  obtain ⟨r, hr⟩ := (hK₀.image hsz).bddAbove
  choose N hN hNK using fun v : S => exists_scale σ hσ b n M v.1 _ (hKv v)
  have hL : 0 < ∏ v : S, N v := Finset.prod_pos fun v _ => hN v
  have hcpt := (GlobalTheory.T.adelic_tuple_compact_sets F E σ hσ d b n M).1 (∏ v : S, N v) r hL
  refine lt_of_le_of_lt (measure_mono ?_) hcpt.measure_lt_top
  rintro X ⟨hXK, hXo⟩
  refine ⟨fun v => ?_, hr ⟨_, ⟨_, hXK, rfl⟩, rfl⟩⟩
  by_cases hv : v ∈ S
  · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ (⟨v, hv⟩ : S))
    have h := lat_natMul b v _ (hNK ⟨v, hv⟩ _ ⟨_, hXK, rfl⟩) q
    have e : (fun a i => ((∏ w : S, N w : ℕ) : Fv F v ⊗[F] E) * projV v (projFin X) a i) =
        fun a i => (q : Fv F v ⊗[F] E) *
          ((N ⟨v, hv⟩ : Fv F v ⊗[F] E) * projV v (projFin X) a i) := by
      funext a i
      rw [hq, Nat.cast_mul, ← mul_assoc, mul_comm (N ⟨v, hv⟩ : Fv F v ⊗[F] E)]
    rw [e]
    exact h
  · exact lat_natMul b v _ (hXo v hv) _
end GlobalTheory.CompanionTheory.SW.FactS
