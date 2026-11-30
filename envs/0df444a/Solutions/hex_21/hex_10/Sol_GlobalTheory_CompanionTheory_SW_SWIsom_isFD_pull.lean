-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.SWIsom.isFD_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:29:53.706231+00:00
-- url     : https://prove2.me/submissions/fa0145ab-dc3d-46e7-99eb-d3cbeb8e90af

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_e1.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryIsomOfIsometry
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e5.hex_04.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeStableAlmostEverywhere
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_fe.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureTransportStatement
import Definitions.hex_8d.hex_b2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsGramFiberMeasuresStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_c2.hex_98.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresChangeOfFormStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_b1.hex_98.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryActionEulerProductStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SWIsom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.CompanionTheory.SW.SWIsom
theorem _root_.solution (σ : E →ₐ[F] E) {M : ℕ} {J J' : Matrix (Fin M) (Fin M) E}
    (e : HA (AF F) σ J' ≃* HA (AF F) σ J)
    (hrat : ∀ u, HA.mat (AF F) σ J (e u) ∈ HFin (AF F) σ J ↔ HA.mat (AF F) σ J' u ∈ HFin (AF F) σ J')
    {μ : Measure (HA (AF F) σ J)} {μ' : Measure (HA (AF F) σ J')}
    (hq : Measure.QuasiMeasurePreserving e μ' μ) {𝓕 : Set (HA (AF F) σ J)}
    (h𝓕 : IsFDH F E σ M J μ 𝓕) : IsFDH F E σ M J' μ' (e ⁻¹' 𝓕) := by
  have hmem : ∀ (J₀ : Matrix (Fin M) (Fin M) E) (x : HA (AF F) σ J₀),
      HA.mat (AF F) σ J₀ x ∈ HFin (AF F) σ J₀ → (show HR (AF F) σ J₀ from x) ∈ HFinIn (AF F) σ J₀ :=
    fun _ _ h => h
  let up : ∀ J₀ : Matrix (Fin M) (Fin M) E, HFinIn (AF F) σ J₀ → HA (AF F) σ J₀ := fun _ γ => γ.1
  have hup : ∀ (J₀ : Matrix (Fin M) (Fin M) E) (γ : HFinIn (AF F) σ J₀),
      HA.mat (AF F) σ J₀ (up J₀ γ) ∈ HFin (AF F) σ J₀ := fun _ γ => γ.2
  let c : HFinIn (AF F) σ J → HFinIn (AF F) σ J' := fun γ =>
    ⟨e.symm (up J γ), hmem J' _ ((hrat (e.symm (up J γ))).1 (by
      rw [e.apply_symm_apply]
      exact hup J γ))⟩
  have hc : Function.Bijective c := by
    constructor
    · intro γ δ h
      have h' : e.symm (up J γ) = e.symm (up J δ) := congrArg Subtype.val h
      exact Subtype.ext (e.symm.injective h')
    · intro δ
      refine ⟨⟨e (up J' δ), hmem J _ ((hrat (up J' δ)).2 (hup J' δ))⟩, ?_⟩
      apply Subtype.ext
      exact e.symm_apply_apply (up J' δ)
  refine IsFundamentalDomain.preimage_of_equiv h𝓕 hq hc ?_
  intro γ x
  change e (e.symm (up J γ) * x) = up J γ * e x
  rw [map_mul, e.apply_symm_apply]
end GlobalTheory.CompanionTheory.SW.SWIsom
