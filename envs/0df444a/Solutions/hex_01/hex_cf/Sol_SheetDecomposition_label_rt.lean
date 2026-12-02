-- Prove2me | solution 1 for SheetDecomposition.label_rt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:25:38.854232+00:00
-- url     : https://prove2.me/submissions/4de16a5c-edd2-4f73-9a96-66d4cdacd747

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_a8.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugateUniversalFamily
import Definitions.hex_37.hex_80.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolRed
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
  GlobalTheory.CompanionTheory.Ar.Cusp.ConjFam
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace SheetDecomposition
theorem _root_.solution {H : Host E} {l : Level H} (c : Coeff l) (τ τ' : CMType H) :
    labelEmb c (.inr τ) H.rt = labelEmb c (.inr τ') H.rt := by
  refine Subtype.ext ?_
  show τ.1 ((H.bar H.rt : 𝓞 E) : E) = τ'.1 ((H.bar H.rt : 𝓞 E) : E)
  rw [H.bar_eq, IsCMField.complexEmbedding_complexConj, IsCMField.complexEmbedding_complexConj, τ.2, τ'.2]
end SheetDecomposition
