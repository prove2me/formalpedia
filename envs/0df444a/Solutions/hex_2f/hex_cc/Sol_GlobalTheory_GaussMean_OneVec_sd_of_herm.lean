-- Prove2me | solution 1 for GlobalTheory.GaussMean.OneVec.sd_of_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:25:02.752841+00:00
-- url     : https://prove2.me/submissions/c3afd78a-9442-4bab-99e6-bedd5029bdee

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Theorems.hex_9c.hex_68.Thm_GlobalTheory_GaussMean_OneVec_selfDual_map
import Theorems.hex_7c.hex_7e.Thm_GlobalTheory_GaussMean_OneVec_pair_hermOne
import Theorems.hex_86.hex_1c.Thm_GlobalTheory_GaussMean_OneVec_hermGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.OneVec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R]
  [BorelSpace R]
namespace GlobalTheory.GaussMean.OneVec
theorem _root_.solution (h : IsCMExt F E σ) {ψ : R → ℂ} {ν : Measure (HermR R σ 1)} (hν : SdHerm F E σ R ψ 1 ν) :
    SelfDual (ν.map (hermOne R h).symm) (fun s t => ψ (s * t)) := by
  have := hermGroup σ R 1
  have : BorelSpace (HermR R σ 1) := ⟨rfl⟩
  refine selfDual_map (hermOne R h).symm ?_ hν
  intro S T
  obtain ⟨s, rfl⟩ := EquivLike.surjective (hermOne R h) S
  obtain ⟨t, rfl⟩ := EquivLike.surjective (hermOne R h) T
  show ψ ((hermOne R h).symm (hermOne R h s) * (hermOne R h).symm (hermOne R h t)) =
    ψ (pairHerm R σ 1 (hermOne R h s) (hermOne R h t))
  rw [ContinuousAddEquiv.symm_apply_apply, ContinuousAddEquiv.symm_apply_apply, pair_hermOne R h]
end GlobalTheory.GaussMean.OneVec
