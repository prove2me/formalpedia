-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Growth.exists_pos_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:57:45.578246+00:00
-- url     : https://prove2.me/submissions/dbcec664-cc4a-4722-b4c4-1023ce9273e5

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6d.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliable
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_96.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPowerStatement
import Definitions.hex_37.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAllStatement
import Definitions.hex_cb.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_LocalMassSeries_HermitianRankOneLocalVolumeStatement
import Definitions.hex_23.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensitiesProductConverges
import Theorems.hex_12.hex_49.Thm_GlobalTheory_CompanionTheory_SW_Growth_exists_mem_dilSet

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Growth
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  {d M : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.CompanionTheory.SW.Growth
theorem _root_.solution (μ : Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)) (h : μ ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ μ (dilSet b v n) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [← Measure.measure_univ_eq_zero]
  have hs : (Set.univ : Set (Fin 1 → Fin M → Fv F v ⊗[F] E)) ⊆ ⋃ n : ℕ, dilSet b v (n + 1) := by
    intro X _
    obtain ⟨n, hn, hX⟩ := exists_mem_dilSet b v X
    exact Set.mem_iUnion.2 ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩
  exact measure_mono_null hs (measure_iUnion_null fun n => hc (n + 1) n.succ_pos)
end GlobalTheory.CompanionTheory.SW.Growth
