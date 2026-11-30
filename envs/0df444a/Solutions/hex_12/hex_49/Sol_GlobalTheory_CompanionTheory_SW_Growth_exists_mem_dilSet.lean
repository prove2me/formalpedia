-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Growth.exists_mem_dilSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:46:40.034827+00:00
-- url     : https://prove2.me/submissions/c4560a83-dcd2-462a-9f89-956263f47600

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6d.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliable
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_96.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPowerStatement
import Definitions.hex_37.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAllStatement
import Definitions.hex_cb.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_LocalMassSeries_HermitianRankOneLocalVolumeStatement
import Definitions.hex_23.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensitiesProductConverges
import Theorems.hex_e5.hex_17.Thm_GlobalTheory_CompanionTheory_SW_Growth_exists_nat_mul_mem
import Theorems.hex_97.hex_f6.Thm_GlobalTheory_CompanionTheory_SW_Growth_mem_dilSet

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
theorem _root_.solution (X : Fin 1 → Fin M → Fv F v ⊗[F] E) : ∃ n : ℕ, 0 < n ∧ X ∈ dilSet b v n := by
  choose n hn hmem using fun t : Fin 1 × Fin M × Fin d =>
    exists_nat_mul_mem v ((Algebra.TensorProduct.basis (Fv F v) b).repr (X t.1 t.2.1) t.2.2)
  refine ⟨∏ t, n t, Finset.prod_pos fun t _ => hn t, ?_⟩
  rw [mem_dilSet]
  intro p i k
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ (p, i, k))
  rw [hc]
  have h := mul_mem (natCast_mem (v.adicCompletionIntegers F) c) (hmem (p, i, k))
  have e : ((n (p, i, k) * c : ℕ) : Fv F v) * (Algebra.TensorProduct.basis (Fv F v) b).repr (X p i) k =
      (c : Fv F v) * ((n (p, i, k) : Fv F v) * (Algebra.TensorProduct.basis (Fv F v) b).repr (X p i) k) := by
    push_cast; ring
  rw [e]; exact h
end GlobalTheory.CompanionTheory.SW.Growth
