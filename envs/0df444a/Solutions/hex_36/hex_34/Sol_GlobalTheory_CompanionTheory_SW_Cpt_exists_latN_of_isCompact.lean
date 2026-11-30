-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Cpt.exists_latN_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:51:20.368843+00:00
-- url     : https://prove2.me/submissions/b5be15cf-207e-4a80-ad7e-ddf99c6ef525

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_8e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSets
import Theorems.hex_0c.hex_47.Thm_GlobalTheory_CompanionTheory_SW_Cpt_isOpen_latN
import Theorems.hex_5b.hex_61.Thm_GlobalTheory_CompanionTheory_SW_Cpt_latN_mono
import Theorems.hex_01.hex_a1.Thm_GlobalTheory_CompanionTheory_SW_Cpt_exists_mem_latN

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Cpt
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Cpt
theorem _root_.solution {L : Set (Af F)} (hL : IsCompact L) :
    ∃ N : ℕ, 0 < N ∧ L ⊆ latN F N := by
  obtain ⟨⟨N, hN⟩, h⟩ := hL.elim_directed_cover (fun N : {N : ℕ // 0 < N} => latN F N.1)
    (fun N => isOpen_latN F N.1)
    (fun y _ => by
      obtain ⟨N, hN, hy⟩ := exists_mem_latN F y
      exact Set.mem_iUnion.mpr ⟨⟨N, hN⟩, hy⟩)
    (fun N N' => ⟨⟨N.1 * N'.1, Nat.mul_pos N.2 N'.2⟩, latN_mono F (Dvd.intro _ rfl),
      latN_mono F (Dvd.intro_left _ rfl)⟩)
  exact ⟨N, hN, h⟩
end GlobalTheory.CompanionTheory.SW.Cpt
