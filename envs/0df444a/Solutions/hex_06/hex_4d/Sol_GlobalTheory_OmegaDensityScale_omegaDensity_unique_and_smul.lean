-- Prove2me | solution 1 for GlobalTheory.OmegaDensityScale.omegaDensity_unique_and_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:33:11.578133+00:00
-- url     : https://prove2.me/submissions/5b3df0bd-7908-42aa-958a-76aa30869b1f

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaLebUnique
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDensityUpqUniqueAndSmul
import Theorems.hex_2f.hex_69.Thm_GlobalTheory_OmegaDensityScale_omegaDensity_unique
import Theorems.hex_11.hex_43.Thm_GlobalTheory_OmegaDensityScale_omegaDensity_smul
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_df.hex_e3.Thm_GlobalTheory_CompactDualUnique_omegaDensity_smul
import Theorems.hex_32.hex_0e.Thm_GlobalTheory_CompactDualUnique_omegaDensity_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology Matrix
open GlobalTheory GlobalTheory.OmegaDensityScale
namespace GlobalTheory.OmegaDensityScale
theorem _root_.solution : ∀ (P Q : ℕ) (μ : Measure (UpqT P Q)) (c : ENNReal),
    OmegaDensity μ c → (∀ c', OmegaDensity μ c' → c' = c) ∧
      ∀ a : NNReal, OmegaDensity ((a : ENNReal) • μ) (a * c) :=
  fun _ _ _ _ h => ⟨fun _ h' => omegaDensity_unique h h', fun a => omegaDensity_smul h a⟩
end GlobalTheory.OmegaDensityScale
