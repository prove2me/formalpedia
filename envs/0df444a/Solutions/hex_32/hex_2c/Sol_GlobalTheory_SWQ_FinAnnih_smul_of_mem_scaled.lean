-- Prove2me | solution 1 for GlobalTheory.SWQ.FinAnnih.smul_of_mem_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:52:44.000564+00:00
-- url     : https://prove2.me/submissions/00f07d44-7e3c-41d1-9295-d2761eefad2a

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Theorems.hex_5f.hex_d4.Thm_GlobalTheory_SWQ_FinAnnih_natCast_mul_inv
import Theorems.hex_2f.hex_37.Thm_GlobalTheory_SWQ_FinAnnih_mem_scaled
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SWQ.FinAnnih
theorem _root_.solution {N : ℕ} (n : ℕ) (hn : 0 < n) (u : Fin N → Af F) (hu : ∀ l, u l ∈ scaled (F := F) n) :
    ∃ z : Fin N → Af F, (∀ l, z l ∈ Formalism.UG.intAd F) ∧ u = (n : Af F) • z := by
  refine ⟨fun l => algebraMap F (Af F) ((n : F)⁻¹) * u l, fun l => (mem_scaled n _).1 (hu l), ?_⟩
  funext l
  show u l = (n : Af F) * (algebraMap F (Af F) ((n : F)⁻¹) * u l)
  rw [← mul_assoc, natCast_mul_inv n hn, one_mul]
end GlobalTheory.SWQ.FinAnnih
