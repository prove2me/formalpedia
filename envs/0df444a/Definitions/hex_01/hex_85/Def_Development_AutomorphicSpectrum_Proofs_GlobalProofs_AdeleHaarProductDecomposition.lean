-- Prove2me | Definitions.hex_01.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdeleHaarProductDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdeleHaarProductDecomposition
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:20:49.527963+00:00
-- url     : https://prove2.me/theorems/018596b1-066b-575c-a781-5aeb8fa6f302
-- title:
--   Adele Haar Product Decomposition
-- statement:
--   Definitions and structural lemmas for Adele Haar Product Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdeleHaarProductDecomposition.lean

import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂.OneV.ProdM
def splitVec (F : Type) [Field F] [NumberField F] (ι : Type) :
    (ι → AF F) ≃ₜ+ (ι → Ainf F) × (ι → Af F) where
  toFun y := (fun i => (y i).1, fun i => (y i).2)
  invFun p := fun i => (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun i => continuous_fst.comp (continuous_apply i)
    · exact continuous_pi fun i => continuous_snd.comp (continuous_apply i)
  continuous_invFun := by
    refine continuous_pi fun i => Continuous.prodMk ?_ ?_
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd
end GlobalTheory.CompanionTheory.Hypotheses₂.OneV.ProdM


