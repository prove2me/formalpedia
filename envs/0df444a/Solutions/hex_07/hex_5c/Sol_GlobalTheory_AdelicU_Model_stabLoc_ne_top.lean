-- Prove2me | solution 1 for GlobalTheory.AdelicU.Model.stabLoc_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:47:15.473343+00:00
-- url     : https://prove2.me/submissions/3dee733d-707a-4452-8b49-54fbd7a78576

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSelfDualAtScaled
import Theorems.hex_41.hex_f9.Thm_GlobalTheory_AdelicU_Model_tor_mem_stabLoc
import Theorems.hex_19.hex_ee.Thm_GlobalTheory_AdelicU_Model_exists_one_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Model
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
namespace GlobalTheory.AdelicU.Model
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : stabLoc σ (hyp E) (stdLattice E 2) v ≠ ⊤ := fun h => by
  obtain ⟨a, ha⟩ := exists_one_lt v
  have := (tor_mem_stabLoc σ a).1 (h ▸ Subgroup.mem_top _)
  exact ha.ne' (congrArg NNReal.toReal this)
end GlobalTheory.AdelicU.Model
