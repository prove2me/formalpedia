-- Prove2me | solution 1 for GlobalTheory.AdelicU.ModerateGrowth.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:46:51.900989+00:00
-- url     : https://prove2.me/submissions/6e5c0429-9d5e-4c48-b83c-8924ac1eb550

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace GlobalTheory.AdelicU
namespace ModerateGrowth
theorem _root_.solution {X : Type*} [SeminormedAddGroup X] {f f' : GAd σ J → X} (h : ModerateGrowth σ J f)
    (h' : ModerateGrowth σ J f') : ModerateGrowth σ J (f + f') := IsModerate.add (one_le_height σ J) h h'
end ModerateGrowth
end GlobalTheory.AdelicU
