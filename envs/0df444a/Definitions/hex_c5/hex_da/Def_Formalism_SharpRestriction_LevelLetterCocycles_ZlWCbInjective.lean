-- Prove2me | Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T22:52:23.513206+00:00
-- url     : https://prove2.me/theorems/c5da83d2-a538-5e42-afef-02c18d725208
-- title:
--   Zl WCb Injective
-- statement:
--   Definitions and structural lemmas for Zl WCb Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ZlWCbInjective.lean

import Mathlib
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation TensorProduct
variable {l : ℕ} [Fact l.Prime]
theorem zl_LL_injective (LL : FinExt l) : Function.Injective (algebraMap ℤ_[l] ↥LL.1) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l] ↥LL.1, RingHom.coe_comp]
  exact (algebraMap ℚ_[l] ↥LL.1).injective.comp (FaithfulSMul.algebraMap_injective ℤ_[l] ℚ_[l])
instance tfLL (LL : FinExt l) : Module.IsTorsionFree ℤ_[l] ↥LL.1 :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (zl_LL_injective LL)
end Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators


