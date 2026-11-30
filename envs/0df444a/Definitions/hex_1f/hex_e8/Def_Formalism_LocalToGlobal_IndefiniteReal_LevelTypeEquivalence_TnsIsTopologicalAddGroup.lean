-- Prove2me | Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:07:47.302516+00:00
-- url     : https://prove2.me/theorems/1fe89454-b962-412b-a055-0812ad3d5b26
-- title:
--   Tns Is Topological Add Group
-- statement:
--   Definitions and structural lemmas for Tns Is Topological Add Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/TnsIsTopologicalAddGroup.lean

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
namespace Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem tns_isModuleTopology : IsModuleTopology (AF F) (AF F ⊗[F] E) := by
  first
    | exact ⟨rfl⟩
    | infer_instance
attribute [local instance] tns_isModuleTopology
section Basis
variable {d : ℕ} (b : Module.Basis (Fin d) F E)
def tnsCoord : (AF F ⊗[F] E) ≃ₗ[AF F] (Fin d → AF F) :=
  (Algebra.TensorProduct.basis (AF F) b).equivFun
end Basis
end Formalism.IndefR.Eqv.G5


