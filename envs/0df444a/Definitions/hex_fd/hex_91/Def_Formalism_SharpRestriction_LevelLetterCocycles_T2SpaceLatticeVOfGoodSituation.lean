-- Prove2me | Definitions.hex_fd.hex_91.Def_Formalism_SharpRestriction_LevelLetterCocycles_T2SpaceLatticeVOfGoodSituation
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_T2SpaceLatticeVOfGoodSituation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:42:41.40851+00:00
-- url     : https://prove2.me/theorems/fd914b32-0187-5099-af34-34aca9a3f472
-- title:
--   T2 Space Lattice VOf Good Situation
-- statement:
--   Definitions and structural lemmas for T2 Space Lattice VOf Good Situation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/T2SpaceLatticeVOfGoodSituation.lean

import Mathlib
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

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
def PGen (S : Sit) : Set S.G :=
  {g | S.W.resΓ g ∈ Subgroup.closure (insert S.W.gamK (S.W.DelF : Set S.W.Gam))}
variable {l : ℕ} [Fact l.Prime]
instance contMulLL (LL : FinExt l) : ContinuousMul ↥LL.1 :=
  ⟨continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd))⟩
instance contAddLL (LL : FinExt l) : ContinuousAdd ↥LL.1 :=
  ⟨continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd))⟩
end Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators


