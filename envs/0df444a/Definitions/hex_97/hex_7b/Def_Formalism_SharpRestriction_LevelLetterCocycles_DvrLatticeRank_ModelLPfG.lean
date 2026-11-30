-- Prove2me | Definitions.hex_97.hex_7b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfG
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfG
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:41:53.885024+00:00
-- url     : https://prove2.me/theorems/977bc5cf-98ba-56df-bb82-afadd4fe8e9a
-- title:
--   Model LPf G
-- statement:
--   Definitions and structural lemmas for Model LPf G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfG.lean

import Definitions.hex_02.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln34.MLG
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {LL V' : Type} [Field LL] [AddCommGroup V'] [Module LL V']
def Bdd (F : ℤ → V') (m₀ : ℤ) : Prop := ∀ i < m₀, F i = 0
end Formalism.MainNotions.N.Ln34.MLG
end


