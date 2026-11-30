-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.T_le_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:40:57.145051+00:00
-- url     : https://prove2.me/submissions/b3a52ce5-2bd7-4e53-8bfb-55ac8fbbda79

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_c1.hex_ac.Thm_GlobalTheory_SmGL_iwahori_le_KO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution : (glData k n).T ≤ KO k (Fin n) := by
  rintro _ ⟨t, ht, rfl⟩
  exact iwahori_le_KO k _ (diagT_mem_iwahori ht)
end UpperTheory.V.Hi.GlAx
