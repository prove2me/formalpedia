-- Prove2me | Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
-- name    : Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:29:51.280967+00:00
-- url     : https://prove2.me/theorems/46f5982a-5cc3-55f4-b67c-b9b49b8c5394
-- title:
--   With Sm Of With Ch
-- statement:
--   Definitions and structural lemmas for With Sm Of With Ch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/WithSmOfWithCh.lean

import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_fa.hex_c9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DGamMink
import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Pk
open Formalism.BasicNotions
def LLKerE {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), AlgebraicJets.LLKer (Fm.D x i) (Fm.ex x hx i).tw
abbrev WithCh (𝒞 : FamClass) : FamClass :=
  fun Fm => 𝒞 Fm ∧ DGamDvdF Fm ∧ LLKerE Fm ∧ TameDistinctF Fm ∧ (∀ PL, DIV.Align.FanGal Fm PL) ∧ BoxesF Fm ∧ QDRowsF Fm ∧ Fm.CYL ≤ 9
abbrev WithCh0 (𝒞 : FamClass) : FamClass := fun Fm => 𝒞 Fm ∧ LLKerE Fm ∧ (∀ PL, DIV.Align.FanGal Fm PL)
end Formalism.MainNotions.Pk
end


