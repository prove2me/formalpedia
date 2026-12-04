-- Prove2me | Definitions.hex_4a.hex_e2.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkGLOBAL7Tied4
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_LinkGLOBAL7Tied4
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:26:17.737126+00:00
-- url     : https://prove2.me/theorems/4ae25c3c-270e-5553-864b-34951208186c
-- title:
--   Link GLOBAL7 Tied4
-- statement:
--   Definitions and structural lemmas for Link GLOBAL7 Tied4, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LinkGLOBAL7Tied4.lean

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory
def tCVTies {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Nonempty (Formalism.L2.Forms.ColsTiedSym (Fm.D x i)) ∧ flipTwoThree.adm3 (Fm.D x i)
def ColumnValuationFromTwistCompatibility : Prop :=
  ∀ D : D7, Formalism.L2.Forms.ColsTiedSym D → flipTwoThree.adm3 D → ∀ u : D.what₂.Word, Nonempty (flipTwoThree.ColVal D u)
end Formalism.MainNotions.RT


