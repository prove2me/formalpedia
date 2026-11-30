-- Prove2me | Definitions.hex_71.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameComponentLocalFrame
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameComponentLocalFrame
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:45:00.832295+00:00
-- url     : https://prove2.me/theorems/711ea3e3-ce5e-5a5f-be8a-103c7c4b397a
-- title:
--   Adelic Lattice Frame Component Local Frame
-- statement:
--   Definitions and structural lemmas for Adelic Lattice Frame Component Local Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeFrameComponentLocalFrame.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.St.G.FrLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end GlobalTheory.St.G.FrLoc


