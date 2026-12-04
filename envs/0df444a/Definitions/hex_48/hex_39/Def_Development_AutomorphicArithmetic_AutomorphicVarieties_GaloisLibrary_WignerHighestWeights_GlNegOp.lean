-- Prove2me | Definitions.hex_48.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_GlNegOp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_GlNegOp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:33.674904+00:00
-- url     : https://prove2.me/theorems/48395232-fb57-5b65-9f93-f29357de484b
-- title:
--   Gl Neg Op
-- statement:
--   Definitions and structural lemmas for Gl Neg Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/GlNegOp.lean

import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct
namespace UpperTheory.V.AlgRepEndIrreducible.GLNegationOpposite
open Formalism.REAL Formalism.HermitianLatticeCounting.P MulOpposite
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
end UpperTheory.V.AlgRepEndIrreducible.GLNegationOpposite


