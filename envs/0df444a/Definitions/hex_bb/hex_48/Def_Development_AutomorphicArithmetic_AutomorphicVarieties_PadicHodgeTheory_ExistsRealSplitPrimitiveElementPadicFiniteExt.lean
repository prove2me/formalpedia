-- Prove2me | Definitions.hex_bb.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsRealSplitPrimitiveElementPadicFiniteExt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsRealSplitPrimitiveElementPadicFiniteExt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:48:51.898829+00:00
-- url     : https://prove2.me/theorems/bb48a4dc-5f1d-5ef0-8523-daba6d0e87f1
-- title:
--   Exists Real Split Primitive Element Padic Finite Ext
-- statement:
--   Definitions and structural lemmas for Exists Real Split Primitive Element Padic Finite Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsRealSplitPrimitiveElementPadicFiniteExt.lean

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_86.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNumberFieldAdjoinEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc NumberField
namespace UpperTheory.V.RealGen
open Polynomial IntermediateField Filter Topology
noncomputable def model (n : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range n, (X - C ((i : ℚ) + 1 / 2))
end UpperTheory.V.RealGen


