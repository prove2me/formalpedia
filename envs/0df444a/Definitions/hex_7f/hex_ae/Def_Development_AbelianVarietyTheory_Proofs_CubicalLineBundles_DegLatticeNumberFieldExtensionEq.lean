-- Prove2me | Definitions.hex_7f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegLatticeNumberFieldExtensionEq
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegLatticeNumberFieldExtensionEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:52:25.820083+00:00
-- url     : https://prove2.me/theorems/7fae6110-0c35-52e2-b7f2-c1db32780774
-- title:
--   Deg Lattice Number Field Extension Eq
-- statement:
--   Definitions and structural lemmas for Deg Lattice Number Field Extension Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/DegLatticeNumberFieldExtensionEq.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_ef.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthLocalizedModuleEqZeroOfNotAnnihilatorLe
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
namespace GlobalTheory.LatticeExtension
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  {V V' : Type} [AddCommGroup V] [Module (𝓞 K) V] [AddCommGroup V'] [Module (𝓞 K) V']
  [Module (𝓞 K') V'] [IsScalarTower (𝓞 K) (𝓞 K') V'] (φ : V →ₗ[𝓞 K] V')
variable [Module K V] [IsScalarTower (𝓞 K) K V] [Module K' V'] [IsScalarTower (𝓞 K') K' V']
end GlobalTheory.LatticeExtension


