-- Prove2me | Definitions.hex_f5.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IntegralUnipFundamentalDomainCompLatticePreservi
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IntegralUnipFundamentalDomainCompLatticePreservi
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:06.65381+00:00
-- url     : https://prove2.me/theorems/f5b38420-998d-5dc9-95cf-3ea98095b974
-- title:
--   Integral Unip Fundamental Domain Comp Lattice Preservi
-- statement:
--   Definitions and structural lemmas for Integral Unip Fundamental Domain Comp Lattice Preservi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IntegralUnipFundamentalDomainCompLatticePreservi.lean

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing


