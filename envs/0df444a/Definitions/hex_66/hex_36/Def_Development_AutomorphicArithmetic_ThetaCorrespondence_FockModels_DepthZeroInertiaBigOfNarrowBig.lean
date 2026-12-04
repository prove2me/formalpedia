-- Prove2me | Definitions.hex_66.hex_36.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_DepthZeroInertiaBigOfNarrowBig
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_DepthZeroInertiaBigOfNarrowBig
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:44:28.026349+00:00
-- url     : https://prove2.me/theorems/663638a0-f6a5-548a-b249-685b3b378f2b
-- title:
--   Depth Zero Inertia Big Of Narrow Big
-- statement:
--   Definitions and structural lemmas for Depth Zero Inertia Big Of Narrow Big, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/DepthZeroInertiaBigOfNarrowBig.lean

import Mathlib
import Definitions.hex_e1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroInertiaOfLanglands
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq GlobalTheory.SmGL Formalism.L2.NT
open DiscreteGroups.sglob.DzType
namespace UpperTheory.Lit.Dz
open GlobalTheory.DepthZeroBridge
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end UpperTheory.Lit.Dz


