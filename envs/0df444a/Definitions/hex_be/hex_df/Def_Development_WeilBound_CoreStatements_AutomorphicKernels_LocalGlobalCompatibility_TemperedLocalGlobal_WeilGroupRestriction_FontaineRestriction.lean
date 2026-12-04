-- Prove2me | Definitions.hex_be.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_FontaineRestriction
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_FontaineRestriction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:06:21.546483+00:00
-- url     : https://prove2.me/theorems/bedf2e7d-cd8e-57e2-be6b-536af2c504f4
-- title:
--   Fontaine Restriction
-- statement:
--   Definitions and structural lemmas for Fontaine Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/FontaineRestriction.lean

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict
import Definitions.hex_15.hex_7e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocD
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
namespace PositivityTheory.Pf1.CLGD.K.FontaineRestriction
variable {E E' Ω : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field Ω]
  [Algebra E E'] [Algebra E Ω] [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω]
end PositivityTheory.Pf1.CLGD.K.FontaineRestriction
namespace PositivityTheory.Pf1.CLGD.K
end PositivityTheory.Pf1.CLGD.K


