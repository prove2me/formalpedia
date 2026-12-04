-- Prove2me | Definitions.hex_2c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinusculeSetEqDoubleCoset
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinusculeSetEqDoubleCoset
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T14:59:41.139156+00:00
-- url     : https://prove2.me/theorems/2ce96660-a1c8-5d39-b1bd-85d636c87ee0
-- title:
--   Minuscule Set Eq Double Coset
-- statement:
--   Definitions and structural lemmas for Minuscule Set Eq Double Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinusculeSetEqDoubleCoset.lean

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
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
open NumberField IsDedekindDomain GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
  GroundTheory.Automorphic.GLnLocal PositivityTheory.JacquetShalikaLocal Matrix
open ValuativeRel (valuation)
open scoped ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.SatakeTyping
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
end Local
section Global
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
end Global
end GlobalTheory.CompanionTheory.SatakeTyping
end


