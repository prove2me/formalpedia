-- Prove2me | Definitions.hex_20.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_CsdSat
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_CsdSat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T13:15:18.749833+00:00
-- url     : https://prove2.me/theorems/2080022b-0eaf-525d-8330-c40695f0030b
-- title:
--   Csd Sat
-- statement:
--   Definitions and structural lemmas for Csd Sat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL1SpectralBounds/CsdSat.lean

import Definitions.hex_80.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_CuspOrTwoAlt
import Definitions.hex_62.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SatakeParametersComplexConjugate
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjOpInvolutive
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_45.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MultiplicityOneRigidity_GelfandKazhdanDualOfRigidity
import Definitions.hex_45.hex_69.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_JacquetShalikaRigidity
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F UpperTheory.V.Z.Tf.GOne


