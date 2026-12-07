-- Prove2me | Definitions.hex_43.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWhittakerDiagonalNormStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWhittakerDiagonalNormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:31:38.189912+00:00
-- url     : https://prove2.me/theorems/43ab32d7-ac4e-5567-b831-4451a39dbb6c
-- title:
--   Field Whittaker Diagonal Norm Statement
-- statement:
--   Definitions and structural lemmas for Field Whittaker Diagonal Norm Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldWhittakerDiagonalNormStatement.lean

import Mathlib
import Definitions.hex_c6.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWhittakerDiagonalNorm
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdeleStatement
import Definitions.hex_12.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilActionDiagonalStatement
import Definitions.hex_74.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta


