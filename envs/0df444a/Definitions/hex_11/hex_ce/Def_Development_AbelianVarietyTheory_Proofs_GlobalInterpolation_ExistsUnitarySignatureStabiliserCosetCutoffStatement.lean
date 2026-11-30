-- Prove2me | Definitions.hex_11.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitarySignatureStabiliserCosetCutoffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitarySignatureStabiliserCosetCutoffStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:03:58.14008+00:00
-- url     : https://prove2.me/theorems/11ce3790-76b1-53b7-993f-9b99e821da40
-- title:
--   Exists Unitary Signature Stabiliser Coset Cutoff Statement
-- statement:
--   Definitions and structural lemmas for Exists Unitary Signature Stabiliser Coset Cutoff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUnitarySignatureStabiliserCosetCutoffStatement.lean

import Mathlib
import Definitions.hex_79.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitarySignatureStabiliserCosetCutoff
import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal TensorProduct


