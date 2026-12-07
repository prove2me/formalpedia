-- Prove2me | Definitions.hex_53.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalUnitaryRepresentationExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalUnitaryRepresentationExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:44.853933+00:00
-- url     : https://prove2.me/theorems/532d6c82-1b0e-55cd-8dc7-17a602acb9b3
-- title:
--   Matched Local Unitary Representation Exists Statement
-- statement:
--   Definitions and structural lemmas for Matched Local Unitary Representation Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedLocalUnitaryRepresentationExistsStatement.lean

import Mathlib
import Definitions.hex_86.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalUnitaryRepresentationExists
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine


