-- Prove2me | Definitions.hex_d0.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUnique
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T00:23:07.374274+00:00
-- url     : https://prove2.me/theorems/d0434ff5-2bd9-5496-8f89-a58fd064c4e4
-- title:
--   Eigen Intertwiner Skew Plane Unique
-- statement:
--   Definitions and structural lemmas for Eigen Intertwiner Skew Plane Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerSkewPlaneUnique.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_0b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneStatement
import Definitions.hex_23.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerLocalFactorStatement
import Definitions.hex_17.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDualStatement
import Definitions.hex_6d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerArchimedeanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK


