-- Prove2me | Definitions.hex_94.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigAEigenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigAEigenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:43:05.750332+00:00
-- url     : https://prove2.me/theorems/943de6a6-a8c9-5404-a85f-7a103593516a
-- title:
--   Seesaw Identity Config AEigen Statement
-- statement:
--   Definitions and structural lemmas for Seesaw Identity Config AEigen Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigAEigenStatement.lean

import Mathlib
import Definitions.hex_4a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigAEigen
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


