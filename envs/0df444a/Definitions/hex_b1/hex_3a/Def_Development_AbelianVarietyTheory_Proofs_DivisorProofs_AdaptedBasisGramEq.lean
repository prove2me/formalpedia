-- Prove2me | Definitions.hex_b1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisGramEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisGramEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:26:54.993242+00:00
-- url     : https://prove2.me/theorems/b13a6432-0667-54d1-ab8c-b35e1f465952
-- title:
--   Adapted Basis Gram Eq
-- statement:
--   Definitions and structural lemmas for Adapted Basis Gram Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasisGramEq.lean

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
namespace GlobalTheory.QhtUnip
end GlobalTheory.QhtUnip


