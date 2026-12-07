-- Prove2me | Definitions.hex_2a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactStabDbl
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactStabDbl
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:20:56.464489+00:00
-- url     : https://prove2.me/theorems/2a8de8ab-725e-5db8-82c7-14b3e7b5e696
-- title:
--   Is Compact Stab Dbl
-- statement:
--   Definitions and structural lemmas for Is Compact Stab Dbl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactStabDbl.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOfIsStabSkew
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
open GlobalTheory.Doubling
namespace GlobalTheory.DblStabSkewCpt
end GlobalTheory.DblStabSkewCpt


