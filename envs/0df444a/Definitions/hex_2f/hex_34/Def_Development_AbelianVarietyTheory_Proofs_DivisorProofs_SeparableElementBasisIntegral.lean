-- Prove2me | Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableElementBasisIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableElementBasisIntegral
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:55:07.850621+00:00
-- url     : https://prove2.me/theorems/2f34abc1-3b3f-5e40-994a-72d9164f631f
-- title:
--   Separable Element Basis Integral
-- statement:
--   Definitions and structural lemmas for Separable Element Basis Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparableElementBasisIntegral.lean

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_4e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMulEqZeroImp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
namespace GlobalTheory.TwLat.GramUnit
end GlobalTheory.TwLat.GramUnit


