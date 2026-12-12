-- Prove2me | Definitions.hex_70.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinFourierExpansionSupport
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinFourierExpansionSupport
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:18:06.473618+00:00
-- url     : https://prove2.me/theorems/704f3fdd-eec7-5582-aaac-7b852b810691
-- title:
--   Hilbert Eisenstein Fourier Expansion Support
-- statement:
--   Definitions and structural lemmas for Hilbert Eisenstein Fourier Expansion Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinFourierExpansionSupport.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_5b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumNatCastEq
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_PairFourier_pairPt_ne_zero
import Theorems.hex_1d.hex_38.Thm_GlobalTheory_PairFourier_qClass_eq
import Theorems.hex_0e.hex_ca.Thm_GlobalTheory_PairFourier_tsum_natCast_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open scoped nonZeroDivisors
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion qClass qRel)
open GlobalTheory.PairFourier (pairPt pairCoef qClass_eq tsum_natCast_eq pairPt_ne_zero)
namespace GlobalTheory.HilbFam
end GlobalTheory.HilbFam


