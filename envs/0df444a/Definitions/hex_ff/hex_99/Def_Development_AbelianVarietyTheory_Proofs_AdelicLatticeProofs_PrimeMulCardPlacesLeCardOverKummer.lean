-- Prove2me | Definitions.hex_ff.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PrimeMulCardPlacesLeCardOverKummer
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PrimeMulCardPlacesLeCardOverKummer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:33.236807+00:00
-- url     : https://prove2.me/theorems/ff996d6b-4c26-47ec-af45-a9d6e833a352
-- title:
--   Prime Mul Card Places Le Card Over Kummer
-- statement:
--   Definitions and structural lemmas for Prime Mul Card Places Le Card Over Kummer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PrimeMulCardPlacesLeCardOverKummer.lean

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_KummerGalois
import Definitions.hex_d8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TwoPlacesOfEmbeddings
import Definitions.hex_0e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NcardPlacesOverEqOfPrimeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
namespace GlobalTheory.CNorm
end GlobalTheory.CNorm


