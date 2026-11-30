-- Prove2me | Definitions.hex_80.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorPullbackEqMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorPullbackEqMap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:11:50.73844+00:00
-- url     : https://prove2.me/theorems/806dff0c-2ef9-5227-b6e8-83da1e98f96a
-- title:
--   Ker Affine Hilbert Tensor Pullback Eq Map
-- statement:
--   Definitions and structural lemmas for Ker Affine Hilbert Tensor Pullback Eq Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerAffineHilbertTensorPullbackEqMap.lean

import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
import Definitions.hex_35.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionTensorPullbackRingHomBijectiveStatement
import Definitions.hex_3c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafComapIdealAffineOpenOfIsAffineStatement
import Definitions.hex_fb.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertIdealSheafOfQuotientIdealTopStatement
import Definitions.hex_ef.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertBaseChangeAppLECompSpecTensorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
namespace GlobalTheory.HilbAff
end GlobalTheory.HilbAff


