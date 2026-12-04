-- Prove2me | Definitions.hex_a0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaRefinementProof
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaRefinementProof
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:23:39.320966+00:00
-- url     : https://prove2.me/theorems/a09bd601-bea9-5c33-b2e4-50a00d67a5fa
-- title:
--   Coset Indicator Theta Refinement Proof
-- statement:
--   Definitions and structural lemmas for Coset Indicator Theta Refinement Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CosetIndicatorThetaRefinementProof.lean

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.ColNorms
open NumberField IsDedekindDomain Formalism.L2.Ker
end GlobalTheory.ColNorms


