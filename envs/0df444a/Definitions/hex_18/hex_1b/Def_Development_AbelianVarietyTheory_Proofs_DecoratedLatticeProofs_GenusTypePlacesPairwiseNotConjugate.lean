-- Prove2me | Definitions.hex_18.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenusTypePlacesPairwiseNotConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenusTypePlacesPairwiseNotConjugate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:19:14.620734+00:00
-- url     : https://prove2.me/theorems/181b558d-a6a9-5a28-80e1-3078f84eb877
-- title:
--   Genus Type Places Pairwise Not Conjugate
-- statement:
--   Definitions and structural lemmas for Genus Type Places Pairwise Not Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GenusTypePlacesPairwiseNotConjugate.lean

import Mathlib
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Core.Mi
end GlobalTheory.Core.Mi


