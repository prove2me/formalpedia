-- Prove2me | Definitions.hex_b1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalSymmetry
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalSymmetry
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:52:56.398628+00:00
-- url     : https://prove2.me/theorems/b1e442ca-e9d7-5818-aab6-f5f7ed33aa14
-- title:
--   Matched Triple Local Symmetry
-- statement:
--   Definitions and structural lemmas for Matched Triple Local Symmetry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleLocalSymmetry.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_ea.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOrbitSmoothVectorFinite
import Definitions.hex_f8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatLevel
import Definitions.hex_a7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLevelCompactStatement
import Definitions.hex_96.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLevelOpenNbhdStatement
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLevelPreservesLatticeStatement
import Definitions.hex_18.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataPlacesUnramifiedStatement
import Definitions.hex_83.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataOpenNbhdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThKLevelEx
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
end GlobalTheory.ThKLevelEx
end


