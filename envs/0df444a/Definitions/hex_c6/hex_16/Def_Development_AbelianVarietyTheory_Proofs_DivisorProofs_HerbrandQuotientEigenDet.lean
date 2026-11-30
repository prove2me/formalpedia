-- Prove2me | Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandQuotientEigenDet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandQuotientEigenDet
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:18:42.545119+00:00
-- url     : https://prove2.me/theorems/c616b13c-b616-5f1e-9227-3871d543f08b
-- title:
--   Herbrand Quotient Eigen Det
-- statement:
--   Definitions and structural lemmas for Herbrand Quotient Eigen Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HerbrandQuotientEigenDet.lean

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_21.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactorStatement
import Definitions.hex_77.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandDeterminantIdentityOfRelativeLengthStatement
import Definitions.hex_5d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandLengthIdentitiesOfRelativeLengthStatement
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticeRelativeLengthMapIffStatement
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsLatticeFactsStatement
import Definitions.hex_84.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValIntStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
namespace GlobalTheory.HerbrandAlg
end GlobalTheory.HerbrandAlg


