-- Prove2me | solution 1 for GlobalTheory.HerbrandAlg.herbrandDet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:24.945733+00:00
-- url     : https://prove2.me/submissions/3f8f2b6d-fc68-43eb-804d-0979043ea653

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_21.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactorStatement
import Definitions.hex_77.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandDeterminantIdentityOfRelativeLengthStatement
import Definitions.hex_5d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandLengthIdentitiesOfRelativeLengthStatement
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticeRelativeLengthMapIffStatement
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsLatticeFactsStatement
import Definitions.hex_84.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValIntStatement
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandQuotientEigenDet
import Theorems.hex_3f.hex_2f.Thm_GlobalTheory_HerbrandAlg_kerId
import Theorems.hex_20.hex_df.Thm_GlobalTheory_HerbrandAlg_core
import Theorems.hex_33.hex_6f.Thm_GlobalTheory_T_herbrand_determinant_identity_of_relativeLength
import Theorems.hex_13.hex_3b.Thm_GlobalTheory_T_herbrand_lengthIdentities_of_relativeLength


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
open GlobalTheory GlobalTheory.HerbrandAlg
namespace GlobalTheory.HerbrandAlg
theorem _root_.solution : HerbrandDet := by
  intro C _ v S _ _ a ha N Fil hF τ
  obtain ⟨r, hr, hR⟩ := core C v S a ha N Fil hF τ
  exact ⟨GlobalTheory.T.herbrand_determinant_identity_of_relativeLength C v S a ha N Fil hF τ r hr hR, kerId C v S a ha N Fil hF τ,
    GlobalTheory.T.herbrand_lengthIdentities_of_relativeLength C v S a ha N Fil hF τ r hr hR⟩
end GlobalTheory.HerbrandAlg
