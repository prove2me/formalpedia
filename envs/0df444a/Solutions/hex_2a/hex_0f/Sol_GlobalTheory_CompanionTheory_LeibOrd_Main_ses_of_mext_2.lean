-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LeibOrd.Main.ses_of_mext
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T21:06:18.68914+00:00
-- url     : https://prove2.me/submissions/e39984cc-d557-4107-8810-e112edcb73ae

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_b3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicExtensionExactStatement
import Definitions.hex_4a.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphismStatement
import Definitions.hex_15.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiPreservesIsomorphismStatement
import Definitions.hex_a0.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductRankZeroTrivialStatement
import Definitions.hex_27.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZeroStatement
import Definitions.hex_b5.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroLeftStatement
import Definitions.hex_27.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroRightStatement
import Definitions.hex_e5.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIsoStatement
import Definitions.hex_27.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistProductDistributesStatement
import Definitions.hex_a2.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistTwistAddStatement
import Definitions.hex_00.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiltrationStatement
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Theorems.hex_5e.hex_04.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_of_mext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd
open GlobalTheory.CompanionTheory.LeibOrd.Main
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {n : ℕ} {A B C : MRep k n} (h : MExt A B C) : Ses A.ρ B.ρ C.ρ := by
  first
    | exact GlobalTheory.CompanionTheory.LeibOrd.ses_of_mext
    | (apply GlobalTheory.CompanionTheory.LeibOrd.ses_of_mext <;> assumption)
    | (refine GlobalTheory.CompanionTheory.LeibOrd.ses_of_mext ?_ <;> assumption)
    | simpa using GlobalTheory.CompanionTheory.LeibOrd.ses_of_mext
