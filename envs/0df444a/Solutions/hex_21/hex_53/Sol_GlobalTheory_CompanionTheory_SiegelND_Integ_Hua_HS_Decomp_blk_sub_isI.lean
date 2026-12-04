-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.Decomp.blk_sub_isI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:35:22.189686+00:00
-- url     : https://prove2.me/submissions/bbc2f38a-3145-44fb-80f1-ffeb69a383ef

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_3d.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumCompBoundedFibresLeStatement
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaEqLatticeIndexStatement
import Definitions.hex_87.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LamIsLatticeStatement
import Definitions.hex_9e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeQuotientTorsionNonzeroStatement
import Definitions.hex_cd.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorsionCardLeAbsNormPowStatement
import Definitions.hex_90.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeOfDualPairingStatement
import Definitions.hex_20.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorIndexBoundStatement
import Definitions.hex_da.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenominatorNormQuadraticExtensionStatement
import Definitions.hex_dd.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPrincipalElementNormBoundStatement
import Definitions.hex_f9.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeNormCmAbsNormStatement
import Definitions.hex_fb.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmConjugationPropertiesStatement
import Definitions.hex_fa.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaBlockQuotientInjection
import Theorems.hex_09.hex_a9.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_Decomp_blk_cc
import Theorems.hex_fb.hex_8d.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_Decomp_blk_cl
import Theorems.hex_e2.hex_2a.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_Decomp_blk_lc
import Theorems.hex_56.hex_10.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_Decomp_blk_ll
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.Decomp
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField E]
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.Decomp
theorem _root_.solution (σ : E →ₐ[F] E) (hσ : ∀ x : E, IsI x → IsI (σ x)) {m : ℕ}
    (C : hermE σ (m + 1)) (c : Matrix (Fin m) (Fin m) E) (u : Fin m → E) (d : E)
    (hc : ∀ a b : Fin m, IsI (c a b - C.1 a.castSucc b.castSucc))
    (hu : ∀ a : Fin m, IsI (u a - C.1 a.castSucc (Fin.last m)))
    (hd : IsI (d - C.1 (Fin.last m) (Fin.last m))) (i j : Fin (m + 1)) :
    IsI (blk σ c u d i j - C.1 i j) := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rw [blk_ll]; exact hd
    | cast b =>
      rw [blk_lc, ← C.2 (Fin.last m) b.castSucc, ← map_sub]
      exact hσ _ (hu b)
  | cast a =>
    induction j using Fin.lastCases with
    | last => rw [blk_cl]; exact hu a
    | cast b => rw [blk_cc]; exact hc a b
end GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.Decomp
