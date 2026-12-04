-- Prove2me | solution 1 for Formalism.L2.Col.oneCosetSymmetric_and_nonvanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:54.692242+00:00
-- url     : https://prove2.me/submissions/b57f42ba-95b8-485c-bbcd-76e77a27493a

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_fc.hex_62.Def_Formalism_LocalToGlobal_Columns_ResidueFieldUnfoldingClaimsHold
import Definitions.hex_b4.hex_07.Def_Formalism_LocalToGlobal_Columns_OneCosetSymmetricAndNonvanishing
import Theorems.hex_8a.hex_6e.Thm_Formalism_L2_Col_oneCosetSym_of
import Theorems.hex_02.hex_4d.Thm_Formalism_L2_Col_reductionExistsInLatticeStabilizer_holds
import Theorems.hex_ee.hex_33.Thm_Formalism_L2_Col_residueFieldUnfolding_claims_hold
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution (σ : X.K →+* ℂ) {m2 : ℕ} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs} (hB : OcbBase Ch sel mu cst m2)
    (hQ : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs) (b3 : LiftFromResidueParabolicProduct Ch sel mu cst m2) (hG : OcbGrpGLoc Ch sel mu cst m2)
    (hC : OcbChrGLoc Ch sel mu cst m2) (hΛ : OcbLevIs Ch Λ m2) : OneCosetSym Ch sel mu cst Λ m2 ∧ NonVanSym Ch sel mu cst m2 :=
  oneCosetSym_of σ hB hQ residueFieldUnfolding_claims_hold.1 residueFieldUnfolding_claims_hold.2 (reductionExistsInLatticeStabilizer_holds Ch sel mu cst σ m2) b3 hG hC hΛ
end Formalism.L2.Col
