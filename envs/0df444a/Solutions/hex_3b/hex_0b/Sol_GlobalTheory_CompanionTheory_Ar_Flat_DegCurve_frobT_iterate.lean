-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.frobT_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:46:08.316483+00:00
-- url     : https://prove2.me/submissions/dd252a74-674a-44e9-9318-b9fc89f351d5

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_30.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FilteredExactSequenceProjectorBundlesStatement
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleBasisLatticeBundleFreeStatement
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
import Definitions.hex_34.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealDescendingOneDimQuotientStatement
import Definitions.hex_53.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExist
import Theorems.hex_b4.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_frobT_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
variable {K : Type} [Field K] {C : ACurve K} {p : ℕ} [Fact p.Prime] [CharP K p] {O : Type}
  [CommRing O] [StarRing O] {d : ℕ} (D : ConjData C p O d) (k : Type) [Field k] [Algebra k K]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
theorem _root_.solution [CharP k p] (n : ℕ) (hn : ∀ c : k, c ^ p ^ n = c)
    (x : TensorProduct ℤ k O) : (frobT k O p)^[n] x = x := by
  have h : ∀ (j : ℕ) (c : k) (a : O), (frobT k O p)^[j] (c ⊗ₜ[ℤ] a) = (c ^ p ^ j) ⊗ₜ[ℤ] a := by
    intro j c a
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, frobT_tmul, pow_succ, pow_mul]
  induction x using TensorProduct.induction_on with
  | zero => exact iterate_map_zero (frobT k O p) n
  | tmul c a => rw [h, hn]
  | add u w hu hw => rw [iterate_map_add (frobT k O p) n, hu, hw]
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
