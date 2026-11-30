-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.twist_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:39.331686+00:00
-- url     : https://prove2.me/submissions/6bb80c16-8ce3-41fc-9caf-0377aa8fd1e9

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
import Theorems.hex_b7.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_act_tmul
import Theorems.hex_b4.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_frobT_tmul
import Theorems.hex_24.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_twist_apply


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
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
theorem _root_.solution (K k O : Type) [Field K] [Field k] [Algebra k K] [CommRing O] (p : ℕ)
    [Fact p.Prime] [CharP K p] [CharP k p] (d : ℕ) (ρ : O →+* Matrix (Fin d) (Fin d) K)
    (x : TensorProduct ℤ k O) :
    act k (toEnd (twist p ρ)) (frobT k O p x) =
      Matrix.toLin' ((LinearMap.toMatrix' (act k (toEnd ρ) x)).map (· ^ p)) := by
  have hF : ∀ M : Matrix (Fin d) (Fin d) K, M.map (· ^ p) = (frobenius K p).mapMatrix M :=
    fun M => by ext; simp [frobenius_def]
  have hend : ∀ (ρ' : O →+* Matrix (Fin d) (Fin d) K) a, toEnd ρ' a = Matrix.toLin' (ρ' a) :=
    fun _ _ => rfl
  simp only [hF]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    have h1 : LinearMap.toMatrix' (algebraMap k K c • Matrix.toLin' (ρ a)) =
        algebraMap k K c • ρ a := by
      rw [map_smul, LinearMap.toMatrix'_toLin']
    rw [frobT_tmul, act_tmul, act_tmul, hend, hend, map_pow, twist_apply, hF, h1, ← map_smul]
    congr 1
    ext r s
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul,
      frobenius_def, mul_pow]
  | add u w hu hw => simp only [map_add, hu, hw]
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
