-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.density_bound_of_local_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:16:54.45158+00:00
-- url     : https://prove2.me/submissions/c745e5ee-8015-46e6-97b4-193ff5b5f7db

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (D) (X : TermTie D) (Z : TermLocs D X)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {Ce : ℝ} (hk : 4 * D.R.rS + 8 ≤ D.R.k) (hd : ExactLocalDensityAllModels D) (hp : PrimeSumStep D Ce) : DensityBound D X Z Ce := by
  intro δ M hA u u'
  have hex : ∀ p : PlF D, ∃ ϖ : 𝒪[(D.s.atP p).Fp], Irreducible ϖ := fun p => by
    have := (hA p).1.loc
    exact IsDiscreteValuationRing.exists_irreducible _
  choose ϖ hϖ using hex
  have hb0 : ∀ p : PlF D, 0 ≤ (Nat.card 𝓀[(D.s.atP p).Fp] : ℝ) ^ (-((D.R.k : ℤ) - 2 * D.R.rS - 2)) :=
    fun p => zpow_nonneg (Nat.cast_nonneg _) _
  have hS0 : 0 ≤ 4 * ∑' p : PlF D, (Nat.card 𝓀[(D.s.atP p).Fp] : ℝ) ^ (-((D.R.k : ℤ) - 2 * D.R.rS - 2)) :=
    mul_nonneg (by norm_num) (tsum_nonneg hb0)
  refine ⟨ϖ, _, hϖ, Real.one_le_exp hS0, hp.2.1, hp.2.2, fun γ hg hG => ?_⟩
  have hGt := ((Z δ M hA u u').G_pt γ).2 hG
  have hloc := ((Z δ M hA u u').generic_iff γ hGt.1).1 hg
  unfold densT
  refine tprod_le_of_prod_le' (Real.one_le_exp hS0) fun s => ?_
  calc _ ≤ ∏ p ∈ s, Real.exp (4 * (Nat.card 𝓀[(D.s.atP p).Fp] : ℝ) ^ (-((D.R.k : ℤ) - 2 * D.R.rS - 2))) :=
        Finset.prod_le_prod
          (fun p _ => div_nonneg (Nat.cast_nonneg _) (zpow_nonneg (Nat.cast_nonneg _) _))
          (fun p _ => (hd hk _ _ (M p) (hA p).1 (ϖ p) (hϖ p) _ ((Z δ M hA u u').H p) ((Z δ M hA u u').rank p)
            ((Z δ M hA u u').loc γ p) (hloc p)).1)
    _ = Real.exp (4 * ∑ p ∈ s, (Nat.card 𝓀[(D.s.atP p).Fp] : ℝ) ^ (-((D.R.k : ℤ) - 2 * D.R.rS - 2))) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hp.1.sum_le_tsum s fun p _ => hb0 p) (by norm_num))
end Formalism.MainNotions.BridgeLemma
