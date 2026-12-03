-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.RefTower.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:33:10.641028+00:00
-- url     : https://prove2.me/submissions/dda9b59a-120d-4d04-8e12-74f18d0d74a2

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_e4.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBoundStatement
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScalingStatement
import Definitions.hex_12.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOfZeroDimVarietyStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_8f.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantWeightGapShiftStatement
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfReference
import Theorems.hex_65.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_ptsOver_map
import Theorems.hex_22.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_ptsOver_of_map
import Theorems.hex_1c.hex_f2.Thm_GlobalTheory_T_join_model_points_project
import Theorems.hex_92.hex_b5.Thm_GlobalTheory_T_line_height_invariant_scaling
import Theorems.hex_82.hex_51.Thm_GlobalTheory_T_root_height_difference_bound
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefTower
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Ht.RefTower
theorem _root_.solution [DecidableEq Ψ] (M R : RootModel Ψ N) (i : R.Ω →+* M.Ω) (u : Option (Ψ × Fin N) → M.Ω)
    (c t s lo hi : ℝ) (lam : Wt Ψ N) (hC : Close M R i u c) (hA : ArchBetween M R i u t lam s lo hi)
    (L : Type) [Field L] [NumberField L] (w : (Σ k, M.ι k) → L) (hw : w ∈ ptsOver L M.P) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (v : (Σ k, R.ι k) → F), v ∈ ptsOver F R.P ∧
      rootHt M t lam s L w - rootHt R 1 lam s F v ∈
        Set.Icc (lo - (l1 lam + |s|) * c) (hi + (l1 lam + |s|) * c) := by
  classical
  have hw' : (fun p => algebraMap L (AlgebraicClosure L) (w p)) ∈ ptsOver (AlgebraicClosure L) M.P :=
    ptsOver_map (algebraMap L (AlgebraicClosure L)) hw
  obtain ⟨-, -, hpts, hlift⟩ := GlobalTheory.T.join_model_points_project Ψ N M R i
  obtain ⟨z, hz, hzw⟩ := hlift (AlgebraicClosure L) _ hw'
  let F := IntermediateField.adjoin L (Set.range z)
  haveI : FiniteDimensional L F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans L F }
  let z' : _ → F := fun p => ⟨z p, IntermediateField.subset_adjoin L _ ⟨p, rfl⟩⟩
  have hz' : z' ∈ ptsOver F (mCoordIdeal (joinOf M R i)) :=
    ptsOver_of_map (algebraMap F (AlgebraicClosure L)) hz
  refine ⟨F, inferInstance, inferInstance, fun p => z' (GlobalTheory.CompanionTheory.Ar.Cmp.joinInr M.ι R.ι p), (hpts F z' hz').2, ?_⟩
  have key := GlobalTheory.T.root_height_difference_bound Ψ N M R i u c t s lo hi lam hC hA F z' hz'
  have heq : rootHt M t lam s F (fun p => z' (GlobalTheory.CompanionTheory.Ar.Cmp.joinInl M.ι R.ι p)) = rootHt M t lam s L w := by
    unfold rootHt
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← GlobalTheory.T.line_height_invariant_scaling M.K M.ι (M.line t j) L F (algebraMap L F) w (fun _ => 1) hw.1 (fun _ => one_ne_zero)]
    congr 1
    funext p
    rw [one_mul]
    apply Subtype.ext
    show z (GlobalTheory.CompanionTheory.Ar.Cmp.joinInl M.ι R.ι p) = _
    rw [congrFun hzw p]
    rfl
  rw [heq] at key
  exact key
end GlobalTheory.CompanionTheory.Ar.Ht.RefTower
