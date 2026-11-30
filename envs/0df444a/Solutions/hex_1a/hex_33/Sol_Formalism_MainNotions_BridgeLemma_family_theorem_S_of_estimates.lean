-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_theorem_S_of_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:33:21.657131+00:00
-- url     : https://prove2.me/submissions/5de13d5b-c78d-41d8-9c49-52ba33149167

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Theorems.hex_90.hex_98.Thm_Formalism_MainNotions_BridgeLemma_k_ge_of_hyp
import Theorems.hex_2c.hex_ad.Thm_Formalism_MainNotions_BridgeLemma_constant_bound_of_massDataBound
import Theorems.hex_03.hex_11.Thm_Formalism_MainNotions_BridgeLemma_family_theorem_S_of_pointwise
import Theorems.hex_e1.hex_54.Thm_Formalism_MainNotions_BridgeLemma_column_bound_of_decomposition
import Theorems.hex_04.hex_31.Thm_Formalism_MainNotions_BridgeLemma_density_bound_of_local_density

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
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)) (Cw : ℝ)
    (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) u u', LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' Cw)
    (Z : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), TermLocs (Fm.D x i) (X x hx i))
    (cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ) (Vm : ∀ k r, ValMap k r)
    {C0 Cg cb Cu cT CT Ca Cq CA CA' Ce₀ Ce : ℝ} (hCA : 0 ≤ CA) (hCl : 8 ≤ sCl Fm)
    (S : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      hyp (Fm.D x i) (Fm.L x i) C0 (sC' Fm) (sCl Fm) Cg cb Cu cT CT →
        AmplitudeIsBesselCoefficient (Fm.D x i) (Fm.L x i) (X x hx i) Cw (Y x hx i) ∧ PrimeSumStep (Fm.D x i) Ce₀ ∧ (1 + eSum (Fm.D x i) Ce₀) * Real.exp (8 * qS (Fm.D x i)) ≤ 1 + eSum (Fm.D x i) Ce ∧
        ColumnDecomposition (Fm.D x i) (Fm.L x i) (X x hx i) Cw (Y x hx i) (Vm _ _) ∧
        ParamsBound (Fm.D x i) (Fm.L x i) (X x hx i) Cw (Y x hx i) (Z x hx i) (cN x i)) :
    PeriodFamilyStatement Fm X Cw Y Z cN Vm C0 Cg cb Cu cT CT Ca Cq CA CA' Ce := by
  intro _ hA
  obtain ⟨_, _, _, _, _, _, _, _, _, hThA, hDens, ⟨xG, hG⟩, ⟨xC, hC⟩, ⟨xF, hF⟩, ⟨xA, hAr⟩, _⟩ := hA
  obtain ⟨xS, hS⟩ := S
  refine family_theorem_S_of_pointwise (Ce₀ := Ce₀) Fm hCA hCl
    ⟨max (max xG xC) (max (max xF xA) xS), fun x hx hx1 i hH => ?_⟩
  have h1 : xG ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h2 : xC ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h3 : xF ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have h4 : xA ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have h5 : xS ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨s1, s3, hAl, s4, s5⟩ := hS x h5 hx1 i hH
  exact ⟨X x hx1 i, Cw, Y x hx1 i, Z x hx1 i, cN x i, Vm _ _, hF x h3 i hx1 hH, hThA x i, hG x h1 i hx1, hC x h2 i hx1,
    hAr x h4 i hH, s1, density_bound_of_local_density _ _ _ (k_ge_of_hyp hH) (hDens x i) s3, column_bound_of_decomposition _ _ _ _ _ _ _ _ s4, constant_bound_of_massDataBound _ _ _ _ _ _ _ s5,
    hAl⟩
end Formalism.MainNotions.BridgeLemma
