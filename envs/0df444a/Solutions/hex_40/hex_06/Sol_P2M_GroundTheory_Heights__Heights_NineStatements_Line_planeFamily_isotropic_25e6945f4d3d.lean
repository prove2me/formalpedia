-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_Line_planeFamily_isotropic_25e6945f4d3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:47:44.978401+00:00
-- url     : https://prove2.me/submissions/72ed493a-dbe5-49a0-a451-c878470501f6

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
import Theorems.hex_a6.hex_13.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeCusp_Nz_pos_a36be84c4177
import Theorems.hex_6a.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_isIso_198fefcc3791
import Theorems.hex_48.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_ne_bot_7ada83aaef25
import Theorems.hex_c4.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_saturated_8bd83e99b028


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
attribute [instance] CuspFamily.fintype CuspFamily.commRing CuspFamily.addCommGroup CuspFamily.module
open GroundTheory.Heights₂.Heights.NineStatements.Line
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
namespace GroundTheory.Heights₂.Heights.NineStatements.Line
theorem _root_.solution (z : (Σ _ : Unit, Fin 2) → ℂ) :
    ∃ I : Submodule ((planeFamily II hII).O ((planeFamily II hII).comp z))
        ((planeFamily II hII).abelian₂ ((planeFamily II hII).comp z)),
      I ≠ ⊥ ∧ IsSaturated I ∧ IsIsoSub ((planeFamily II hII).cusp _).form I ∧ 0 < (planeFamily II hII).Nz z I :=
  ⟨planeLine, planeLine_ne_bot, planeLine_saturated, planeLine_isIso, planeCusp_Nz_pos II hII z⟩
end GroundTheory.Heights₂.Heights.NineStatements.Line
