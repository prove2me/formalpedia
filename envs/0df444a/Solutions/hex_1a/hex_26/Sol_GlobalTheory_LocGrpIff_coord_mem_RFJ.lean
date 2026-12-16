-- Prove2me | solution 1 for GlobalTheory.LocGrpIff.coord_mem_RFJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:30:06.033636+00:00
-- url     : https://prove2.me/submissions/1637f936-fb70-41ef-bffa-c74ba9ecbbeb

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemRootExchangeParabolicAndFourierJacobiIffEntri
import Definitions.hex_45.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizesSelfDualIffFrameMatrixStabilizes
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlace
import Theorems.hex_33.hex_8f.Thm_GlobalTheory_LocGrpIff_flagFrame_jac
import Theorems.hex_27.hex_b2.Thm_GlobalTheory_LocGrpIff_fourierJacobiFrame_localMatrix_embedding
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_86.hex_58.Thm_GlobalTheory_RootEx_ParabolicEntries_embX_mem_R
import Theorems.hex_55.hex_36.Thm_GlobalTheory_RootEx_ParabolicEntries_mem_R_iff_and_mem_RFJ_iff
import Theorems.hex_e4.hex_7d.Thm_GlobalTheory_SeeSaw_eq_coordHom_iff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrpIff
open GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {n : Type} [Fintype n] [DecidableEq n] {c ρ : ℕ}
namespace GlobalTheory.LocGrpIff
theorem _root_.solution (J : JacLev D ρ) (hρ : 1 ≤ ρ) (s hh : k) (F₀ : Frame k J.W₀.rank n) (F : Frame k J.W.rank (n ⊕ Fin c))
    (hF : p.IsJacFrame J s hh F₀ F) {x : GA D J.W} (hx : x ∈ jacGrp J.d) :
    coordHom J.W p.π F.β F.γ F.βγ F.γβ x ∈ RFJ k n c ρ := by
  have hle : jacGrp J.d ≤ (RFJ k n c ρ).comap (coordHom J.W p.π F.β F.γ F.βγ F.γβ) := by
    refine sup_le (fun g hg => ?_) ?_
    · exact ((ParabolicEntries.mem_R_iff_and_mem_RFJ_iff k n c ρ).2 hρ (by have := hF.1; omega) _).2
        fun r s' _ hrs => (flagFrame_jac p J s hh F₀ F hF).2 g hg r s' hrs
    · rintro _ ⟨h, rfl⟩
      rw [Subgroup.mem_comap, ← (eq_coordHom_iff _ _ _ _ _ _ _ _).1 (fourierJacobiFrame_localMatrix_embedding p J s hh F₀ F hF h)]
      exact Subgroup.mem_sup_left (ParabolicEntries.embX_mem_R ρ _)
  exact hle hx
end GlobalTheory.LocGrpIff
