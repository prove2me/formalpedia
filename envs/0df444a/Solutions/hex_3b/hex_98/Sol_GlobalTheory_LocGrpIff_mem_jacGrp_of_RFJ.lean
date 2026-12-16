-- Prove2me | solution 1 for GlobalTheory.LocGrpIff.mem_jacGrp_of_RFJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:30:18.711072+00:00
-- url     : https://prove2.me/submissions/d32c5310-8a59-4f63-adbb-4925626562c9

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
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_LocGrp_isLoc_unique
import Theorems.hex_2e.hex_eb.Thm_GlobalTheory_LocGrp_suppAt_wittLeviEmbedding
import Theorems.hex_5b.hex_84.Thm_GlobalTheory_LocMod_Witness_exists_isLoc
import Theorems.hex_5b.hex_33.Thm_GlobalTheory_RootEx_ParabolicEntries_exists_eq_embX_mul
import Theorems.hex_55.hex_36.Thm_GlobalTheory_RootEx_ParabolicEntries_mem_R_iff_and_mem_RFJ_iff
import Theorems.hex_e4.hex_7d.Thm_GlobalTheory_SeeSaw_eq_coordHom_iff
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
theorem _root_.solution (J : JacLev D ρ) (hρ : 1 ≤ ρ) (s hh : k) (F₀ : Frame k J.W₀.rank n)
    (F : Frame k J.W.rank (n ⊕ Fin c)) (hF : p.IsJacFrame J s hh F₀ F) (gl : GL (n ⊕ Fin c) k →* GA D J.W)
    (hgl : ∀ g, p.IsLoc F (gl g) g) {g : GL (n ⊕ Fin c) k} (hg : g ∈ RFJ k n c ρ) : gl g ∈ jacGrp J.d := by
  have hp := ((ParabolicEntries.mem_R_iff_and_mem_RFJ_iff k n c ρ).2 hρ (by have := hF.1; omega) _).1 hg
  obtain ⟨x, u, hu, rfl⟩ :=
    ParabolicEntries.exists_eq_embX_mul (L := 2 * ρ + 1) (b := fun i : Fin c => 2 * (i.val + 1)) hp
  rw [map_mul]
  refine mul_mem ?_ (Subgroup.mem_sup_left ((flagFrame_jac p J s hh F₀ F hF).1 _ u (hgl u) hu))
  obtain ⟨h, hh'⟩ := Witness.exists_isLoc p F₀ x
  have e := fourierJacobiFrame_localMatrix_embedding p J s hh F₀ F hF h
  rw [← (eq_coordHom_iff _ _ _ _ F₀.βγ F₀.γβ _ _).1 hh'.2] at e
  rw [isLoc_unique p (hgl _) ⟨suppAt_wittLeviEmbedding J.d hh'.1, e⟩]
  exact Subgroup.mem_sup_right ⟨h, rfl⟩
end GlobalTheory.LocGrpIff
