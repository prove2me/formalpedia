-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.CenScal.center_gl_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:08:07.450212+00:00
-- url     : https://prove2.me/submissions/4ace8ff4-4796-44e2-ac09-fc1c1d2ee5a5

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_2a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicFiniteType
import Definitions.hex_18.hex_66.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSumStatement
import Definitions.hex_78.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegRightMulLetterShiftApply
import Theorems.hex_0f.hex_ca.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_glRel_eu
import Theorems.hex_12.hex_6f.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_mem_of_eu
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_9f.hex_81.Thm_GlobalTheory_CenterTensor_center_eq_adjoin
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d2.hex_36.Thm_GlobalTheory_SmoothForms_center_eq_adjoin
import Theorems.hex_d2.hex_93.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCentre_etr_mem_adjoin_qdet__337da9181cfc
import Theorems.hex_5b.hex_db.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCentre_etr_succ_eq_gelfA__baa34174dab4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.PairMult
noncomputable section
open Finset
open Formalism.REAL (GlRel qdet qminor Tm)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.CenScal
variable {n : ℕ}
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open UniversalEnvelopingAlgebra
namespace GlobalTheory.CompanionTheory.PairMult.CenScal
theorem _root_.solution (m : ℕ) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Gl m)) ≤ Algebra.adjoin ℂ (Set.range (qdet (eu m))) := by
  have hgen : Algebra.adjoin ℂ (Set.range fun p : Fin m × Fin m => eu m p.1 p.2) = ⊤ :=
    eq_top_iff.2 fun a _ => mem_of_eu (Algebra.adjoin ℂ (Set.range fun p : Fin m × Fin m => eu m p.1 p.2))
      (fun p q => Algebra.subset_adjoin ⟨(p, q), rfl⟩) a
  rw [GlobalTheory.SmoothForms.center_eq_adjoin (glRel_eu m) hgen, Algebra.adjoin_le_iff]
  rintro _ ⟨k, rfl⟩
  rw [← GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCentre.etr_succ_eq_gelfA']
  exact GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCentre.etr_mem_adjoin_qdet' _ _ _ (glRel_eu m) _
end GlobalTheory.CompanionTheory.PairMult.CenScal
