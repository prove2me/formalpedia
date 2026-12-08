-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwJac.StepIdx.phi_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:39:20.372395+00:00
-- url     : https://prove2.me/submissions/ff3c2df0-ef02-48aa-9866-e7b5d7b46b7c

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
import Definitions.hex_48.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationRelIndexEqResidueCardPow
import Theorems.hex_4c.hex_c7.Thm_GlobalTheory_CompanionTheory_IwJac_StepIdx_phi_trv
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.StepIdx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwJac.StepIdx
theorem _root_.solution {ϖ : kˣ} (h : ord k ϖ = 1) {x : Fin n → ℤ} (hx : StrictAnti x) (d : ℕ) :
    Function.Surjective (phi h hx d) := by
  intro f
  have key : f ∈ (phi h hx d).range := by
    have e : f = ∏ p, Multiplicative.ofAdd (Pi.single p (Multiplicative.toAdd f p) :
        ∀ p : diagPairs n d, AQ ϖ h x p.1) := by
      rw [← ofAdd_sum, Finset.univ_sum_single]
      rfl
    rw [e]
    refine Subgroup.prod_mem _ fun p _ => ?_
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (Multiplicative.toAdd f p)
    exact ⟨_, (phi_trv h hx d p c).trans (by rw [hc])⟩
  exact key
end GlobalTheory.CompanionTheory.IwJac.StepIdx
