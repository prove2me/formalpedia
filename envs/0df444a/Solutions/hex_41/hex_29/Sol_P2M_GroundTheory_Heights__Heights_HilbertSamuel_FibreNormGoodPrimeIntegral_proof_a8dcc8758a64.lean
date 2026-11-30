-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormGoodPrimeIntegral_proof_a8dcc8758a64
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:44:02.099429+00:00
-- url     : https://prove2.me/submissions/5191b5f3-b4ba-49f9-ba71-950c9fe0068f

import Mathlib
import Definitions.hex_76.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormGoodPrimeIntegral
import Definitions.hex_ba.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeNullModP
import Definitions.hex_f3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegreeInt
import Definitions.hex_02.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegralInt
import Definitions.hex_30.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomNormPIntegral
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_de.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullRatiosAlgebraic
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeNull
import Definitions.hex_7a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegree
import Definitions.hex_a4.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullGradedAlgebraic
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_c9.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormGoodPrimeIntegral
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_5b.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_proof_92719baba22a
import Theorems.hex_c9.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_nonzero_of_relevant_a7807c583d25
import Theorems.hex_8e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_proof_0b345c655c4f
import Theorems.hex_48.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_proof_78644aa027ff
import Theorems.hex_48.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeNull_proof_8d2eee5511cc
import Theorems.hex_a2.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_proof_424ee2ba0741
import Theorems.hex_4c.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_proof_214b58ce7315
import Theorems.hex_6e.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullRatiosAlgebraic_proof_82f2b7953f8f
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace FibreNormGoodPrimeIntegral
theorem _root_.solution (hN : PullConeNullModP.Statement) (hD : PullConeDegreeInt.Statement)
    (hI : PullSectionIntegralInt.Statement) (hP : DehomNormPIntegral.Statement) :
    FibreNormGoodPrimeIntegral.Statement := by
  intro K _ ι _ Ω _ _ y D e L q hA hB he hL hz p hp hgood τ s hs j c hc μ
  classical
  obtain ⟨N, M, hpM, hrel⟩ := hN K ι Ω y D L hz p hp hgood
  have hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := by
    obtain ⟨_, ⟨_, _, hrv⟩, _, _⟩ := hA
    obtain ⟨c', hc'⟩ := CoordArithOfFnField.nonzero_of_relevant y hrv
    exact fun k => ⟨c' k, hc' k⟩
  have hM : (M : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hpM (dvd_zero p))
  obtain ⟨hj, hfin, -, hch, hcp⟩ := hc
  have := hfin
  have hint := hI K ι Ω y D e L q N M hy he hL hM (hD K ι Ω y D e L N M hy hL hrel) τ s hs j hj
  have hgen := PullFormsGeneric.proof
    (PullRatiosAlgebraic.proof PullConeNull.proof PullConeDegree.proof PullGradedAlgebraic.proof)
    K ι Ω y D e L hA hB he hL hz
  exact hP Ω D (fun i => aeval y (L i)) (pullField y L) rfl hgen p hp M hpM j (q * τ) _ hint c
    (hch _ le_rfl) hcp μ
end FibreNormGoodPrimeIntegral
end GroundTheory.Heights₂.Heights.HilbertSamuel
