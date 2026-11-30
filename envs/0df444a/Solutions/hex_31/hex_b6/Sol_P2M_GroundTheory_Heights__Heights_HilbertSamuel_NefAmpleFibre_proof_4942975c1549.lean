-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibre_proof_4942975c1549
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:43:45.819759+00:00
-- url     : https://prove2.me/submissions/f0c3a0b8-c3cd-420d-8c49-8971bcbd282b

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_54.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKleimanScheme
import Definitions.hex_90.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleFibre
import Theorems.hex_7f.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_isMultiHomogIdeal_map_b96ed60ef60f
import Theorems.hex_76.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_nefOnF_map_red_6a656cbe839b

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
set_option linter.unusedSectionVars false
open NefAmpleFibreAlt
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace NefAmpleFibre
theorem _root_.solution (hK : KleimanScheme.Statement)
    (hGeo : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)], GeoNumStatement ι)
    (hR4 : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ExistsUniqueStatement F ι) :
    NefAmpleFibre.Statement := by
  intro K _ _ ι _ _ Ω _ y D α b a ℓ hP hN hb ha hℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨I, hI, -⟩ := hR4 (ZMod ℓ) K ι
  have e : ((b : ℤ) • α + fun _ => (a : ℤ)) = (b • α + fun _ => (a : ℤ)) := by
    rw [natCast_zsmul]
  rw [e]
  exact hK (ZMod ℓ) K ι I (fibreIdeal ℓ y) α b a hI (isMultiHomogIdeal_map _ hP.2.1.2.1)
    (nefOnF_map_red ℓ (hGeo K ι) hI hN) hb ha
end NefAmpleFibre
end GroundTheory.Heights₂.Heights.HilbertSamuel
