-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_finite_secM_8d44a51cf197
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:35:13.420931+00:00
-- url     : https://prove2.me/submissions/78ba4d03-930c-4daf-82ac-4d6d006308ec

import Mathlib
import Definitions.hex_d4.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecMRankBound
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_7b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibreVar
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_c7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDegLTGrowth
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_3d.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PGradedFinite
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_4b.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecMRankBound
import Theorems.hex_1f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_secM_fg_90a5475139ae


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SecMRankBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SecMRankBound
theorem _root_.solution (y : (Σ k, ι k) → Ω) (d : K → ℕ) : Module.Finite ℤ (secM y d) := by
  have h := SectionLatticeFinite.secM_fg y d
  rw [← AddSubgroup.toIntSubmodule_toAddSubgroup (secM y d), ← Submodule.fg_iff_addSubgroup_fg] at h
  exact Module.Finite.iff_fg.mpr h
end GroundTheory.Heights₂.Heights.HilbertSamuel.SecMRankBound
