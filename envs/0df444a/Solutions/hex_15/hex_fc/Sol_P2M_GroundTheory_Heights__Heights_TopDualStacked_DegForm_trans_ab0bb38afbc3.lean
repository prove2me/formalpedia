-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TopDualStacked_DegForm_trans_ab0bb38afbc3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:52:21.14793+00:00
-- url     : https://prove2.me/submissions/9508d105-a0ce-491a-a904-c7fcb6a7bbf0

import Mathlib
import Definitions.hex_43.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopStacked
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedDegree
import Definitions.hex_bd.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleSub
import Definitions.hex_c6.hex_0c.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsCover
import Definitions.hex_b2.hex_25.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsSmulMemHermitianLattice
import Definitions.hex_be.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopStacked
import Theorems.hex_ad.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_DualEmbBijective_proof_80ddea4cacea
import Theorems.hex_71.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeBasisExists_proof_9a89227d5e7b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo NumberField
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualStacked
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
namespace GroundTheory.Heights₂.Heights.TopDualStacked
namespace DegForm
theorem _root_.solution {F G H : HermLattice K i} (h₁ : DegForm F G) (h₂ : DegForm G H) : DegForm F H := by
  intro T T' _ _ _ _ b hb b' hb' II hi hII
  obtain ⟨S, hS, hdS, ⟨c⟩⟩ := DualLatticeBasisExists.proof K i G
  have hc := DualEmbBijective.proof K i G S c
  have e₂ := h₂ S T' c hc b' hb' II hi hII
  have e₁ := h₁ T S b hb c hc II hi hII
  linarith
end DegForm
end GroundTheory.Heights₂.Heights.TopDualStacked
