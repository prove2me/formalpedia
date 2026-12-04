-- Prove2me | solution 2 for PI.IwaMeasEx.Wau.emb_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:24:37.528656+00:00
-- url     : https://prove2.me/submissions/61abfc4f-7edc-42cc-896d-9c51ec650d4c

import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Definitions.hex_14.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ExistsDenLattice
import Theorems.hex_eb.hex_70.Thm_PI_IwaMeasEx_Wau_coord_emb
import Theorems.hex_2f.hex_87.Thm_PI_IwaMeasEx_Wau_coord_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain NumberField Formalism.MainNotions.S Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {B : Type} [CommRing B] [Algebra F B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
namespace PI.IwaMeasEx.Wau
theorem _root_.solution (N : ℕ) (c : ι → B) : emb b (N • c) = N • emb b c := by
  apply coord_injective b; rw [map_nsmul, coord_emb, coord_emb]
end PI.IwaMeasEx.Wau
