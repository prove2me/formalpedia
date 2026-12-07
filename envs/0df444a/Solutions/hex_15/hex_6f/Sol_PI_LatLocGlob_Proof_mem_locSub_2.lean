-- Prove2me | solution 2 for PI.LatLocGlob.Proof.mem_locSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:21.329018+00:00
-- url     : https://prove2.me/submissions/24c9a5d7-d985-4184-9da0-a8e2fca0f7ee

import Definitions.hex_bd.hex_81.Def_Formalism_PeriodIntegrals_LatLocGlob
import Definitions.hex_01.hex_ea.Def_Lemmata_GeneralBFactThirdBisAlt_Imports
import Definitions.hex_e3.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalLattice_ExistsSmulMemOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LatLocGlob PI.LatLocGlob.Proof
open PI.LatLocGlob
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
theorem solution {p : Ideal R} {hp : p.IsPrime} {N : Submodule R V} {x : V} :
    x ∈ locSub p hp N ↔ x ∈ loc p N := by 
  exact Iff.rfl
