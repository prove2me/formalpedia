-- Prove2me | solution 3 for PI.LatLocGlob.Proof.mem_locSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:21:58.150867+00:00
-- url     : https://prove2.me/submissions/ef8f227c-8f9a-47c8-9b61-633637f52754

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold locSub; try unfold loc; first | tauto | simp_all | grind | aesop)
