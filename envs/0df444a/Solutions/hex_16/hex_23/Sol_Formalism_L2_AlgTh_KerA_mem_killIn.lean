-- Prove2me | solution 1 for Formalism.L2.AlgTh.KerA.mem_killIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:31:24.720349+00:00
-- url     : https://prove2.me/submissions/a695c34b-2ea3-43e6-8a2b-940cb6fb6848

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_02.hex_da.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_LinearSubstitutionDiagonal
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (matH IsLat IsReps opU sumU taylorMv relIdx imgLat repsExist)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.AlgTh.KerA
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.AlgTh.KerA
theorem _root_.solution {m : ℂ} {L M : AddSubgroup V} {y : V} : y ∈ killIn m L M ↔ y ∈ L ∧ m • y ∈ M := by
  exact Iff.rfl
end Formalism.L2.AlgTh.KerA
