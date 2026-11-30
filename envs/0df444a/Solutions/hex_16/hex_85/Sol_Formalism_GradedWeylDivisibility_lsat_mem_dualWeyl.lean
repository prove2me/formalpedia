-- Prove2me | solution 1 for Formalism.GradedWeylDivisibility.lsat_mem_dualWeyl
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T16:59:34.773438+00:00
-- url     : https://prove2.me/submissions/1896699e-51d8-47ea-97a7-ae9943ac80c0

import Definitions.hex_6e.hex_60.Def_Formalism_GradedWeylDivisibility_StatementA
import Definitions.hex_c6.hex_2e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LSatLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
namespace Formalism.GradedWeylDivisibility
theorem _root_.solution {R : Type*} [CommRing R] {r n : ℕ} {ν : Fin n → ℕ}
    {f : MvPolynomial (Fin r × Fin n) R} :
    f ∈ dualWeyl R r n ν ↔ IsWeightedHomogeneous (colW r n) f ν ∧
      ∀ l j : Fin n, l < j → colAddGen R l j f = rename some f := by
  simp only [dualWeyl, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    AlgHom.toLinearMap_apply, sub_eq_zero, mem_weightedHomogeneousSubmodule]
end Formalism.GradedWeylDivisibility
