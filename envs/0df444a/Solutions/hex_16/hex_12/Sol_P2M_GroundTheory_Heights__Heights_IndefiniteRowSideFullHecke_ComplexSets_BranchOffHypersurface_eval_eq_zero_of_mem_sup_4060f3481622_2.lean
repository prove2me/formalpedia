-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchOffHypersurface_eval_eq_zero_of_mem_sup_4060f3481622
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:04:57.270218+00:00
-- url     : https://prove2.me/submissions/69f732b2-632f-4e36-9df7-f65ff1d185d0

import Mathlib
import Definitions.hex_0a.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchOffHypersurface
import Definitions.hex_f3.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StHolomorphicFibreInfinite
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_0b.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchOffHypersurface

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.BranchOffHypersurface
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.BranchOffHypersurface
theorem _root_.solution {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {b : MvPolynomial (Fin n) ℂ}
    {x : Fin n → ℂ} (hx : x ∈ zeroSetIn J) (hb : eval x b = 0) :
    ∀ q ∈ J ⊔ Ideal.span {b}, eval x q = 0 := by
  have h : J ⊔ Ideal.span {b} ≤ RingHom.ker (eval x) := by
    refine sup_le (fun q hq => RingHom.mem_ker.2 (hx q hq)) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.2 hb
  exact fun q hq => RingHom.mem_ker.1 (h hq)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.BranchOffHypersurface
