-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fibreEquivComplex_value_eq_41ceb6ef1f9c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T02:34:52.538741+00:00
-- url     : https://prove2.me/submissions/97d32961-b22d-434e-8bc3-45e64e768e03

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_65.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSNormConj
import Theorems.hex_91.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_fibreEquiv_fibreMk_f2523032aa5c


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
theorem _root_.solution {X : Scheme.{u}} {L : X.Modules} {p : X}
    (φ : locRing X p →+* ℂ) {U V : X.Opens} (hpU : p ∈ U) (hpV : p ∈ V)
    {e : ((preMod X).obj L).obj (op V)} (he : IsBasisOn ((preMod X).obj L) V e)
    (s : ((preMod X).obj L).obj (op U)) (r : locRing X p) (hr : germM hpU s = r • germM hpV e) :
    fibreEquivComplex φ hpV he (value φ hpU s) = φ r := by
  change (Via.ofComplex φ).symm (fibreEquiv φ hpV he (fibreMk L φ 1 (germM hpU s))) = φ r
  rw [hr, fibreEquiv_fibreMk, mul_one, RingEquiv.symm_apply_apply]
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
