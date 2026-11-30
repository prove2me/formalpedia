-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Alg.Iso2.resHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:23:39.282369+00:00
-- url     : https://prove2.me/submissions/05f6d12f-b9ad-4b01-8afd-b05b3a29247a

import Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
import Definitions.hex_ac.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_RestrictionHomomorphisms_ResHomApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg PositivityTheory.RgUd.T.Alg.Iso2
variable {k : Type} [Field k] [CharZero k]
variable {n : ℕ} {R : Type} [CommRing R] [Algebra k R]
namespace PositivityTheory.RgUd.T.Alg.Iso2
theorem _root_.solution (ρ : R →ₐ[k] Module.End k (Fin n → k)) (e r : R) (x : LinearMap.range (ρ e)) :
    ((resHom ρ e r x : LinearMap.range (ρ e)) : Fin n → k) = ρ r x := rfl
end PositivityTheory.RgUd.T.Alg.Iso2
