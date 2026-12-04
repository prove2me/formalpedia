-- Prove2me | solution 1 for P2M_GlobalTheory_HodgeCoh_to__pairSecMor_ada0deb0a07a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:52:12.899014+00:00
-- url     : https://prove2.me/submissions/75f0882e-c311-4024-b9c7-329d014f716b

import Mathlib
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_34.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapSecEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X X' : Scheme.{0}}
variable {s : X ⟶ Sp k} {s' : X' ⟶ Sp k} {f : X' ⟶ X}
namespace GlobalTheory.HodgeCoh
theorem _root_.solution (hf : f ≫ s = s') (q : ℕ) (p : (Pair f)ᵒᵖ)
    (x : (affSec s q).obj ((pairSnd f).obj p)) :
    letI := algΓ s
    letI := algΓ s'
    sectionsOn.toΓ (Omega s' q) p.unop.1.1.1 ((pairSecMor hf q).τ p x) =
      (Omega s' q).presheaf.map (homOfLE p.unop.2).op
        ((omegaPull hf q).app p.unop.1.2.1 (sectionsOn.toΓ (Omega s q) p.unop.1.2.1 x)) := rfl
end GlobalTheory.HodgeCoh
