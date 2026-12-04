-- Prove2me | solution 1 for Formalism.L2.Geo.inPW_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:48:29.656806+00:00
-- url     : https://prove2.me/submissions/fb0f9099-2193-49a3-a51f-6556a41174ec

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
namespace Formalism.L2.Geo
theorem _root_.solution (p : ℕ) [Fact p.Prime] (b : WittVector p (AlgebraicClosure (ZMod p))) :
    InPW p (algebraMap _ (DV.KW p) b) ↔ b.coeff 0 = 0 := by
  constructor
  · rintro ⟨b', hb', h0⟩
    obtain rfl := IsFractionRing.injective (WittVector p (AlgebraicClosure (ZMod p))) (DV.KW p) hb'
    exact h0
  · intro h
    exact ⟨b, rfl, h⟩
end Formalism.L2.Geo
