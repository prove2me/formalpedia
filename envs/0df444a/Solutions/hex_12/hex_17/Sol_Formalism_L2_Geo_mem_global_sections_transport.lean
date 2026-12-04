-- Prove2me | solution 1 for Formalism.L2.Geo.mem_global_sections_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:48:06.357074+00:00
-- url     : https://prove2.me/submissions/f5160092-e3ea-48a2-9976-ca460636fab1

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP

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
theorem _root_.solution (G : DV.Geo D.what₂.LL) {Y Y' : G.Var} (hY : Y = Y') {Δ : G.Dv Y} {Δ' : G.Dv Y'}
    (hΔ : HEq Δ Δ') {f : G.Fn Y} (hf : f ∈ G.H0 Y Δ) {f' : G.Fn Y'} (hff : HEq f f') : f' ∈ G.H0 Y' Δ' := by
  subst hY
  obtain rfl := eq_of_heq hΔ
  obtain rfl := eq_of_heq hff
  exact hf
end Formalism.L2.Geo
