-- Prove2me | solution 1 for GlobalTheory.T.intersection_of_divisor_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:29:09.753352+00:00
-- url     : https://prove2.me/submissions/a976ce97-526f-44a6-bd0b-2bc56089a6e3

import Mathlib
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionOfDivisorIso
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_e2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionOfDivisorIsoStatement
import Theorems.hex_f9.hex_78.Thm_GlobalTheory_ShFam_GalCarry_Deg_inter_eq_of_divIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (Y Y' : Var F) (Δ : Y.Dv) (Δ' : Y'.Dv) (φ : Y.X ≅ Y'.X) (ψ : Y'.Fn →+* Y.Fn) (u : Y.Fnˣ), DivIso Δ Δ' φ ψ u → Y.inter (fun _ => Δ) = Y'.inter (fun _ => Δ') := by
  first | exact @GlobalTheory.ShFam.GalCarry.Deg.inter_eq_of_divIso | exact GlobalTheory.ShFam.GalCarry.Deg.inter_eq_of_divIso | (intros; apply GlobalTheory.ShFam.GalCarry.Deg.inter_eq_of_divIso <;> assumption)
end _root_.GlobalTheory.T
