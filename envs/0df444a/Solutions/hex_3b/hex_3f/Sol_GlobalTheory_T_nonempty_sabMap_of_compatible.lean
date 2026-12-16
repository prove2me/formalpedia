-- Prove2me | solution 1 for GlobalTheory.T.nonempty_sabMap_of_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:20:30.835565+00:00
-- url     : https://prove2.me/submissions/ed601c9f-37dd-4d4d-8861-ac9959f5687e

import Mathlib
import Definitions.hex_07.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptySabMapOfCompatible
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_4c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptySabMapOfCompatibleStatement
import Theorems.hex_17.hex_3e.Thm_GlobalTheory_TorRef_sabMap_of_gmod_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (X Z : GMod Xo c) (π : Z.X ⟶ X.X), Z.j ≫ π = X.j → π ≫ X.s = Z.s → Nonempty (SABMap Z.t X.t π) := by
  first | exact @GlobalTheory.TorRef.sabMap_of_gmod_map | exact GlobalTheory.TorRef.sabMap_of_gmod_map | (intros; apply GlobalTheory.TorRef.sabMap_of_gmod_map <;> assumption)
end _root_.GlobalTheory.T
