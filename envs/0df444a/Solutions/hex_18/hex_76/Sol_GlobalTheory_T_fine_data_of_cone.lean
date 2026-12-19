-- Prove2me | solution 1 for GlobalTheory.T.fine_data_of_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:30:34.074199+00:00
-- url     : https://prove2.me/submissions/fb376e4e-21ef-4d5e-b6fb-c17a70356adb

import Mathlib
import Definitions.hex_43.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FineDataOfCone
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_f6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FineDataOfConeStatement
import Theorems.hex_e4.hex_8d.Thm_GlobalTheory_TorRef_fineData_of_inCone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R]
    [IsLocalRing R] (t : SAB H (Sp R)) (P : PELUnif (maximalIdeal R) t) (m N : ℕ)
    (γ : Fin m → LinearMap.BilinForm ℤ P.D.toPre.X), IsCN R → P.TorsionIso → InCone P.D.toPre γ → IsFine N γ →
    FineData P.D.toPre N := by
  first | exact @GlobalTheory.TorRef.fineData_of_inCone | exact GlobalTheory.TorRef.fineData_of_inCone | (intros; apply GlobalTheory.TorRef.fineData_of_inCone <;> assumption)
end _root_.GlobalTheory.T
