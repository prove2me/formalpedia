-- Prove2me | solution 1 for GlobalTheory.Poinc.exists_sharpOver_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:46.53471+00:00
-- url     : https://prove2.me/submissions/27ed1877-8e38-4e84-acbd-b4f03fc0786f

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
import Definitions.hex_8d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSharpOverField
import Definitions.hex_73.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsE8ThetaPowerOverModuliDomain
import Theorems.hex_a9.hex_b9.Thm_GlobalTheory_Poinc_exists_sharpOver_connected
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc
namespace GlobalTheory.Poinc
theorem _root_.solution : ∀ (g n : ℕ) (F : SFam g n (zetaAway n)) (W : Matrix (Fin 8) (Fin 8) ℤ), IsE8 W → ∀ (R : Type) [CommRing R] [IsDomain R] (u : Sp R ⟶ F.X), ∃ P : PolAV (Sp R), SharpOver F W P u := by
  intro g n F W hW R _ _ u
  haveI : ConnectedSpace (Sp R) := by
    change ConnectedSpace (PrimeSpectrum R)
    infer_instance
  exact exists_sharpOver_connected F W hW u
end GlobalTheory.Poinc
