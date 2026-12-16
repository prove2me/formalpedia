-- Prove2me | solution 1 for GlobalTheory.SpreadTorSection.powChar_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:43:17.578012+00:00
-- url     : https://prove2.me/submissions/5f825fae-8781-46f6-a0b0-b84f06da08b5

import Mathlib
import Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
import Definitions.hex_69.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionSectionEqPulledTraitPointField
import Definitions.hex_f5.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointSectionAlongSpreadingTrait
import Theorems.hex_0b.hex_5e.Thm_GlobalTheory_SpreadTorSection_powChar_apply
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Sep.Spz Classical
noncomputable section
open GlobalTheory GlobalTheory.SpreadTorSection
namespace GlobalTheory.SpreadTorSection
theorem _root_.solution {o K X : Type} [CommRing o] [Field K] [AddCommGroup X] (g : o →+* K) (u : oˣ)
    (c : X →+ ℤ) (χ : Multiplicative X) :
    ((powChar (Units.map g.toMonoidHom u) c χ : Kˣ) : K) = g u ^ c (Multiplicative.toAdd χ) := by
  rw [powChar_apply, Units.val_zpow_eq_zpow_val]; rfl
end GlobalTheory.SpreadTorSection
