-- Prove2me | solution 1 for GlobalTheory.UPoinc.ClassCore.cm_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:08:32.801127+00:00
-- url     : https://prove2.me/submissions/2264e89d-5c96-40f9-a207-5603f53408b6

import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_aa.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassSumsDeeperLevelGeometricCoreStatement
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_31.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassSumsDeeperLevelIntegralClosure
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ClassCore
namespace GlobalTheory.UPoinc.ClassCore
theorem _root_.solution {X : Type} [AddCommGroup X] {N : ℕ} {x y z : X} (h : CongMod N x y) (h' : CongMod N y z) :
    CongMod N x z := by
  obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨w' + w, by rw [smul_add, add_assoc]⟩
end GlobalTheory.UPoinc.ClassCore
