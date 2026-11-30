-- Prove2me | solution 1 for GlobalTheory.LevelGroup.Twist.lowers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:13:57.330925+00:00
-- url     : https://prove2.me/submissions/500e282a-68e1-4ce7-a903-144de8c7b1a0

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NsmulMemSmulTop
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_b3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TateIsoDifferBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_3e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliRepOfBase
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_b8.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjRigidClosed
import Definitions.hex_9c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTwistOfLowers
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_LevelGroup_pow_left_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.LevelGroup
open GlobalTheory.LevelFibre GlobalTheory.Moduli.LevelAction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l l₂ : Level H} (Xo : Moduli D l₂) (jK : KA l →+* KA l₂)
variable {Xo jK}
namespace GlobalTheory.LevelGroup
namespace Twist
theorem _root_.solution {g : Sim D} {σ : KA l₂ →+* KA l₂} {f : Xo.X ⟶ Xo.X} (h : Twist Xo jK g σ f)
    (ν : SABMap Xo.univ.t Xo.univ.t f)
    (a : ∀ a, (Xo.univ.eta (g.f l₂.M a)).left ≫ ν.φ = f ≫ (Xo.univ.eta a).left)
    (b : ∀ a, (Xo.univ.etaA (g.f l₂.A a)).left ≫ ν.φ = f ≫ (Xo.univ.etaA a).left) :
    Lowers l Xo.univ (fun x => Xo.univ.eta x ^ (l₂.M / l.M)) (fun x => Xo.univ.etaA x ^ (l₂.A / l.A)) f ν.φ :=
  ⟨fun x => by
    have := pow_left_comp ν (a x) (l₂.M / l.M)
    rw [h.lowM] at this
    exact this, fun x => by
    have := pow_left_comp ν (b x) (l₂.A / l.A)
    rw [h.lowA] at this
    exact this⟩
end Twist
end GlobalTheory.LevelGroup
