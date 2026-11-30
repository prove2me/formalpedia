-- Prove2me | Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:06:31.311169+00:00
-- url     : https://prove2.me/theorems/cfc22708-4f19-43ad-b7e7-0b5bbedee858
-- title:
--   Framed Points Lift To Level Cover
-- statement:
--   Definitions and structural lemmas for Framed Points Lift To Level Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FramedPointsLiftToLevelCover.lean

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
namespace FrameLift
section Germs
open TopologicalSpace
variable {A A₂ Y Y' Y₂ B : Scheme.{0}}
abbrev LOne (L : LB A) (q : Y ⟶ A) : LB Y := LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => 1)
abbrev ch (L : LB A) (q : Y ⟶ A) (i : L.ι) : Y.Opens := (LOne L q).U (fun _ => i)
def sv {L : LB A} {q : Y ⟶ A} (s : LB.Sec (LOne L q)) {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) (i : L.ι) :
    Z.presheaf.stalk z := gs r z (ch L q i) (s.f fun _ => i)
variable {L : LB A} {L₂ : LB A₂} {φ : A₂ ⟶ A}
def Rel (w : LB.Iso L₂ (L.pull φ)) {q₂ : Y₂ ⟶ A₂} {q : Y ⟶ A} (p : Y₂ ⟶ Y) (s₂ : LB.Sec (LOne L₂ q₂))
    (s : LB.Sec (LOne L q)) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ Y₂) (z : Z) i j, φ (q₂ (r z)) ∈ L.U i → q₂ (r z) ∈ L₂.U j →
    sv s (r ≫ p) z i = (gw w (r ≫ q₂) z i j).val * sv s₂ r z j
end Germs
section Points
variable {X X₂ Z : Scheme.{0}} {G : Over X} {G₂ : Over X₂} [GrpObj G] [GrpObj G₂] {f : X₂ ⟶ X}
  {φ : G₂.left ⟶ G.left}
end Points
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Level H}
  {Xo : Moduli Dw l} {Xo₂ : Moduli Dw l₂} {r : Xo₂.X ⟶ Xo.X} (m : SABMap Xo₂.univ.t Xo.univ.t r)
  {S : Type} [CommRing S] {x₂ : Sp S ⟶ Xo₂.X} {x : Sp S ⟶ Xo.X}
section Over
variable {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n)
def IsRig (w : LB.Iso d.Xo₂.univ.t.PP.L (Xo.univ.t.PP.L.pull d.m.φ)) : Prop :=
  w.IsGen ∧ LB.Gen.Maps (LB.linCombIso w (K := PUnit) (fun _ => eSec d.Xo₂.univ.t.G) (fun _ => 1))
    d.Xo₂.univ.t.PP.rig (d.m.cm.rigPull Xo.univ.t.PP.L Xo.univ.t.PP.rig)
end Over
end FrameLift
end GlobalTheory


