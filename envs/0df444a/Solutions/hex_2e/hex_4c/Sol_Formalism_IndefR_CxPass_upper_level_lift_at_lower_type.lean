-- Prove2me | solution 1 for Formalism.IndefR.CxPass.upper_level_lift_at_lower_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:33:25.718907+00:00
-- url     : https://prove2.me/submissions/36aa65ed-139e-463b-865d-5ac96274c0f4

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
import Theorems.hex_f2.hex_90.Thm_Formalism_IndefR_CxPass_lift_hypotheses_of_unitary
import Theorems.hex_1a.hex_7a.Thm_Formalism_IndefR_CxPass_lift_ascent_at_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3} {P0 : Subgroup G} {ψ0 : P0 →* Kˣ}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)} {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3} {s : ℕ}
open LevelOperators
namespace Formalism.IndefR.CxPass
theorem _root_.solution (hok : A3.fam3.Ok3 s) (hK : X.KFormL) (hJ : X.JIsoL (cvOf3 A3 P0 ψ0 P1 ψ1))
    {gW : ∀ j, Representation ℂ G (X.W j)} (hU : LiftActionUnitary X gW) (hG : LiftGroupEquivariance A3 X gW)
    (hL0 : LevelTypeOfLifts A3 X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) gW false P0 ψ0) :
    X.UpLevL (cvOf3 A3 P0 ψ0 P1 ψ1) false := by
  have Hs := fun j t => lift_hypotheses_of_unitary hok hK (cvOf3 A3 P0 ψ0 P1 ψ1) (fun _ _ _ _ => rfl) hJ hU hG j t
  exact lift_ascent_at_level hok Hs P0 ψ0 (fun _ _ => rfl) hL0
end Formalism.IndefR.CxPass
