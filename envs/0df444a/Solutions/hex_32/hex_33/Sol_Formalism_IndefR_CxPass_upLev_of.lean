-- Prove2me | solution 1 for Formalism.IndefR.CxPass.upLev_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:20:55.647831+00:00
-- url     : https://prove2.me/submissions/fb5a6a40-0c7b-4612-9e33-29e931f59ed2

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_e3.hex_4c.Thm_Formalism_IndefR_CxPass_hypR
import Theorems.hex_71.hex_b8.Thm_Formalism_IndefR_CxPass_up_at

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn K G Pl0 T m} {X : CxData A.fam.amb} {P0 : Subgroup G} {ψ0 : P0 →* Kˣ}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)} {Zsc : DefSub A.fam.amb → IndefScale A.fam.base} {s : ℕ}
open LevelOperators
namespace Formalism.IndefR.CxPass
theorem _root_.solution (hok : A.fam.Ok s) (hK : X.KFormR) (hJ : X.JIsoR (cvOf A P0 ψ0 P1 ψ1))
    {gE : Representation ℂ G X.EE} (hU : GUnit A X gE) (hG : GEquiv A X gE)
    (hL0 : LevType A X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) gE false P0 ψ0)
    (hL1 : LevType A X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) gE true P1 ψ1) (b : Bool) :
    X.UpLev (cvOf A P0 ψ0 P1 ψ1) b := by
  have Hs := fun t => hypR hok hK (cvOf A P0 ψ0 P1 ψ1) (fun _ _ _ => rfl) hJ hU hG t
  cases b
  · exact up_at hok Hs P0 ψ0 (fun _ => rfl) hL0
  · exact up_at hok Hs P1 ψ1 (fun _ => rfl) hL1
end Formalism.IndefR.CxPass
