-- Prove2me | solution 1 for GlobalTheory.FlagMod.FlagCover.toRule_mem_secZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:46.249938+00:00
-- url     : https://prove2.me/submissions/0983d110-e0f7-40cf-953a-aee77f6e81be

import Mathlib
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Theorems.hex_8d.hex_aa.Thm_GlobalTheory_FlagMod_FlagCover_val_frMap
import Theorems.hex_f0.hex_3a.Thm_GlobalTheory_FlagMod_FlagCover_val_frBor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AllWt (secZ Weight exOf Psi)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
open GlobalTheory.FlagMod.FlagCover
variable (X : FlagCover Y) {S S' : Type} [CommRing S] [Algebra c.F S] [CommRing S'] [Algebra c.F S']
variable {X} {e : Ix Dw → ℤ}
namespace GlobalTheory.FlagMod.FlagCover
theorem _root_.solution (s : X.SecO e) : toRule s ∈ secZ Xo c e :=
  ⟨fun _ _ _ _ _ h => val_frMap s h, fun _ _ _ _ h => by
    show val s _ = _ * val s _
    convert val_frBor s h⟩
end GlobalTheory.FlagMod.FlagCover
