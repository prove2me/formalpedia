-- Prove2me | Definitions.hex_00.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleObstructionZeroOfRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleObstructionZeroOfRestriction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:48:06.47814+00:00
-- url     : https://prove2.me/theorems/00930a20-0743-54fa-b0d3-a09162b054b5
-- title:
--   Line Bundle Obstruction Zero Of Restriction
-- statement:
--   Definitions and structural lemmas for Line Bundle Obstruction Zero Of Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleObstructionZeroOfRestriction.lean

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
import Definitions.hex_7e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResPullURes
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LBObsZero
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {X₀ : Scheme.{0}}
  {s₀ : X₀ ⟶ Sp R₀} {S : Sys I π s₀} {X : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X}
def PCh (P : S.Presents s i) (L : LB X) : Type :=
  {p : X₀.affineOpens × L.ι // GlobalTheory.PresCharts.chartOpen P (Opposite.op p.1) ≤ L.U p.2}
instance (P : S.Presents s i) (L : LB X) : Preorder (PCh P L) := Preorder.lift fun p ↦ OrderDual.toDual p.1.1.1
def pG (P : S.Presents s i) (L : LB X) : PCh P L ⥤ AffOp X₀ where
  obj p := Opposite.op p.1.1
  map a := (homOfLE (leOfHom a)).op
theorem isAffineOpen_chartOpen (P : S.Presents s i) (T : AffOp X₀) :
    IsAffineOpen (GlobalTheory.PresCharts.chartOpen P T) := by
  haveI := P.isOpen T
  unfold GlobalTheory.PresCharts.chartOpen
  exact isAffineOpen_opensRange _
def pH (P : S.Presents s i) (L : LB X) : PCh P L ⥤ GlobalTheory.LBObs.Model.Ch L where
  obj p := ⟨(⟨GlobalTheory.PresCharts.chartOpen P (Opposite.op p.1.1), isAffineOpen_chartOpen P _⟩, p.1.2), p.2⟩
  map {p q} a := homOfLE (GlobalTheory.PresCharts.chartOpen_le P ((pG P L).map a))
end GlobalTheory.LBObsZero


