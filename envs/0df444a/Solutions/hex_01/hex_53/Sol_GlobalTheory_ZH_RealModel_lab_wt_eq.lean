-- Prove2me | solution 1 for GlobalTheory.ZH.RealModel.lab_wt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:34:04.336606+00:00
-- url     : https://prove2.me/submissions/64126338-6e7c-4b47-9278-0849693e31a4

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out Classical
open GlobalTheory.ZH.RealModel
open Inh
variable (B : Scheme.{0})
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {S : ThetaSys o Ω} (ρ : S.Real)
variable {ρ} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
namespace GlobalTheory.ZH.RealModel
theorem _root_.solution (l : u.Lab) (α : u.D.toPre.X) : ∃ x : S.Gam, ∀ t : S.perp l.yy.ker,
    l.wt α t = ZMod.castHom (dvd_mul_left S.N S.r) (ZMod S.N) (eStd S.g _ t x) := by
  obtain ⟨x, hx⟩ := l.yy_onto (QuotientAddGroup.mk α)
  exact ⟨x, l.wt_eq x α hx⟩
end GlobalTheory.ZH.RealModel
