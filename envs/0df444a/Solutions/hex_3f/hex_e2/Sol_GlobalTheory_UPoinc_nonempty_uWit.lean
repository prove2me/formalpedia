-- Prove2me | solution 1 for GlobalTheory.UPoinc.nonempty_uWit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:45:11.868098+00:00
-- url     : https://prove2.me/submissions/c0be7782-998f-469e-9f66-78a743d825d4

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Theorems.hex_a8.hex_10.Thm_P2M_GlobalTheory_UPoinc_USetup_pulled_u__ca7e19295d2e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {cf : Coeff l} {C : UCompact Xo cf}
attribute [instance] UWit.grp
namespace GlobalTheory.UPoinc
theorem _root_.solution (X : USetup C) : Nonempty (UWit X) := by
  obtain ⟨G, _, α, β, hα, hβ, hL⟩ := X.pulled_uΩ
  exact ⟨{ G := G, α := α, β := β, hα := hα, hβ := hβ, hL := hL }⟩
end GlobalTheory.UPoinc
