-- Prove2me | solution 1 for GlobalTheory.UPoinc.UIsLabW.uIsLab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:09:47.698379+00:00
-- url     : https://prove2.me/submissions/f6df2cad-bebd-4ae0-90d7-fb2ef254e02a

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac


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
namespace UIsLabW
theorem _root_.solution {X : USetup C} {wi : UWit X} {p : ℕ} [Fact p.Prime] {z : X.M.Z} {ct : UCTrait X p z}
    {yy : X.S.Gam →+ ModN (X.S.r * X.S.N) ct.T.P.D.toPre.X} (h : UIsLabW X wi ct yy) : UIsLab X ct yy := by
  obtain ⟨c₀, hc, R', fg, frac, hth, hev, ρ', u', h₁, h₂, h₃, h₄, G, _, α, β, h₅, h₆, h₇, -, h₈⟩ := h
  exact ⟨c₀, hc, R', fg, frac, hth, hev, ρ', u', h₁, h₂, h₃, h₄, G, _, α, β, h₅, h₆, h₇, h₈⟩
end UIsLabW
end GlobalTheory.UPoinc
