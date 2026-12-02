-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.isNormOfVal_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:42:12.73089+00:00
-- url     : https://prove2.me/submissions/711c70dc-81b1-48d3-94e4-794c03ad1fee

import Mathlib
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_6f.hex_f9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ReadsRootsFinZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
open MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj (Rul Ix ex sec ramOverZ)
open GlobalTheory.CompanionTheory.Ar.Ref (pjSys UnifAll)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (D.p + D.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y S RM Fx}
namespace GlobalTheory.CompanionTheory.Ar.Small
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) (e : ℕ) {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    IsNormOfVal p e ⊤ r x ↔ x = 0 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  constructor
  · intro h
    refine le_antisymm ?_ hx
    have h1 : Filter.Tendsto (fun s : ℝ => (p : ℝ) ^ (-s) * r) Filter.atTop (nhds (0 * r)) :=
      ((tendsto_rpow_atBot_of_base_gt_one _ hp').comp Filter.tendsto_neg_atTop_atBot).mul_const r
    rw [zero_mul] at h1
    exact ge_of_tendsto' h1 fun s => (h s).2 le_top
  · rintro rfl s
    exact ⟨fun h => absurd (top_le_iff.1 h) (EReal.coe_ne_top _), fun _ => by positivity⟩
end GlobalTheory.CompanionTheory.Ar.Small
