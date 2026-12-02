-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.readsRootsFin_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:43:28.52753+00:00
-- url     : https://prove2.me/submissions/d9807399-86ad-4a97-956a-b3b3dc50a887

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
theorem _root_.solution {p : ℕ} [Fact p.Prime] {z : (Σ k, RM.ι k) → PadicAlgCl p} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0)
    {t : Ix D → ℝ} (ht : ∀ j, 0 < t j) :
    ReadsRootsFin Or z t 0 ↔ ∀ ρ : RootIx D, ∃ w : PadicAlgCl p, HasVal RM.y (RM.xdeg ρ) (Or.e ρ)⁻¹ z w ∧
      ‖w‖ = t (rootFrameIx D ρ) ^ HodgeCpt.rootSgn D ρ * supMet (RM.xdeg ρ) z := by
  refine forall_congr' fun ρ => exists_congr fun w => and_congr_right fun _ => ?_
  have hs : 0 < supMet (RM.xdeg ρ) z := Finset.prod_pos fun k _ => zpow_pos (norm_pos_iff.2 fun h => by
    obtain ⟨i, hi⟩ := hz k
    exact hi (congrFun h i)) _
  have htt : 0 < t (rootFrameIx D ρ) ^ HodgeCpt.rootSgn D ρ := zpow_pos (ht _) _
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero]
  constructor
  · rintro ⟨hw, h⟩
    have := Real.log_injOn_pos hs (div_pos (norm_pos_iff.2 hw) htt) h
    rw [this]
    field_simp
  · intro h
    refine ⟨norm_pos_iff.1 (h ▸ mul_pos htt hs), ?_⟩
    rw [h, mul_div_cancel_left₀ _ htt.ne']
end GlobalTheory.CompanionTheory.Ar.Small
