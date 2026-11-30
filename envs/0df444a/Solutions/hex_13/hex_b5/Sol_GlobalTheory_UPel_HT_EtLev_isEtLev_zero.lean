-- Prove2me | solution 1 for GlobalTheory.UPel.HT.EtLev.isEtLev_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:42:52.434757+00:00
-- url     : https://prove2.me/submissions/56f2a00d-7c17-4c82-a22c-c589d941b76e

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtLevZero
import Theorems.hex_c4.hex_12.Thm_GlobalTheory_UPel_HT_EtLev_wSub_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {S : Scheme.{0}}
namespace GlobalTheory.UPel.HT.EtLev
theorem _root_.solution {b : Base D R} {N : ℕ} {s : S ⟶ Sp R} (o : Obj b N s) (w0 : Ideal (𝓞 D.F)) :
    IsEtLev o w0 0 (fun _ => 1) := by
  refine ⟨fun _ _ => (mul_one 1).symm, fun c x => ?_, fun _ _ => rfl, ?_⟩
  · haveI := o.act.hom c
    exact (MonObj.one_comp _).symm
  intro k _ _ x
  refine ⟨fun y _ => by rw [wSub_zero]; trivial, fun g hg => ⟨0, ?_⟩⟩
  have := hg 1 (by simp)
  rw [map_one, o.act.one, Category.comp_id] at this
  rw [this, MonObj.comp_one]
end GlobalTheory.UPel.HT.EtLev
