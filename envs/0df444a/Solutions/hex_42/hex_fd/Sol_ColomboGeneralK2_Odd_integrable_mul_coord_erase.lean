-- Prove2me | solution 1 for ColomboGeneralK2.Odd.integrable_mul_coord_erase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:27:14.252929+00:00
-- url     : https://prove2.me/submissions/d54ac5f6-6e72-45c5-8b80-f24a3ba2904d

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} (h : Fin (n + 1))
    [SigmaFinite mu]
    {f : X → Real} {g : (Fin n → X) → Real}
    (hf : Integrable f mu)
    (hg : Integrable g (Measure.pi fun _ : Fin n ↦ mu)) :
    Integrable
      (fun t : Fin (n + 1) → X ↦
        f (t h) * g (fun q ↦ t (h.succAbove q)))
      (Measure.pi fun _ : Fin (n + 1) ↦ mu) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) h
  have hp : Integrable (fun z : X × (Fin n → X) ↦ f z.1 * g z.2)
      (mu.prod (Measure.pi fun _ : Fin n ↦ mu)) :=
    hf.mul_prod hg
  have hc := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ mu) h).integrable_comp_of_integrable hp
  change Integrable ((fun z : X × (Fin n → X) ↦ f z.1 * g z.2) ∘ e)
    (Measure.pi fun _ : Fin (n + 1) ↦ mu)
  exact hc
end ColomboGeneralK2.Odd
