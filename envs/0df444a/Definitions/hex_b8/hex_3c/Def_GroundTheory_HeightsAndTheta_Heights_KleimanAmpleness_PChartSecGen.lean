-- Prove2me | Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T00:08:07.800112+00:00
-- url     : https://prove2.me/theorems/b83c3b0f-2a7b-5360-9d86-270d39a53892
-- title:
--   PChart Sec Gen
-- statement:
--   Definitions and structural lemmas for PChart Sec Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
section Loc
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
end Loc
section Charts
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
theorem xProd_div_pow_mem (I : Kleiman.Chart x) (i : Fin (N + 1)) :
    Kleiman.xProd I / x i ^ I.1.card ∈ ReciprocityTheory.ChartRestriction.G.Geo.chartRing S x i := by
  have key : Kleiman.xProd I / x i ^ I.1.card = ∏ j ∈ I.1, x j / x i := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Kleiman.xProd]
  rw [key]
  exact prod_mem fun j _ => ReciprocityTheory.ChartRestriction.G.Geo.div_mem_chartRing x i j
end Charts
section Model
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω]
  {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
end Model
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


