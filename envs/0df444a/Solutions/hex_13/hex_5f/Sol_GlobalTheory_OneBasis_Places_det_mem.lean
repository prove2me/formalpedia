-- Prove2me | solution 1 for GlobalTheory.OneBasis.Places.det_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:11:28.123165+00:00
-- url     : https://prove2.me/submissions/51b66b91-ea0a-4f99-978b-887a2efd7b2b

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_3c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMatrixBasisAllPlacesTorsionDet
import Theorems.hex_57.hex_25.Thm_GlobalTheory_OneBasis_Places_exists_lift
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.Places
namespace GlobalTheory.OneBasis.Places
theorem _root_.solution {F : Type} [Field F] (O : ValuationSubring F) {r : ℕ} (A : Matrix (Fin r) (Fin r) F)
    (h : ∀ i j, A i j ∈ O) : O.valuation A.det ≤ 1 := by
  obtain ⟨A', rfl⟩ := exists_lift O A h
  rw [O.valuation_le_one_iff, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (A'.det).2
end GlobalTheory.OneBasis.Places
