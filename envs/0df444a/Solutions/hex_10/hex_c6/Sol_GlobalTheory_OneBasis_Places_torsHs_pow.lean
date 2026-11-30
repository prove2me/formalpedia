-- Prove2me | solution 1 for GlobalTheory.OneBasis.Places.torsHs_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:13:56.397054+00:00
-- url     : https://prove2.me/submissions/ea3931e8-8501-4993-870f-a65835afba49

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_3c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMatrixBasisAllPlacesTorsionDet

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
theorem _root_.solution {K : Type} [Field K] {r : ℕ} (T : Tab K r) (O : ValuationSubring K) (k : ℕ) {h : T.Pt}
    (hh : h ∈ torsHs T O k) : h ^ k = 1 := by
  have : torsHs T O k ≤ (powMonoidHom k : T.Pt →* T.Pt).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨x, c, -, hx, -, rfl⟩
    change (x ^ k) ^ k = 1
    rw [← pow_mul, ← sq, hx]
  exact this hh
end GlobalTheory.OneBasis.Places
