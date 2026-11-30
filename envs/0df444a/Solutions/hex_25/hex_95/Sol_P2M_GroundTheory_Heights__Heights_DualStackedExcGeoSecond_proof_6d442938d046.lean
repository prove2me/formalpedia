-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcGeoSecond_proof_6d442938d046
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:41:33.548167+00:00
-- url     : https://prove2.me/submissions/6d8213d9-3e42-4863-91a6-c4d1187022dd

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_b8.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoSecond
import Theorems.hex_0e.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_charOf_linPrime_73c1133c5442
import Theorems.hex_fa.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_length_mul_log_1f25c0efbb02
import Theorems.hex_ec.hex_16.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_geoNum_linPrime_613b46b72998

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
noncomputable section
open StackedExceptionalSecondGeometric
namespace GroundTheory.Heights₂.Heights
namespace DualStackedExcGeoSecond
theorem _root_.solution (hLin : DualStackedExcLinear.Statement) (hCut : LinPrimeCut.Statement)
    (hBase : LinPrimeBase.Statement) : DualStackedExcGeoSecond.Statement := by
  intro K _ _ i F F' T _ _ b b' a hi hlt hcov hab E hE
  obtain ⟨k, _, _, α, M, hα, hM, rfl, hcard⟩ := hLin K i F F' T b b' a hi hlt hcov hab E hE
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, geoNum_linPrime hCut hBase n α M hα hM, charOf_linPrime, ← hcard,
    ← Nat.card_eq_fintype_card, ← length_mul_log]
  push_cast
  rfl
end DualStackedExcGeoSecond
end GroundTheory.Heights₂.Heights
