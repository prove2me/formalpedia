-- Prove2me | Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsBoundedByPowerOfAtLeastTwoInvD4ep0
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsBoundedByPowerOfAtLeastTwoInvD4ep0
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:00:28.462865+00:00
-- url     : https://prove2.me/theorems/32402800-b1ff-46d1-bcf7-66eba47781e0
-- title:
--   Is Bounded By Power Of At Least Two Inv D4ep0
-- statement:
--   Definitions and structural lemmas for Is Bounded By Power Of At Least Two Inv D4ep0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsBoundedByPowerOfAtLeastTwoInvD4ep0.lean

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
namespace GlobalTheory.SplitConst
def PB (X : ℝ) (k : ℕ) (a : ℝ) : Prop := 2 ≤ X ∧ 0 ≤ a ∧ a ≤ X ^ k
variable {X a b : ℝ} {i j : ℕ}
theorem PB.of_le (h : PB X i a) (hb : 0 ≤ b) (hba : b ≤ a) : PB X i b := ⟨h.1, hb, hba.trans h.2.2⟩
theorem PB.log (h : PB X i a) (ha : 1 ≤ a) : PB X i (Real.log a) :=
  h.of_le (Real.log_nonneg ha) (by linarith [Real.log_le_sub_one_of_pos (show 0 < a by linarith)])
end GlobalTheory.SplitConst


