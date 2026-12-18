-- Prove2me | solution 1 for GlobalTheory.T.valuation_bound_matrix_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:34:29.845929+00:00
-- url     : https://prove2.me/submissions/f43de6c0-987e-4714-88e0-7936b151b359

import Mathlib
import Definitions.hex_f2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundMatrixEntries
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_eb.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundMatrixEntriesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_42.hex_ea.Thm_GlobalTheory_TriFrame_exists_gl_upperTri_of_matNorm
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] (ι : Type) (C : ι → Type) [∀ t, NontriviallyNormedField (C t)] [∀ t, IsUltrametricDist (C t)] (θ : ∀ t, K →+* C t), (∀ t a, ‖θ t (algebraMap R K a)‖ ≤ 1) → (∀ κ : K, (∀ t, ‖θ t κ‖ ≤ 1) → ∃ a, algebraMap R K a = κ) → (∃ t, ∀ a ∈ maximalIdeal R, ‖θ t (algebraMap R K a)‖ < 1) → ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) K) (ρ : Fin r → K), (∀ t i, ‖θ t (ρ i)‖ * matNorm (M.map (θ t)) i = 1) → ∃ P : GL (Fin r) R, (∀ l j, j < l → ((P : Matrix (Fin r) (Fin r) R).map (algebraMap R K) * M) l j = 0) ∧ ∀ j, ((P : Matrix (Fin r) (Fin r) R).map (algebraMap R K) * M) j j * ρ j = 1 := by
  first | exact @GlobalTheory.TriFrame.exists_gl_upperTri_of_matNorm | exact GlobalTheory.TriFrame.exists_gl_upperTri_of_matNorm | (intros; apply GlobalTheory.TriFrame.exists_gl_upperTri_of_matNorm <;> assumption)
end _root_.GlobalTheory.T
