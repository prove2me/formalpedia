-- Prove2me | solution 1 for GlobalTheory.T.diag_ne_zero_of_triangular_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:43:01.991997+00:00
-- url     : https://prove2.me/submissions/42230553-1e8a-4714-91eb-a036d9435c17

import Mathlib
import Definitions.hex_46.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagNeZeroOfTriangularIndependent
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagNeZeroOfTriangularIndependentStatement
import Theorems.hex_0d.hex_b6.Thm_GlobalTheory_FlagEmb_tri_diag_ne_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T : Type) (m : T → ℕ) (K : Type) [Field K] (ι : Type) (c c' : Let m → ι → K) (d : Let m → K), (∀ τ, LinearIndependent K fun j : Fin (m τ) => c' ⟨τ, j⟩) → Tri c c' d → ∀ z, d z ≠ 0 := by
  first | exact @GlobalTheory.FlagEmb.tri_diag_ne_zero | exact GlobalTheory.FlagEmb.tri_diag_ne_zero | (intros; apply GlobalTheory.FlagEmb.tri_diag_ne_zero <;> assumption)
end _root_.GlobalTheory.T
