-- Prove2me | solution 2 for GlobalTheory.T.rat_linearIndependent_coords_of_real_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:40:06.55922+00:00
-- url     : https://prove2.me/submissions/ac674cab-db0a-4f98-b66a-8bd206332fac

import Mathlib
import Definitions.hex_66.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatLinearIndependentCoordsOfRealIndependent
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatLinearIndependentCoordsOfRealIndependentStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_77.hex_90.Thm_GlobalTheory_rowsInd_rat_of_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g r r₀ : ℕ) (lam : Fin r → Fin g → ℂ) (u : Fin r₀ → Fin g → ℂ) (A : Fin r₀ → Fin r → ℤ), LinearIndependent ℝ u → (∀ i, u i = ∑ m, A i m • lam m) → LinearIndependent ℚ (fun i j => (A i j : ℚ)) := by
  first | exact @GlobalTheory.rowsInd_rat_of_real | exact GlobalTheory.rowsInd_rat_of_real | (intros; apply GlobalTheory.rowsInd_rat_of_real <;> assumption)
end _root_.GlobalTheory.T
