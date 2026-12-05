-- Prove2me | solution 1 for GlobalTheory.T.boxMonomialFamily_prod_mem_normBall_of_exponent_lt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:04:53.326581+00:00
-- url     : https://prove2.me/submissions/679122ef-51f1-4c7c-aec0-e32a050ac3f4

import Mathlib
import Definitions.hex_9e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxMonomialFamilyProdMemNormBallOfExponentLt
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_b7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxMonomialFamilyProdMemNormBallOfExponentLtStatement
import Theorems.hex_67.hex_a4.Thm_GlobalTheory_HSNef_BoxProd_prod_mem_Bl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option maxHeartbeats 1000000
theorem solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k), ∀ (P : Pair p) (D : ℕ) (J : Type) (e : J → X.functionField) (x : Fin D → X.functionField) (a b : ℤ) (R : ℝ), 0 ≤ R → (∀ c, boxFam e x c ∈ P.Bl a b R) → ∀ (m : ℕ) (u : Fin m → J) (n : Fin D → ℕ), (∀ i, n i < m) → (∏ l, e (u l)) * ∏ i, x i ^ n i ∈ P.Bl (m * a) (m * b) (R ^ m) := by
  first | exact @GlobalTheory.HSNef.BoxProd.prod_mem_Bl | exact GlobalTheory.HSNef.BoxProd.prod_mem_Bl | (intros; apply GlobalTheory.HSNef.BoxProd.prod_mem_Bl <;> assumption)
