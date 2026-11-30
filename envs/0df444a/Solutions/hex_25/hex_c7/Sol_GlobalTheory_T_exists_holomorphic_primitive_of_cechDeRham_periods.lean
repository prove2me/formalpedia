-- Prove2me | solution 1 for GlobalTheory.T.exists_holomorphic_primitive_of_cechDeRham_periods
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:47:03.175693+00:00
-- url     : https://prove2.me/submissions/dff9b93d-ae98-44ea-afdd-cdaee77cc0b4

import Mathlib
import Definitions.hex_14.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicPrimitiveOfCechDeRhamPeriods
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_86.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicPrimitiveOfCechDeRhamPeriodsStatement
import Theorems.hex_d4.hex_1a.Thm_GlobalTheory_CechPer_exists_prim_of_isPer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), ∀ x q, IsPer u.ex u.Λ x q → ∀ c, Hyp1.mk _ c = x → ∃ h, IsPrim u.ex c h ∧ ∀ (U : A.left.affineOpens) (l : u.Λ), ∀ z ∈ pre u.ex U.1, h U (z + l) = h U z + q l := by
  first | exact @GlobalTheory.CechPer.exists_prim_of_isPer | exact GlobalTheory.CechPer.exists_prim_of_isPer | (intros; apply GlobalTheory.CechPer.exists_prim_of_isPer <;> assumption)
end _root_.GlobalTheory.T
