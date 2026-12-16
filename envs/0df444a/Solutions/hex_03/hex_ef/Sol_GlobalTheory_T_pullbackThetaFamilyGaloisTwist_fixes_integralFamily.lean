-- Prove2me | solution 1 for GlobalTheory.T.pullbackThetaFamilyGaloisTwist_fixes_integralFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:33:47.10577+00:00
-- url     : https://prove2.me/submissions/666d6499-39e5-4878-be3d-73a57793754e

import Mathlib
import Definitions.hex_1e.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistFixesIntegralFamil
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistFixesIntegralFamilStatement
import Theorems.hex_1b.hex_a7.Thm_GlobalTheory_Mum_Conj_famTw_eq_of_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegPre R) (N : ℕ) (σ : Kb R →ₐ[FractionRing R] Kb R) (F₀ : IntFam I D N) (s : Fam D (Kb R) N), F₀.Over s → famTw D N σ s = s := by
  first | exact @GlobalTheory.Mum.Conj.famTw_eq_of_over | exact GlobalTheory.Mum.Conj.famTw_eq_of_over | (intros; apply GlobalTheory.Mum.Conj.famTw_eq_of_over <;> assumption)
end _root_.GlobalTheory.T
