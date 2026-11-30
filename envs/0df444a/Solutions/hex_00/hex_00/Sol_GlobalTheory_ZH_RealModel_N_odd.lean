-- Prove2me | solution 1 for GlobalTheory.ZH.RealModel.N_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:32:50.405669+00:00
-- url     : https://prove2.me/submissions/442e2d7a-4c30-4d16-968c-2e163e1a55b0

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out Classical
open GlobalTheory.ZH.RealModel
open Inh
variable (B : Scheme.{0})
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {S : ThetaSys o Ω} (ρ : S.Real)
namespace GlobalTheory.ZH.RealModel
theorem _root_.solution (ρ : S.Real) : Odd S.N ∧ 81 ≤ S.N := by
  refine ⟨ρ.N_eq ▸ (ρ.n_odd.pow).pow, ?_⟩
  have h3 : 3 ≤ ρ.n := by
    have := ρ.n_prime.two_le
    obtain ⟨t, ht⟩ := ρ.n_odd
    omega
  have h9 : 9 ≤ ρ.n ^ ρ.k :=
    le_trans (Nat.pow_le_pow_left h3 2) (Nat.pow_le_pow_right (by omega) ρ.two_le)
  rw [ρ.N_eq]; exact Nat.pow_le_pow_left h9 2
end GlobalTheory.ZH.RealModel
