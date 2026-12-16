-- Prove2me | solution 2 for GlobalTheory.TwFacVal.mem_of_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:32:59.180894+00:00
-- url     : https://prove2.me/submissions/b17885b7-c9ac-42a3-8d42-2a0f6a95c284

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformizationEndomorphismOfLinear
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_97.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValPowGen
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedTwistedFactorValueAtLatticePoint
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
noncomputable section
open GlobalTheory GlobalTheory.TwFacVal
theorem _root_.solution {X G : Type} [AddCommGroup X] [CommGroup G] (H : Subgroup G) (l : X → G)
    (hl : ∀ a b, l (a + b) * (l a)⁻¹ * (l b)⁻¹ ∈ H) (n j : ℤ) (β ν δ : X) :
    l (β + (n • ν + j • δ)) * (l β * l ν ^ n * l δ ^ j)⁻¹ ∈ H := by
  rw [← QuotientGroup.eq_one_iff]
  have hφ : ∀ a b, ((l (a + b) : G) : G ⧸ H) = (l a : G ⧸ H) * (l b : G ⧸ H) := by
    intro a b
    have := (QuotientGroup.eq_one_iff (l (a + b) * (l a)⁻¹ * (l b)⁻¹)).2 (hl a b)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv, _root_.mul_assoc, ← _root_.mul_inv, mul_inv_eq_one] at this
    exact this
  let f : X →+ Additive (G ⧸ H) := AddMonoidHom.mk' (fun a => Additive.ofMul ((l a : G) : G ⧸ H)) (fun a b => by rw [hφ]; rfl)
  have key : f (β + (n • ν + j • δ)) = f β + (n • f ν + j • f δ) := by
    rw [map_add, map_add, map_zsmul, map_zsmul]
  have key' : ((l (β + (n • ν + j • δ)) : G) : G ⧸ H) = (l β : G ⧸ H) * ((l ν : G ⧸ H) ^ n * (l δ : G ⧸ H) ^ j) := congrArg Additive.toMul key
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, key', mul_inv_eq_one, _root_.mul_assoc]
