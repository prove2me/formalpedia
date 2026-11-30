-- Prove2me | solution 1 for GlobalTheory.WeightIrred.rho_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:23:40.426173+00:00
-- url     : https://prove2.me/submissions/4a4527f6-db07-40af-a669-e2c75ea0f884

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_17.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LinearIndependentOfCommSmul
import Definitions.hex_7e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceIrreducibleResidue
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_01.hex_fd.Thm_GlobalTheory_ZH_Weights_eStd_swap
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.WeightIrred
open ThetaReal GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
namespace GlobalTheory.WeightIrred
theorem _root_.solution (hodd : Odd S.N) (hmul : ∀ a b, S.ρ a * S.ρ b =
      S.ζ ^ (S.r * S.N * (S.r • eStd S.g _ a b).val * ((S.N + 1) / 2)) • S.ρ (a + b)) (a b : S.Gam) :
    S.ρ a * S.ρ b = (S.ζ ^ (S.r * S.N)) ^ (S.r • eStd S.g _ a b).val • (S.ρ b * S.ρ a) := by
  have hω : IsPrimitiveRoot (S.ζ ^ (S.r * S.N)) (S.r * S.N) :=
    S.prim.pow (pow_pos (NeZero.pos _) 2) (sq _)
  rw [hmul, hmul b a, add_comm b a, smul_smul, _root_.mul_assoc, _root_.mul_assoc (S.r * S.N), pow_mul S.ζ (S.r * S.N),
    pow_mul S.ζ (S.r * S.N) (_ * _), ← pow_add]
  congr 1
  rw [pow_eq_pow_mod _ hω.pow_eq_one, pow_eq_pow_mod (_ + _) hω.pow_eq_one]
  congr 1
  refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
  obtain ⟨m, hm⟩ := hodd
  have h1 : (S.N + 1) / 2 = m + 1 := by omega
  have h2 : ((S.r : ZMod (S.r * S.N)) * (2 * m + 1)) = 0 := by
    have := ZMod.natCast_self (S.r * S.N)
    rw [Nat.cast_mul] at this
    rw [← this]
    congr 1
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (S.r * S.N)) hm.symm
  rw [h1, Weights.eStd_swap _ _ a b]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul, Nat.cast_one]
  linear_combination (eStd S.g _ a b) * h2
end GlobalTheory.WeightIrred
