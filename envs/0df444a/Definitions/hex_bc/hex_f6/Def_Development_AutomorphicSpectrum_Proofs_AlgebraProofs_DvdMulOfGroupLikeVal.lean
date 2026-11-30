-- Prove2me | Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:26:07.280649+00:00
-- url     : https://prove2.me/theorems/bcf66946-4099-5630-8df8-f4c722cc4ad6
-- title:
--   Dvd Mul Of Group Like Val
-- statement:
--   Definitions and structural lemmas for Dvd Mul Of Group Like Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DvdMulOfGroupLikeVal.lean

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Definitions.hex_aa.hex_66.Def_ReciprocityTheory_DualLattices_BlockOneMulMulBlockOne
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_GroupLikeDerivation_exists_isGroupLikeElem
import Theorems.hex_b8.hex_f0.Thm_GlobalTheory_GroupLikeDerivation_inlHom_mul_inrHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDiv
open GlobalTheory.GroupLikeDerivation (extProd extProd_tmul inlHom inrHom mulHom extendHom inlHom_mul_inrHom
  exists_isGroupLikeElem)
namespace GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
section Norm
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {O : Type} [CommRing O] [Algebra O C] {M : Type} [AddCommGroup M] [Module O M]
def supN (f : WithConv (M →ₗ[O] C)) : ℝ := ⨆ m, ‖f.ofConv m‖
end Norm
section Main
end Main
section Diag
end Diag
section Renorm
variable {C : Type} [Field C] (v : Valuation C NNReal)
theorem rpow_add_le (s : ℝ) (hs : 0 < s) (x y : C) :
    ((v (x + y) : NNReal) : ℝ) ^ s ≤ max (((v x : NNReal) : ℝ) ^ s) (((v y : NNReal) : ℝ) ^ s) := by
  rcases le_max_iff.1 (v.map_add x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (NNReal.coe_nonneg _) (by exact_mod_cast h) hs.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (NNReal.coe_nonneg _) (by exact_mod_cast h) hs.le)
def absOf (s : ℝ) (hs : 0 < s) : AbsoluteValue C ℝ where
  toFun x := ((v x : NNReal) : ℝ) ^ s
  map_mul' x y := by
    rw [map_mul, NNReal.coe_mul, Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
  nonneg' x := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  eq_zero' x := by
    rw [Real.rpow_eq_zero (NNReal.coe_nonneg _) hs.ne', NNReal.coe_eq_zero, map_eq_zero]
  add_le' x y := (rpow_add_le v s hs x y).trans (max_le_add_of_nonneg
    (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
end Renorm
section Level
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [IsIntegrallyClosedIn O C]
end Level
end GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
namespace GlobalTheory.CompanionTheory.Ar.HT
open CokerSharp
end GlobalTheory.CompanionTheory.Ar.HT


