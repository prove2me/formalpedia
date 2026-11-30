-- Prove2me | Definitions.hex_c4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumHeckeTAdjoint
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumHeckeTAdjoint
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:57:56.905275+00:00
-- url     : https://prove2.me/theorems/c4a31e8c-dfff-5877-bdc3-155ed29eb6f4
-- title:
--   Petersson Coset Integral Sum Hecke TAdjoint
-- statement:
--   Definitions and structural lemmas for Petersson Coset Integral Sum Hecke TAdjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PeterssonCosetIntegralSumHeckeTAdjoint.lean

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCuspFormGamma1InterGamma0Statement
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_9e.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetAdjQuot
import Theorems.hex_92.hex_9f.Thm_UpperTheory_V_Lit_KT_finiteIndex_conjGL_rat
import Theorems.hex_4f.hex_da.Thm_UpperTheory_V_Lit_KT_quotInt_add
import Theorems.hex_50.hex_0e.Thm_UpperTheory_V_Lit_KT_quotInt_conj
import Theorems.hex_8f.hex_22.Thm_UpperTheory_V_Lit_KT_quotInt_mul
import Theorems.hex_10.hex_bf.Thm_UpperTheory_V_Lit_KT_quotInt_sum
import Theorems.hex_5a.hex_3d.Thm_UpperTheory_V_Lit_KT_quotInt_tower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold ComplexConjugate
namespace GlobalTheory.Hk.PetAdjT
open UpperTheory.V.Lit.KT (quotInt quotInt_tower quotInt_conj finiteIndex_conjGL_rat quotInt_add quotInt_sum quotInt_mul)
structure Good (H : Subgroup SL(2, ℤ)) (k : ℤ) (F : ℍ → ℂ) : Prop where
  hol : MDiff F
  bd : ∃ C : ℝ, ∀ z, ‖petersson k F F z‖ ≤ C
  inv : ∀ γ ∈ H, F ∣[k] γ = F
variable {H : Subgroup SL(2, ℤ)} {k : ℤ} {F G : ℍ → ℂ}
def dg (m n : ℕ) (h : m * n ≠ 0) : GL (Fin 2) ℝ :=
  (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(m : ℚ), 0; 0, (n : ℚ)]
    (by rw [Matrix.det_fin_two_of, mul_zero, sub_zero]; exact_mod_cast h)).map (Rat.castHom ℝ)
end GlobalTheory.Hk.PetAdjT
namespace GlobalTheory.Hk
open UpperTheory.V.Lit.KT (quotInt quotInt_tower)
open PetAdjT
end GlobalTheory.Hk


