-- Prove2me | Definitions.hex_b2.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_NotDvdOfCoprime
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_NotDvdOfCoprime
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T17:06:46.37268+00:00
-- url     : https://prove2.me/theorems/b2e9674f-3086-567a-8739-839b2873c3b8
-- title:
--   Not Dvd Of Coprime
-- statement:
--   Definitions and structural lemmas for Not Dvd Of Coprime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/NotDvdOfCoprime.lean

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_70.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgClosureOfTower
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_0e.hex_4a.Thm_PI_UnitaryGroupMassFormula_UJClassFin_den
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L
namespace UpperTheory.Kd.L
def Bd {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (l k : ℕ) (y : Ω) : Prop := (l : Ω) ^ k * y ∈ A
def lden (l : ℕ) (r : ℚ) : ℕ := r.den.factorization l
noncomputable def pden (l : ℕ) (P : Polynomial ℚ) : ℕ := ∑ i ∈ Finset.range (P.natDegree + 1), lden l (P.coeff i)
noncomputable def eB (l j : ℕ) : ℕ := pden l (Polynomial.bernoulli j) + lden l ((j : ℚ)⁻¹) + lden l (1 / 2)
noncomputable def eD (j : ℕ) : ℕ := j + (Polynomial.bernoulli j).natDegree
section SlopeTestRemainingChoices
variable {Ω : Type} [Field Ω] [CharZero Ω] {A : ValuationSubring Ω} {l : ℕ}
end SlopeTestRemainingChoices
end UpperTheory.Kd.L


