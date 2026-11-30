-- Prove2me | Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:35:22.594188+00:00
-- url     : https://prove2.me/theorems/e9e042c2-d758-5321-b8ce-481e5b2a60d6
-- title:
--   Is Mul Right Invariant Of Center
-- statement:
--   Definitions and structural lemmas for Is Mul Right Invariant Of Center, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsMulRightInvariantOfCenter.lean

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_a1.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralEqSmulIntegralAvg
import Definitions.hex_f2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsometryFlagOfEquiv
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_7b.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_KillingFormDiffCartanInvolution
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Theorems.hex_29.hex_1e.Thm_GlobalTheory_CompanionTheory_FlagCent_mem_img_iff
import Theorems.hex_f8.hex_3b.Thm_GlobalTheory_CompanionTheory_NilChangeVar_eq_zero_of_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open scoped ENNReal NNReal
namespace GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ}
local notation "θc" => thetaR (starRingEnd ℂ) n
def uK (n : ℕ) : Subgroup (GL (Fin n) ℂ) := MonoidHom.eqLocus (thetaR (starRingEnd ℂ) n) (MonoidHom.id _)
end GlobalTheory.CompanionTheory.QuotVan
end
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
namespace GlobalTheory.CompanionTheory.QuotVan
section Ring
variable {R : Type*} [Ring R]
def lev (p₁ p₂ p₃ a : R) : R := p₁ * a * p₁ + p₂ * a * p₂ + p₃ * a * p₃
end Ring
end GlobalTheory.CompanionTheory.QuotVan
end
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
namespace GlobalTheory.CompanionTheory.QuotVan
section Levi
variable {n : ℕ}
local notation "Mx" => Matrix (Fin n) (Fin n) ℂ
local notation "Sb" => Submodule ℂ (Fin n → ℂ)
open GlobalTheory.CompanionTheory.FlagCent (mem_img_iff)
end Levi
end GlobalTheory.CompanionTheory.QuotVan
end
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
namespace GlobalTheory.CompanionTheory.QuotVan
section Decomp
variable {n : ℕ}
local notation "Mx" => Matrix (Fin n) (Fin n) ℂ
local notation "Sb" => Submodule ℂ (Fin n → ℂ)
open GlobalTheory.CompanionTheory.NilChangeVar (eq_zero_of_mulVec)
end Decomp
end GlobalTheory.CompanionTheory.QuotVan
end


