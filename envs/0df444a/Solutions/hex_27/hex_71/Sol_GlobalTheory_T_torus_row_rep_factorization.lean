-- Prove2me | solution 1 for GlobalTheory.T.torus_row_rep_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:05.00865+00:00
-- url     : https://prove2.me/submissions/79784eea-9795-4ec4-a890-013d0acbcc95

import Mathlib
import Definitions.hex_2d.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusRowRepFactorization
import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_d9.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusRowRepFactorizationStatement
import Theorems.hex_46.hex_b1.Thm_GlobalTheory_CompanionTheory_LFUDom_torusPow_mul_rowRep_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (a b : ℤ) (i j : ℕ) (c : Fin j → 𝓀[F]),
  torusPow F 2 ![a, b] * (rowRep i j c)⁻¹ =
    Ad3.uni2 (-(digitSum F j c) * (GLnLocal.uniformizer F : F) ^ (a - b - i)) * torusPow F 2 ![a - i, b - j] := by
  first | exact @GlobalTheory.CompanionTheory.LFUDom.torusPow_mul_rowRep_inv | exact GlobalTheory.CompanionTheory.LFUDom.torusPow_mul_rowRep_inv | (intros; apply GlobalTheory.CompanionTheory.LFUDom.torusPow_mul_rowRep_inv <;> assumption)
end _root_.GlobalTheory.T
