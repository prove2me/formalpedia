-- Prove2me | solution 1 for GlobalTheory.T.local_inner_product_left_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:42.83915+00:00
-- url     : https://prove2.me/submissions/6ba1e5b8-4fa4-476e-88bb-be79507993c4

import Mathlib
import Definitions.hex_73.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegral
import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_da.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegralStatement
import Theorems.hex_a1.hex_88.Thm_P2M_GlobalTheory_CompanionTheory_LFUDom_inn__0_integral_mul_fa65e16a0dc1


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle) (κ : GL (Fin 2) F), κ ∈ integralGL F 2 → ∀ (h : GL (Fin 2) F) (g : GL (Fin 3) F),
  Ad3.LFS.inn ψ (Ad3.LFS.Φ0 F) (κ * h) g = Ad3.LFS.inn ψ (Ad3.LFS.Φ0 F) h g := by
  first | exact @GlobalTheory.CompanionTheory.LFUDom.inn_Φ0_integral_mul | exact GlobalTheory.CompanionTheory.LFUDom.inn_Φ0_integral_mul | (intros; apply GlobalTheory.CompanionTheory.LFUDom.inn_Φ0_integral_mul <;> assumption)
end _root_.GlobalTheory.T
