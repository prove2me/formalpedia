-- Prove2me | Definitions.hex_1e.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_HermitianMatrixBasisOne
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_HermitianMatrixBasisOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:59:49.462507+00:00
-- url     : https://prove2.me/theorems/1efd3584-fc51-55d5-91aa-0bc3e2dda13f
-- title:
--   Hermitian Matrix Basis One
-- statement:
--   Definitions and structural lemmas for Hermitian Matrix Basis One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/HermitianMatrixBasisOne.lean

import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_e9.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ActRat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
section
variable {E : Type} [Field E] [NumberField E]
noncomputable def mm (D : Dat ℚ E) (u t : ℚ) : E := algebraMap ℚ E u + algebraMap ℚ E t * D.θ
noncomputable def hm (D : Dat ℚ E) (ξ : Fin 4 → ℚ) : Matrix (Fin 2) (Fin 2) E :=
  !![mm D (ξ 1) 0, mm D (ξ 2) (ξ 3); mm D (ξ 2) (-ξ 3), mm D (ξ 0) 0]
end


