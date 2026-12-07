-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFUDom.antiTrGL_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T09:51:51.387334+00:00
-- url     : https://prove2.me/submissions/c3187219-677a-4b67-9f6a-5cf0e22a580f

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_6a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMatrixRowRepExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {R : Type*} [CommRing R]
theorem solution (x : GL (Fin 2) R) : antiTrGL x⁻¹ = (antiTrGL x)⁻¹ := by
  apply Units.ext
  rfl
