-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFUDom.antiTrGL_antiTrGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T09:51:50.121139+00:00
-- url     : https://prove2.me/submissions/8ec3bd98-031b-4da8-b087-deb0638f284b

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
theorem solution (x : GL (Fin 2) R) : antiTrGL (antiTrGL x) = x := by
  apply Units.ext
  change antiTr (antiTr x.val) = x.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiTr]
