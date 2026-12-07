-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LFUDom.antiTrGL_antiTrGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:42.03642+00:00
-- url     : https://prove2.me/submissions/4519eb24-87e0-464c-ad7d-58c24c6da3fc

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_6a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMatrixRowRepExists
import Theorems.hex_66.hex_8f.Thm_GlobalTheory_CompanionTheory_LFUDom_antiTr_antiTr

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
namespace GlobalTheory.CompanionTheory.LFUDom
theorem _root_.solution (x : GL (Fin 2) R) : antiTrGL (antiTrGL x) = x :=
  Units.ext (antiTr_antiTr _)
end GlobalTheory.CompanionTheory.LFUDom
