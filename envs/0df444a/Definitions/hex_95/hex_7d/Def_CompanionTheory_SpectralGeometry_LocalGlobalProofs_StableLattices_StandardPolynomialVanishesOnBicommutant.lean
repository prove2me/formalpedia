-- Prove2me | Definitions.hex_95.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardPolynomialVanishesOnBicommutant
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardPolynomialVanishesOnBicommutant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:47:11.643153+00:00
-- url     : https://prove2.me/theorems/957d4f8e-b638-5e10-8dc9-8b146d607077
-- title:
--   Standard Polynomial Vanishes On Bicommutant
-- statement:
--   Definitions and structural lemmas for Standard Polynomial Vanishes On Bicommutant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/StandardPolynomialVanishesOnBicommutant.lean

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.D.gk.admitted (stdPoly)
open GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.Factor
open CompanionTheory.D.gk.admitted.FinOfPIAux
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
section Diag
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end Diag
end GlobalTheory.CompanionTheory.Factor


