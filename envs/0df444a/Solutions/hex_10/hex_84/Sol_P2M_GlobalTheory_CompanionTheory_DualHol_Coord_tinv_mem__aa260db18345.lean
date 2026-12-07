-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_DualHol_Coord_tinv_mem__aa260db18345
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:40:42.057404+00:00
-- url     : https://prove2.me/submissions/666d0f92-61f8-493e-9432-a29a6e2b20d0

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_97.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWhittakerIwasawaCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHol GlobalTheory.CompanionTheory.DualHol.Coord
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.DualHol.Coord
theorem _root_.solution {n : ℕ} {k : GL (Fin n) F} (hk : k ∈ GLnLocal.integralGL F n) :
    GL2LocalData.tinv k ∈ GLnLocal.integralGL F n := by
  obtain ⟨h1, h2⟩ := (GLnLocal.mem_integralGL_iff F n).1 hk
  exact (GLnLocal.mem_integralGL_iff F n).2 ⟨fun i j => h2 j i, fun i j => h1 j i⟩
end GlobalTheory.CompanionTheory.DualHol.Coord
