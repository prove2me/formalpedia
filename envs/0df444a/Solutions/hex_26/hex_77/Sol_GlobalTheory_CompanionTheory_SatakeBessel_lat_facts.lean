-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBessel.lat_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:52:48.607828+00:00
-- url     : https://prove2.me/submissions/b5f33e8d-2cb2-4d95-b901-5f8b7367df83

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_d9.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitOfOneAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBessel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {ψ : AddChar F ℂ} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.SatakeBessel
theorem _root_.solution (hL0 : L0) (hψ : PsiOK ψ) (M : ℕ) :
    MeasurableSet (lat F (0 + 1) M) ∧ 0 < (Measure.pi fun _ : Fin (0 + 1) => μ).real (lat F (0 + 1) M) := by
  have h := ((hL0 F μ ψ hψ).2 (0 + 1)).1 M
  exact ⟨h.2.2.1, h.2.2.2⟩
end GlobalTheory.CompanionTheory.SatakeBessel
