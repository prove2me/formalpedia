-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.continuous_mat2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:29:28.587339+00:00
-- url     : https://prove2.me/submissions/fb5122e4-0c87-4e35-9cba-f0efe99e60e0

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
theorem _root_.solution {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    {f : X → Matrix (Fin (M + 2)) (Fin (M + 2)) A}
    (h00 : Continuous fun x => f x 0 0) (h01 : Continuous fun x => f x 0 1)
    (h10 : Continuous fun x => f x 1 0) (h11 : Continuous fun x => f x 1 1)
    (h0r : ∀ j : Fin M, Continuous fun x => f x 0 j.succ.succ)
    (h1r : ∀ j : Fin M, Continuous fun x => f x 1 j.succ.succ)
    (hr0 : ∀ i : Fin M, Continuous fun x => f x i.succ.succ 0)
    (hr1 : ∀ i : Fin M, Continuous fun x => f x i.succ.succ 1)
    (hrr : ∀ i j : Fin M, Continuous fun x => f x i.succ.succ j.succ.succ) : Continuous f := by
  refine continuous_matrix fun i j => ?_
  refine finset_fin_two_eq_cases (p := fun i => Continuous fun x => f x i j) ?_ ?_ (fun i => ?_) i
  · exact finset_fin_two_eq_cases (p := fun j => Continuous fun x => f x 0 j) h00 h01 h0r j
  · exact finset_fin_two_eq_cases (p := fun j => Continuous fun x => f x 1 j) h10 h11 h1r j
  · exact finset_fin_two_eq_cases (p := fun j => Continuous fun x => f x i.succ.succ j) (hr0 i) (hr1 i) (hrr i) j
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
