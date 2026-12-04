-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.actW_iotaR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:05:27.513281+00:00
-- url     : https://prove2.me/submissions/36ff45f9-fc4a-49d4-8d13-c9497d48cacb

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
import Theorems.hex_57.hex_83.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_dg_mulVec_cons
import Theorems.hex_64.hex_b1.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_mat_iotaR
import Theorems.hex_5d.hex_09.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_actW_eq
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_first_cons
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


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
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
theorem _root_.solution (k : ℕ) (u : HA R σ J) (a : Fin 1 → Fin k → R ⊗[F] E)
    (Y : Fin k → Fin M → R ⊗[F] E) :
    actW R σ (hypOne J) (iotaR R σ J u : HA R σ (hypOne J)) (consA a Y) =
      consA a (actW R σ J u Y) := by
  funext r
  rw [actW_eq, mat_iotaR]
  refine Fin.cases ?_ (fun j => ?_) r
  · change dg _ *ᵥ (Fin.cons 1 fun _ => 0) = (Fin.cons 1 fun _ => 0)
    rw [first_cons, dg_mulVec_cons, Matrix.mulVec_zero]
  · change dg _ *ᵥ Fin.cons (a 0 j) (Fin.cons 0 (Y j)) = Fin.cons (a 0 j) (Fin.cons 0 _)
    rw [dg_mulVec_cons]
    rfl
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
