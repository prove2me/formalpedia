-- Prove2me | solution 1 for GlobalTheory.FrameStep.continuous_into
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:23:41.400122+00:00
-- url     : https://prove2.me/submissions/76b211c7-46ae-4661-b707-f1a3ab708f7d

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.FrameStep
open Formalism.UG (cT cT_mul cT_one UJ)
namespace GlobalTheory.FrameStep
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E]
    (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ}
    (J : Matrix (Fin M) (Fin M) E) {T : Type} [TopologicalSpace T] (f : T → HA R σ J)
    (h1 : Continuous fun t => ((HA.mat R σ J (f t) : GL (Fin M) (R ⊗[F] E)) :
      Matrix (Fin M) (Fin M) (R ⊗[F] E)))
    (h2 : Continuous fun t => ((HA.mat R σ J (f t)⁻¹ : GL (Fin M) (R ⊗[F] E)) :
      Matrix (Fin M) (Fin M) (R ⊗[F] E))) : Continuous f :=
  continuous_induced_rng.2 (Units.continuous_iff.2 ⟨h1, h2⟩)
end GlobalTheory.FrameStep
