-- Prove2me | solution 1 for GlobalTheory.PlaneNormApprox.continuous_hR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:50.592872+00:00
-- url     : https://prove2.me/submissions/873329fd-8082-47cc-8421-60506f8b5bc5

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_7d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquaringOpenAtOneOfCompleteTwoNeZero
import Definitions.hex_78.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetRationalApproximation
import Theorems.hex_b1.hex_7d.Thm_GlobalTheory_PlaneNormApprox_continuous_sigR
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaneNormApprox
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable [NumberField F] [NumberField E] (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
variable [IsModuleTopology K (K ⊗[F] E)] [IsTopologicalRing (K ⊗[F] E)]
namespace GlobalTheory.PlaneNormApprox
theorem _root_.solution {X : Type} [TopologicalSpace X] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    {f g : X → Fin M → K ⊗[F] E} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => hR K σ J (f t) (g t) := by
  unfold hR Formalism.UG.hform
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  exact (((continuous_sigR K σ).comp ((continuous_apply i).comp hf)).mul continuous_const).mul
    ((continuous_apply j).comp hg)
end GlobalTheory.PlaneNormApprox
