-- Prove2me | solution 1 for GlobalTheory.RSTheta.exists_le_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:29:12.606886+00:00
-- url     : https://prove2.me/submissions/48341ad9-92a9-4223-a044-17283032a8f2

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_04.hex_3d.Thm_GlobalTheory_CuspBoundSiegel_diagUnits_posIdele
import Theorems.hex_e3.hex_17.Thm_GlobalTheory_ShortVecDecay_exists_le_norm_vecMul
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.ThetaPoisson GlobalTheory.ShortVecDecay
  GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped ComplexConjugate nonZeroDivisors ENNReal
open GlobalTheory GlobalTheory.RSTheta
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.RSTheta
theorem _root_.solution (g : GA E a) {L : Set (Fin a → Af E)} (hL : IsCompact L) : ∃ δ : ℝ, 0 < δ ∧
    ∀ ξ : Fin a → E, ξ ≠ 0 → (fun i => pFin E (((fun j => algebraMap E (Ad E) (ξ j)) ᵥ* g.val) i)) ∈ L →
      δ ≤ ‖fun i => pInf E (((fun j => algebraMap E (Ad E) (ξ j)) ᵥ* g.val) i)‖ := by
  obtain ⟨δ, hδ, h⟩ := exists_le_norm_vecMul (isCompact_singleton (x := g)) (isCompact_singleton (x := (1 : GA E a))) hL
  refine ⟨δ, hδ, fun ξ hξ hm => ?_⟩
  have := h g rfl 1 rfl (fun _ => 1) (fun _ => one_pos) 1 one_pos (fun _ => le_rfl) ξ hξ _ (by
    rw [GlobalTheory.CuspBoundSiegel.diagUnits_posIdele a one_pos, Real.log_one, splitCentre_zero, mul_one, mul_one]) hm
  rwa [mul_one] at this
end GlobalTheory.RSTheta
