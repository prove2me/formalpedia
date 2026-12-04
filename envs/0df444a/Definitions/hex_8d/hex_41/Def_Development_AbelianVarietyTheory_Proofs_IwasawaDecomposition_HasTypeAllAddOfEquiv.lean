-- Prove2me | Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T07:48:46.541583+00:00
-- url     : https://prove2.me/theorems/8d413ad5-84fb-58ba-9822-cc4f9d773d6d
-- title:
--   Has Type All Add Of Equiv
-- statement:
--   Definitions and structural lemmas for Has Type All Add Of Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasTypeAllAddOfEquiv.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_82.hex_e1.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsTypeAtCentral
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_86.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeTransport
import Theorems.hex_5d.hex_c2.Thm_GlobalTheory_TypeSum_inv_mem_UJ
import Theorems.hex_7b.hex_c1.Thm_GlobalTheory_TypeSum_mul_inv_UJ
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_TypeSum_sigma_mul
import Theorems.hex_69.hex_e3.Thm_GlobalTheory_TypeSum_sigma_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TypeSum
section Model
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace Topology
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx n → (H →L[ℂ] H)}
def IsExpnAll (Lie Gs : Set (Mx n)) (σ : Mx n → (H →L[ℂ] H)) (S : List (List (Mx n))) (v : ℕ → H)
    (ℓ : ℕ → (H →ₗ[ℂ] ℂ)) (C : ℕ → ℝ) (f : Mx n → ℂ) : Prop :=
  IsExpn Lie Gs σ S v ℓ C f ∧ ∀ S', Words Lie S' → Summable (fun i => C i * sobNorm σ S' (v i))
def HasTypeAll (Lie Gs : Set (Mx n)) (σ : Mx n → (H →L[ℂ] H)) (f : Mx n → ℂ) : Prop :=
  ∃ S, Words Lie S ∧ Ctrl Lie Gs σ S ∧ ∃ v ℓ C, IsExpnAll Lie Gs σ S v ℓ C f
def opEquiv {ε : Fin n → Bool} (hσ : IsURepOn (UJset ε) σ) {g : Mx n} (hg : g ∈ UJset ε) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective ⟨(σ g : H →ₗ[ℂ] H), hσ.2.1 g hg⟩ fun w => ⟨σ g⁻¹ w, by
    show σ g (σ g⁻¹ w) = w
    rw [← sigma_mul hσ hg (inv_mem_UJ hg), mul_inv_UJ hg, sigma_one hσ]⟩
end Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TypeSum
end


