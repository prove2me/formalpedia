-- Prove2me | solution 1 for GlobalTheory.RealPar.KStabLie.kstable_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:38:49.361764+00:00
-- url     : https://prove2.me/submissions/04cb4f2e-a5bb-49a5-8d27-7193dc1c384f

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Theorems.hex_c5.hex_f0.Thm_GlobalTheory_RealPar_KStabLie_mem_Kset
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RealPar_KStabLie_expt_mem
import Theorems.hex_09.hex_63.Thm_GlobalTheory_RealPar_KStabLie_deriv_mem
import Theorems.hex_8c.hex_41.Thm_GlobalTheory_RealPar_KStabLie_exists_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.KStabLie
variable {p q n : ℕ}
namespace GlobalTheory.RealPar.KStabLie
theorem _root_.solution : ∀ (p q n : ℕ) (e : Ix p q ≃ Fin n) (ε : Fin n → Bool) (T : GrpData p q) (R : DSRep T) (σ : Matrix (Fin n) (Fin n) ℂ → (R.U.H →L[ℂ] R.U.H)), BlockOrd e ε → Factors R.U e σ → (∀ S : Submodule ℂ R.U.H, FiniteDimensional ℂ S → IsKStableOn ε σ S → S ≤ LinearMap.range R.ι) ∧ ∀ W : Submodule ℂ R.HK.V, FiniteDimensional ℂ W → IsKStableOn ε σ (W.map R.ι) → KStable R.HK.act W := by
  intro p q n e ε T R σ h hσ
  refine ⟨fun S hS hK v hv => ?_, fun W hW hK => ?_⟩
  · have : KFin T R.U.π v := by
      unfold KFin
      refine Submodule.finiteDimensional_of_le (S₂ := S) (Submodule.span_le.2 ?_)
      rintro _ ⟨k, rfl⟩
      change R.U.π k v ∈ S
      rw [hσ]
      exact hK _ (mem_Kset h T k.2) v hv
    exact (R.ι_range v).2 this
  · have key : ∀ X ∈ upq p q, IsKC X → ∀ w ∈ W, R.HK.act X w ∈ W := by
      intro X hX hXK w hw
      have : R.ι (R.HK.act X w) ∈ W.map R.ι := by
        refine deriv_mem _ (R.der X hX w) fun t => ?_
        rw [hσ]
        exact hK _ (mem_Kset h T (expt_mem T hX hXK t)) _ (Submodule.mem_map_of_mem hw)
      obtain ⟨u, hu, hu'⟩ := this
      rw [← R.ι_inj hu']
      exact hu
    intro Z hZ w hw
    obtain ⟨X, Y, hX, hXK, hY, hYK, rfl⟩ := exists_decomp hZ
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact W.add_mem (key X hX hXK w hw) (W.smul_mem _ (key Y hY hYK w hw))
end GlobalTheory.RealPar.KStabLie
