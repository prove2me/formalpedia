-- Prove2me | solution 1 for GlobalTheory.Mem.LevDual.sigR_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:00:34.603022+00:00
-- url     : https://prove2.me/submissions/8cc6ef07-7649-45fc-9121-454c3ded4312

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_ed.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCarryDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
namespace GlobalTheory.Mem.LevDual
theorem _root_.solution (σ : E →ₐ[F] E) (x : E ⊗[F] 𝔸)
    (hx : x ∈ tensInt (F := F) 𝔸 (intOE E) (intAd F)) :
    sigR σ 𝔸 x ∈ tensInt (F := F) 𝔸 (intOE E) (intAd F) := by
  have hle : tensInt (F := F) 𝔸 (intOE E) (intAd F) ≤
      (tensInt (F := F) 𝔸 (intOE E) (intAd F)).comap (sigR σ 𝔸) := by
    conv_lhs => unfold tensInt
    rw [Subring.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨y, rfl⟩)
    · rw [SetLike.mem_coe, Subring.mem_comap]
      obtain ⟨a, r, hr⟩ := a
      subst hr
      have hi : IsIntegral ℤ (σ (r : E)) := map_isIntegral_int σ (RingOfIntegers.isIntegral_coe r)
      change (σ (r : E)) ⊗ₜ[F] (1 : 𝔸) ∈ _
      exact Subring.subset_closure (Or.inl ⟨⟨σ (r : E), ⟨⟨σ (r : E), hi⟩, rfl⟩⟩, rfl⟩)
    · rw [SetLike.mem_coe, Subring.mem_comap]
      change (σ (1 : E)) ⊗ₜ[F] (y : 𝔸) ∈ _
      rw [map_one]
      exact Subring.subset_closure (Or.inr ⟨y, rfl⟩)
  exact hle hx
end GlobalTheory.Mem.LevDual
