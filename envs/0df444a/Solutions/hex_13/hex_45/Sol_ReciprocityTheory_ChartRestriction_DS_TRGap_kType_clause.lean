-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.kType_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:52:45.291266+00:00
-- url     : https://prove2.me/submissions/a5b516ac-1061-4818-9833-8e0191b6b4f6

import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective
import Definitions.hex_f8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_WKTensFockGenSub
import Theorems.hex_bf.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ker_D_eq_kLowSpan
import Theorems.hex_61.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tOp_isKTypeOf
import Theorems.hex_2d.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tOp_isURepOn
import Theorems.hex_84.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tOp_trace
import Theorems.hex_67.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tSub_nontrivial
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {lam : Fin n → ℝ} {h : ℝ}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
    {E : Fin n → Fin n → Module.End ℂ D} {V : Submodule ℂ D}
    (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v)
    (hint : ∀ a, ∃ m : ℤ, lam a - ((n : ℝ) - 1) / 2 = (m : ℝ)) (hanti : StrictAnti lam)
    (hgap : GapAtLeast ε lam h) (hthr : thrStar ε < h) (hp : 1 ≤ pOf ε) (hq : 1 ≤ qOf ε) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (_ : FiniteDimensional ℂ W)
      (T : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)),
      Nontrivial W ∧ Formalism.MainNotions.S.IsURepOn (Formalism.REAL.Kset ε) T ∧ Formalism.MainNotions.S.IsKTypeOf ε T (gaW ε lam) ⊤ ∧
      ∀ (k : Matrix (Fin n) (Fin n) ℂ) (hk : k ∈ Kset ε),
        LinearMap.trace ℂ W (T k : W →ₗ[ℂ] W) =
          LinearMap.trace ℂ (LinearMap.ker (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) ⊓ tensFock (genSub E V) ⊓
            physicalSubspace ε : Submodule ℂ (TensorProduct ℂ D (Fock n))) ((wK hD hk).restrict (wK_KK hσ hD hVK k hk)) := by
  obtain ⟨z, _, _, _, _, hKK, hirr⟩ := ker_D_eq_kLowSpan hσ hD hV hc hVK hint hanti hgap hthr hp hq
  have hirr' : IsKIrrHW ε (diagE ε (eT E) cpT cmT) (gaW ε lam)
      (LinearMap.ker (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) ⊓ tensFock (genSub E V) ⊓ physicalSubspace ε) := by
    rw [hKK]
    exact hirr
  have : FiniteDimensional ℂ
      (LinearMap.ker (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) ⊓ tensFock (genSub E V) ⊓ physicalSubspace ε :
        Submodule ℂ (TensorProduct ℂ D (Fock n))) := hirr'.1
  exact ⟨TSub _, inferInstance, inferInstance, inferInstance, tOp hD (wK_KK hσ hD hVK),
    tSub_nontrivial hirr', tOp_isURepOn hD _ hσ, tOp_isKTypeOf hD _ hσ hirr', fun k hk => tOp_trace hD _ hk⟩
end ReciprocityTheory.ChartRestriction.DS.TRGap
