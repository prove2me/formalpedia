-- Prove2me | Definitions.hex_dd.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SupTrace
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SupTrace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T16:49:44.272437+00:00
-- url     : https://prove2.me/theorems/dd11f316-5c03-5851-8062-1ced7b749e1e
-- title:
--   Sup Trace
-- statement:
--   Definitions and structural lemmas for Sup Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SupTrace.lean

import Definitions.hex_f8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_WKTensFockGenSub
import Definitions.hex_a9.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TotalDegreeBindLeOfLinear
import Definitions.hex_3f.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DetOneSubEqSumMinors
import Definitions.hex_23.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteExteriorPower
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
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
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
def SupTraceStatement (n : ℕ) : Prop :=
  ∀ (ε : Fin n → Bool) (lam : Fin n → ℝ) (h : ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)),
    Formalism.MainNotions.S.IsDS ε lam σ → Formalism.QuantumDeterminants.IsHCParam lam → GapAtLeast ε lam h → thrStar ε < h →
    1 ≤ pOf ε → 1 ≤ qOf ε →
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (_ : FiniteDimensional ℂ W)
      (T : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)),
      Nontrivial W ∧ Formalism.MainNotions.S.IsURepOn (Formalism.REAL.Kset ε) T ∧ Formalism.MainNotions.S.IsKTypeOf ε T (gaW ε lam) ⊤ ∧
      ∀ (P : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ) (B : H →L[ℂ] H),
        (∀ w : H, B w = ∫ k, (MvPolynomial.eval (entVar (Formalism.REAL.toMK k)) P * physDet ε (Formalism.REAL.toMK k)) •
          σ (Formalism.REAL.toMK k) w ∂(Formalism.REAL.muK ε)) →
        FiniteDimensional ℂ (LinearMap.range (B : H →ₗ[ℂ] H)) ∧
        LinearMap.trace ℂ (LinearMap.range (B : H →ₗ[ℂ] H))
            ((B : H →ₗ[ℂ] H).restrict (fun x _ => LinearMap.mem_range_self (B : H →ₗ[ℂ] H) x)) =
          (-1 : ℂ) ^ sDeg ε * ∫ k, MvPolynomial.eval (entVar (Formalism.REAL.toMK k)) P *
            LinearMap.trace ℂ W (T (Formalism.REAL.toMK k) : W →ₗ[ℂ] W) ∂(Formalism.REAL.muK ε)
section Helpers
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
end Helpers
section Helpers2
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
end Helpers2
end ReciprocityTheory.ChartRestriction.DS.TRGap


