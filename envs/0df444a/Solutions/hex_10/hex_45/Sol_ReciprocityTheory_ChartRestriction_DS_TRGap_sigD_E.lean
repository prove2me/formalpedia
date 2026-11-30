-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.sigD_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:37:09.524942+00:00
-- url     : https://prove2.me/submissions/b8a2d08a-567b-418e-990c-90b51f8ae100

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
import Theorems.hex_27.hex_1e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_actM_single__e615afd1ed0f
import Theorems.hex_38.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_derived_adK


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
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {k : Matrix (Fin n) (Fin n) ℂ}
    (hk : k ∈ Kset ε) (a i : Fin n) (v : D) :
    sigD hD hk (E a i v) = actM E (k * Matrix.single a i (1 : ℂ) * kᴴ) (sigD hD hk v) := by
  apply Subtype.ext
  have h := derived_adK hσ hD hk (Matrix.single a i (1 : ℂ)) v
  rw [actM_single'] at h
  exact h
end ReciprocityTheory.ChartRestriction.DS.TRGap
