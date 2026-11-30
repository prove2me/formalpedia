-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.kfin_mem_Vsub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:11.228778+00:00
-- url     : https://prove2.me/submissions/d5bd8934-92ef-4066-86a3-25d12017f19f

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_24.hex_ed.Thm_Formalism_MainNotions_BridgeCPX_test_kconv
import Theorems.hex_cf.hex_55.Thm_Formalism_MainNotions_BridgeCPX_kavg_apply
import Theorems.hex_67.hex_be.Thm_Formalism_MainNotions_BridgeCPX_kavg_vec
import Theorems.hex_39.hex_f3.Thm_Formalism_MainNotions_BridgeCPX_Vsub_dense
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] Formalism.MainNotions.BridgeCPX._p2m_local_instance_d64a1ba7b0_789
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ)
    (hirr : IsIrredOn (UJset ε) σ) (hadm : AdmProjAt ε σ) {w : H} (hw : w ≠ 0) {x : H} (hx : IsKFin ε σ x) :
    x ∈ Vsub ε hσ w := by
  obtain ⟨e, T, he, hT, hrange, hfix⟩ := hadm x hx
  let T₀ : Submodule ℂ H := (Vsub ε hσ w).map (kavg hσ he : H →ₗ[ℂ] H)
  have hle : T₀ ≤ T := by
    rintro _ ⟨v, _, rfl⟩
    exact hrange v
  have : FiniteDimensional ℂ T₀ := Submodule.finiteDimensional_of_le hle
  have hcl : IsClosed (T₀ : Set H) := Submodule.closed_of_finiteDimensional T₀
  have hxc : x ∈ closure (Vsub ε hσ w : Set H) := by
    have := Vsub_dense hσ hirr hw
    have h2 : x ∈ (Vsub ε hσ w).topologicalClosure := by rw [this]; trivial
    exact h2
  have h3 : kavg hσ he x ∈ closure (T₀ : Set H) :=
    map_mem_closure (kavg hσ he).continuous hxc (fun v hv => ⟨v, hv, rfl⟩)
  rw [hcl.closure_eq, kavg_apply, hfix] at h3
  obtain ⟨v, ⟨Φ, hΦ, rfl⟩, hv⟩ := h3
  refine ⟨kconv ε e Φ, test_kconv he hΦ, ?_⟩
  rw [← kavg_vec hσ w he hΦ]
  exact hv.symm
end Formalism.MainNotions.BridgeCPX
