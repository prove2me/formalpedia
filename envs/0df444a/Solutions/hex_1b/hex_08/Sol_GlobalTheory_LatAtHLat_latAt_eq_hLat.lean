-- Prove2me | solution 1 for GlobalTheory.LatAtHLat.latAt_eq_hLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:23.569702+00:00
-- url     : https://prove2.me/submissions/c5d5e668-9319-4280-b20a-7b677e18dca4

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_8d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLatAtIffHat
import Theorems.hex_c2.hex_fb.Thm_GlobalTheory_LatAtHLat_mem_latAt_iff_hat
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatAtHLat
namespace GlobalTheory.LatAtHLat
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (B : Base S T), (B.F.ΛS : Set (Fin S.rank → D.host.E)) = L0c D S → ∀ h, B.latAt h = Bridge.hLat S h := by
  intro D S T B hΛ h
  have e : Bridge.hLat S h = Submodule.span (𝓞 D.host.E) {x : Fin S.rank → D.host.E |
      (h.1⁻¹).1 *ᵥ (fun i => (1 : Af D.host.F) ⊗ₜ[D.host.F] x i) ∈
        GlobalTheory.AdLat.hat D.host.F (B.F.ΛS : Set (Fin S.rank → D.host.E))} := by
    unfold Bridge.hLat
    rw [hΛ]
    rfl
  rw [e, ← Submodule.span_eq (B.latAt h)]
  congr 1
  ext x
  exact mem_latAt_iff_hat B h x
end GlobalTheory.LatAtHLat
