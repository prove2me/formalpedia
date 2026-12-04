-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.linSub_zpow_pSer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:52:06.743552+00:00
-- url     : https://prove2.me/submissions/85bf43f0-bb9e-4c6e-b522-1e1756818435

import Definitions.hex_d1.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_KerTh
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_7c.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_IteratedFDerivConstSmul
import Theorems.hex_89.hex_33.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_pSer_const_mul
import Theorems.hex_d5.hex_72.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_linSub_smul_C_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
namespace Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
theorem _root_.solution (D : D7) {N N' p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
    (B : (D.what₂.Tau × Fin N' × Fin N) → (D.what₂.Tau × Fin N' × Fin N) → ℂ_[p]) (e : ℤ) {s : ℂ} (hs : s ∈ TaylorLogMetric.Qbar)
    (G : TaylorLogMetric.VC D N N' → ℂ) :
    Formalism.MainNotions.FormalGroupSystem.linSub B (((p : ℂ_[p]) ^ e) • TaylorLogMetric.pSer D lam (fun z => s * G z)) =
      MvPowerSeries.C ((p : ℂ_[p]) ^ e * TaylorLogMetric.lamC lam s) * Formalism.MainNotions.FormalGroupSystem.linSub B (TaylorLogMetric.pSer D lam G) := by
  rw [pSer_const_mul D lam hs, linSub_smul_C_mul]
end Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
