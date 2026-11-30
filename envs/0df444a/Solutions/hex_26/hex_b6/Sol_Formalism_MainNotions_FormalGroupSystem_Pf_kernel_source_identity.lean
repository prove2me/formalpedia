-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.kernel_source_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:18:58.324122+00:00
-- url     : https://prove2.me/submissions/3c198f4b-c976-4a14-b1fe-a57408dc0efe

import Definitions.hex_dc.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LatAtZeroUpd
import Definitions.hex_a5.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralSpanCoordinates
import Theorems.hex_aa.hex_fc.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_upd_back
import Theorems.hex_c2.hex_96.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_upd_at
import Theorems.hex_d4.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_prod_zpow_upd
import Theorems.hex_ef.hex_72.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Traw_mul
import Theorems.hex_da.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vB_vJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hp : (p : X.G.Kf) ≠ 0) (a a' : X.G.Kf) (ha : a ≠ 0) (v : X.Pl) (j : ℕ) (La : X.Lt j)
    (La' : X.Lt (j + 1)) (k : ℕ)
    (A1 : Submodule ((X.Pj j).W (X.vJ j v)) (Fin ((X.Pj j).m + 1) → (X.Pj j).Qq (X.vJ j v)))
    (hE : IsEdge p ((X.Pj j).n' (X.vJ j v)) k ⟨La.2 (X.vJ j v), A1⟩)
    (f : Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v) → ℚ) (G : (X.Pj j).Xsp) :
    T0 Y a a' v j (La.1, Function.update La.2 (X.vJ j v) A1) La' f G =
      cC X a v j k • T0 Y a a' v j La La' f G := by
  have e1 : Y.len v j (Function.update La.2 (X.vJ j v) A1) = Y.len v j La.2 + k := by
    have := Y.len_edge j (X.vJ j v) k (Function.update La.2 (X.vJ j v) A1) (La.2 (X.vJ j v))
      (by rw [upd_at]; exact hE)
    rw [vB_vJ, upd_back] at this
    linarith
  have e2 : ∀ u, u ≠ v → Y.len u j (Function.update La.2 (X.vJ j v) A1) = Y.len u j La.2 := by
    intro u hu
    exact Y.len_other j (X.vJ j v) u La.2 A1 (by rw [vB_vJ]; exact hu)
  have e3 : Y.eS j (La.1, Function.update La.2 (X.vJ j v) A1) =
      Y.eS j La * (p : X.G.Kf) ^ (X.vm v (j + 1) * k) := by
    unfold Pend.eS
    apply prod_zpow_upd _ hp _ _ v
    · show X.vm v (j + 1) * Y.len v j (Function.update La.2 (X.vJ j v) A1) = _
      rw [e1]; ring
    · intro u hu
      show X.vm u (j + 1) * Y.len u j (Function.update La.2 (X.vJ j v) A1) = _
      rw [e2 u hu]
  have e4 : Y.volE v j (Function.update La.2 (X.vJ j v) A1) La'.2 =
      Y.volE v j La.2 La'.2 - (NN X.G.P.m X.t (j + 1) : ℤ) * k := by
    unfold Pend.volE
    rw [e1]; ring
  have e5 := Y.weight_update_at_place v j La La' A1
  unfold T0
  show Traw Y j (Y.eS j (La.1, Function.update La.2 (X.vJ j v) A1) * (Y.eT j La')⁻¹)
    (a ^ (Y.len v j (Function.update La.2 (X.vJ j v) A1)) * a' ^ (Y.len v (j + 1) La'.2) *
      (p : X.G.Kf) ^ (-(hv X v * Y.volE v j (Function.update La.2 (X.vJ j v) A1) La'.2)))
    (Y.Xi v j (Y.aw v j (La.1, Function.update La.2 (X.vJ j v) A1) La') f) G = _
  rw [e5, e3, e1, e4]
  have s1 : Y.eS j La * (p : X.G.Kf) ^ (X.vm v (j + 1) * k) * (Y.eT j La')⁻¹ =
      (Y.eS j La * (Y.eT j La')⁻¹) * (p : X.G.Kf) ^ (X.vm v (j + 1) * k) := by ring
  have s2 : a ^ (Y.len v j La.2 + k) * a' ^ (Y.len v (j + 1) La'.2) *
      (p : X.G.Kf) ^ (-(hv X v * (Y.volE v j La.2 La'.2 - (NN X.G.P.m X.t (j + 1) : ℤ) * k))) =
      (a ^ (Y.len v j La.2) * a' ^ (Y.len v (j + 1) La'.2) * (p : X.G.Kf) ^ (-(hv X v * Y.volE v j La.2 La'.2))) *
        (a ^ (k : ℤ) * (p : X.G.Kf) ^ (hv X v * (NN X.G.P.m X.t (j + 1) : ℤ) * k)) := by
    rw [zpow_add₀ ha,
      show -(hv X v * (Y.volE v j La.2 La'.2 - (NN X.G.P.m X.t (j + 1) : ℤ) * k)) =
        -(hv X v * Y.volE v j La.2 La'.2) + hv X v * (NN X.G.P.m X.t (j + 1) : ℤ) * k by ring, zpow_add₀ hp]
    ring
  rw [s1, s2, Traw_mul]
  rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
