-- Prove2me | solution 1 for Formalism.L2.G.Pend.geoLaw_thGeo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:43.293541+00:00
-- url     : https://prove2.me/submissions/d2bbd31b-2a53-4abc-a96d-111a96649b8b

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_5f.hex_8c.Thm_Formalism_L2_G_Pend_gamAt_mul
import Theorems.hex_dc.hex_97.Thm_Formalism_L2_G_Pend_delt_spec
import Theorems.hex_c7.hex_a7.Thm_Formalism_L2_G_Pend_SA_mul
import Theorems.hex_4c.hex_7d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_latTup_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
  (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)
namespace Formalism.L2.G.Pend
theorem _root_.solution (hS : StabGeo X Kc hfin ThR) : GeoLaw X Kc (thGeo X Kc hfin ThR) := by
  intro j c L La' γ hL
  have hL' : (X.Pj j).IsLatTup ((X.Lv.lev j c).smul γ L) := (Formalism.MainNotions.FormalGroupSystem.Pf.latTup_smul _ _ γ L).2 hL
  obtain ⟨L0, h0, e0⟩ := delt_spec X hfin j c L hL
  obtain ⟨L1, h1, e1⟩ := delt_spec X hfin j c _ hL'
  show SA X Kc j (gamAt X j c (delt X hfin j c ((X.Lv.lev j c).smul γ L)))
      (ThR j (c, (X.Lv.lev j c).smul (delt X hfin j c ((X.Lv.lev j c).smul γ L))⁻¹ ((X.Lv.lev j c).smul γ L)) La') =
    SA X Kc j (gamAt X j c γ) (SA X Kc j (gamAt X j c (delt X hfin j c L))
      (ThR j (c, (X.Lv.lev j c).smul (delt X hfin j c L)⁻¹ L) La'))
  set δ := delt X hfin j c L with hδ
  set δ' := delt X hfin j c ((X.Lv.lev j c).smul γ L) with hδ'
  have e2 : (X.Lv.lev j c).smul γ L = (X.Lv.lev j c).smul (γ * δ) L0 := by
    rw [lsmul_mul, ← e0]
  have h10 : L1 = L0 := (repOf_ex X.Lv hfin j c _ hL').unique ⟨h1, δ', e1⟩ ⟨h0, γ * δ, e2⟩
  subst h10
  have hst : (X.Lv.lev j c).smul ((γ * δ)⁻¹ * δ') L1 = L1 := by
    rw [lsmul_mul, ← e1, e2, lsmul_inv_lsmul]
  have r1 : (X.Lv.lev j c).smul δ'⁻¹ ((X.Lv.lev j c).smul γ L) = L1 := by
    conv_lhs => rw [e1]
    exact lsmul_inv_lsmul _ _ _
  have r0 : (X.Lv.lev j c).smul δ⁻¹ L = L1 := by
    conv_lhs => rw [e0]
    exact lsmul_inv_lsmul _ _ _
  rw [r1, r0, SA_mul, ← gamAt_mul]
  have hd : δ' = (γ * δ) * ((γ * δ)⁻¹ * δ') := by group
  conv_lhs => rw [hd, gamAt_mul, ← SA_mul, hS j c L1 La' _ h0 hst]
end Formalism.L2.G.Pend
