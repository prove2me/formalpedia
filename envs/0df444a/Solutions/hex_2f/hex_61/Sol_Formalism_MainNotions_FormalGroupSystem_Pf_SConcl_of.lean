-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.SConcl_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:35.855129+00:00
-- url     : https://prove2.me/submissions/4d71d07b-6234-4423-b8ae-276a667c2b82

import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_06.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelExpansionOfRestrictions
import Theorems.hex_9e.hex_57.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_hhS_const
import Theorems.hex_51.hex_c9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ThZ_mul
import Theorems.hex_38.hex_10.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_map_map_tower
import Theorems.hex_e3.hex_f2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_exp_change
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_71.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_expK
import Theorems.hex_0e.hex_95.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_mono
import Theorems.hex_60.hex_69.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_mul
import Theorems.hex_6d.hex_5c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_inClass_of_exp
import Theorems.hex_35.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_piFact
import Theorems.hex_25.hex_d5.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_pK__ne_2745f6eea045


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
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (hD : DworkLemma p) (hE : RestSExp p) (hI : RestSInt p)
    {n' r0 r1 : ℕ} (h2 : 2 ≤ n') (hev : Even n') (B : OmBasis p n') (K1 : Type) [Field K1] [Algebra (K0 p) K1]
    (R1 : Subring K1) (be : MvPowerSeries (Fin 2) (K0 p)) (Th : MvPowerSeries (Eidx n' r0 r1 ⊕ Eidx n' r0 r1) K1)
    (hK : ExtensionLocalCondition p K1 R1 be Th) : SConcl B K1 R1 Th := by
  obtain ⟨Ph, U, hTh, hU, _, hbe, hPh⟩ := hK
  intro K' _ _ _ _ R' vp hvp hRp hR1
  obtain ⟨u, hu, V, hV, hEq⟩ := hE h5 hD be hbe n' r0 r1 h2 hev B Ph hPh K' vp hvp
  refine ⟨u, fun s => hRp (hu s), fun hh' h0' hG => ?_⟩
  obtain ⟨G, hG, hhE⟩ := hG
  have hW := hI n' r0 r1 B K1 R1 U hU K' R' vp hvp hRp hR1
  have hc : ∀ k : ℕ, (vp ^ (p + 1)) ^ k * ((k.factorial : K'))⁻¹ ∈ R' := fun k => hRp (piFact p K' vp hvp k)
  have e1 : ThZ B K' vp (MvPowerSeries.map (algebraMap K1 K') Th) =
      expK (-(MvPowerSeries.C (vp ^ (p + 1) / (p : K')) * hh')) *
        (expK (MvPowerSeries.C (vp ^ (p + 1)) * G) * V * ThZ B K' vp (MvPowerSeries.map (algebraMap K1 K') U)) := by
    rw [hTh, map_mul, map_map_tower, ThZ_mul, hEq,
      exp_change K' (vp ^ (p + 1)) (hhS p K' u) hh' G (hhS_const K' u) h0' hhE]
    ring
  rw [e1]
  exact inClass_of_exp (pK'_ne p K') hc hh' h0' (IntR_mul (IntR_mul (IntR_expK hc hG) (IntR_mono hRp hV)) hW)
end Formalism.MainNotions.FormalGroupSystem.Pf
