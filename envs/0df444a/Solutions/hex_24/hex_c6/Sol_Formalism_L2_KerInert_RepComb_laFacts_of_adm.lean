-- Prove2me | solution 1 for Formalism.L2.KerInert.RepComb.laFacts_of_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:49:51.68721+00:00
-- url     : https://prove2.me/submissions/819feace-9c0c-4a65-b2a4-a638bef0c711

import Definitions.hex_bb.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepComb
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Theorems.hex_a7.hex_df.Thm_Formalism_L2_KerInert_RepComb_lamK_eq
import Theorems.hex_92.hex_24.Thm_Formalism_L2_KerInert_RepComb_HV_eq_formV
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll
import Theorems.hex_c6.hex_1c.Thm_Formalism_L2_Ker_KS_Lat_al_eq_La
import Theorems.hex_96.hex_0c.Thm_Formalism_L2_Ker_KS_Lat_delta_ne
import Theorems.hex_5a.hex_7a.Thm_PI_KLW_Unimod_add_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepComb
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {a b : ℕ}
namespace Formalism.L2.KerInert.RepComb
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc)
    (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) {N : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E a)}
    {N' : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E b)} (hA : TaylorLogMetric.admitted D a b N N') :
    LaFacts (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ D.host.d (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹
      (Formalism.L2.PairingIndexBounds.F.aaOf D cc) N N' := by
  have hL := (B.latAll hcc hδ (KS.Lat.delta_ne hcc hδ)).1 a b N N' hA
  have hE : LamC (ι := D.what₂.Tau) (fun τ => TaylorLogMetric.embT D τ) δ (Formalism.L2.PairingIndexBounds.F.aaOf D cc) N N' = TaylorLogMetric.La D B.tor N N' :=
    lamK_eq cc δ N N'
  have hal : ∀ x ∈ TaylorLogMetric.La D B.tor N N',
      alV (ι := D.what₂.Tau) (a := a) (b := b) D.host.d (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹ x = TaylorLogMetric.al D B.tor x := by
    intro x hx
    rw [KS.Lat.al_eq_La B hcc hδ hA x hx]
    unfold alV
    rw [HV_eq_formV]
  obtain ⟨h1, h2⟩ := hL.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hE, HV_eq_formV]; exact hL.1
  · rw [hE]; intro x hx; rw [hal x hx]; exact h1 x hx
  · rw [hE, HV_eq_formV]
    intro x hx y hy
    rw [hal x hx, hal y hy, hal (x + y) (add_mem hx hy)]
    exact h2 x hx y hy
end Formalism.L2.KerInert.RepComb
