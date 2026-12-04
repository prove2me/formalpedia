-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrame.mem_span_of_locBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:02:41.808827+00:00
-- url     : https://prove2.me/submissions/df350812-334a-4e81-a1ec-0aac4c9aad82

import Definitions.hex_32.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepFrame
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_4c.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTrace
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0b.hex_b2.Thm_Formalism_L2_KerInert_FrLocB_ne_zero_of_coprime
import Theorems.hex_b4.hex_83.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_smul_eq_K
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_83.hex_18.Thm_PI_KLW_Unimod_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable (D : D7)
variable {D}
namespace Formalism.L2.KerInert.RepFrame
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] {N N' r : ℕ}
    {Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E)} {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
    (hb : LocBasis D p Y b) {y : Matrix (Fin N') (Fin N) D.host.E} (hy : y ∈ Y) :
    y ∈ Submodule.span D.host.K (Set.range b) := by
  obtain ⟨s, hs, c, hc⟩ := hb.2.2 y hy
  have hs0 : (s : D.host.K) ≠ 0 := by
    exact_mod_cast Formalism.L2.KerInert.FrLocB.ne_zero_of_coprime p hs
  have h1 : (s : D.host.K) • y ∈ Submodule.span D.host.K (Set.range b) := by
    rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul D.host.E, hc]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Formalism.L2.KerInert.IntegralOrthonormalChange.smul_eq_K D _ (c i : D.host.K).2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 := Submodule.smul_mem _ (s : D.host.K)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hs0, one_smul] at h2
end Formalism.L2.KerInert.RepFrame
