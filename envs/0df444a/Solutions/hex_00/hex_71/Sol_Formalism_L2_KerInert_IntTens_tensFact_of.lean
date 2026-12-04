-- Prove2me | solution 1 for Formalism.L2.KerInert.IntTens.tensFact_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:29:40.75703+00:00
-- url     : https://prove2.me/submissions/f82458fd-b250-46cd-a3ef-ff57daf96e20

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Theorems.hex_1d.hex_b0.Thm_Formalism_L2_KerInert_IntTens_torsB
import Theorems.hex_0a.hex_fa.Thm_Formalism_L2_KerInert_IntTens_tors_zero
import Theorems.hex_f1.hex_a6.Thm_Formalism_L2_KerInert_IntTens_orth_bB
import Theorems.hex_1a.hex_9b.Thm_Formalism_L2_KerInert_IntTens_locBasis_bB
import Theorems.hex_58.hex_c4.Thm_Formalism_L2_KerInert_IntTens_U_tensPow
import Theorems.hex_a4.hex_50.Thm_Formalism_L2_KerInert_IntTens_integralMv_rename
import Theorems.hex_ea.hex_86.Thm_Formalism_L2_KerInert_IntTens_integralMv_prod
import Theorems.hex_11.hex_25.Thm_Formalism_L2_KerInert_IntTens_atLog_rename
import Theorems.hex_b7.hex_40.Thm_Formalism_L2_KerInert_IntTens_ePh_blk
import Theorems.hex_de.hex_ed.Thm_Formalism_L2_KerInert_IntTens_pSer_blk
import Theorems.hex_75.hex_32.Thm_Formalism_L2_KerInert_IntTens_atLog_prod
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntTens
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.KerInert.IntTens
theorem _root_.solution (hTB : TaylorProductOverBlocks) : TensFact := by
  intro D cc δ B hcc hδ p _ hp5 hin lam H N N' hN hN' s hs
  obtain ⟨n, rfl⟩ := hN
  obtain ⟨n', rfl⟩ := hN'
  have hp2 : p ≠ 2 := by omega
  obtain ⟨r, b, hloc, hon, -⟩ := (H 0 (tors_zero p _)).2.1
  refine ⟨n' * n * r, bB (eTwo n') (eTwo n) b, locBasis_bB (eTwo n') (eTwo n) p b hloc,
    orth_bB (eTwo n') (eTwo n) b hon, fun C wq hC hW => ?_⟩
  have hfun : U D B.tor s (B.thZero (n + n) (n' + n')) = fun z => ∏ I, ∏ J,
      U D B.tor (prjB (eTwo n') (eTwo n) I J s) (B.thZero 2 2) (blkPt D (eTwo n') (eTwo n) I J z) :=
    funext (U_tensPow (eTwo n') (eTwo n) B.tor B.thMM s)
  have hH := fun I J => H _ (torsB (eTwo n') (eTwo n) B.tor p I J s hs)
  rw [hfun, pSer_blk (eTwo n') (eTwo n) lam hTB _ (fun I J => (hH I J).1), atLog_prod]
  simp_rw [atLog_rename]
  rw [ePh_blk lam _ C wq hp2 r]
  rw [← Finset.prod_mul_distrib]
  simp_rw [← Finset.prod_mul_distrib, ← map_mul]
  exact integralMv_prod _ _ fun I _ => integralMv_prod _ _ fun J _ =>
    integralMv_rename _ ((hH I J).2.2 C wq r b hC hW hloc hon)
end Formalism.L2.KerInert.IntTens
