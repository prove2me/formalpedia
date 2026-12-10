-- Prove2me | solution 1 for Formalism.L2.Col.twLevExtL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:18:18.269162+00:00
-- url     : https://prove2.me/submissions/57fb7661-2c93-40a3-8a4a-8947ea9d5896

import Definitions.hex_01.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwChrOne
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
import Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
import Definitions.hex_7c.hex_3a.Def_Formalism_LocalToGlobal_Columns_RecLevelSymExt
import Definitions.hex_ec.hex_f9.Def_Formalism_LocalToGlobal_Columns_StabMapRLInjective
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_28.hex_c3.Thm_Formalism_L2_Col_colLevSym_top_H
import Theorems.hex_64.hex_9f.Thm_Formalism_L2_Col_symX_ext_mem
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv
import Theorems.hex_18.hex_b8.Thm_TwChrOne
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hSG : Pr.vGs ⊆ rowSG Pr sel mu) :
    LevExtL (twLt Ch R.m) hSG (rowTy Ch sel mu (rPsymF Ch)).inv := by
  intro h w _
  have hg0 := h.2 ⟨w.1, hSG w.2⟩ (Set.mem_univ _)
  have e : (rowTy Ch sel mu (rPsymF Ch)) ⟨w.1, hSG w.2⟩ = (rowTyG Ch (rPsymF Ch)) w := by
    unfold rowTy
    rw [LevFam.glue_of_mem _ _ _ w.2]
  have hg : h.1 ⟨w.1, hSG w.2⟩ ∈ ((rowTyG Ch (rPsymF Ch)) w).inv.H := by
    change h.1 ⟨w.1, hSG w.2⟩ ∈ ((rowTy Ch sel mu (rPsymF Ch)) ⟨w.1, hSG w.2⟩).inv.inv.H at hg0
    rw [e] at hg0
    exact hg0
  have key := symX_ext_mem (N_m_succ R) R.k R.r R.t R.m R.rS (rank_X'_eq R) (r_le_X' R) (r_le_N_of_le (by omega)) h.1
    ⟨w.1, hSG w.2⟩ hg
  rw [← colLevSym_top_H Ch le_rfl w] at key
  exact key
end Formalism.L2.Col
