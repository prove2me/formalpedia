-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.MMof_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:52:33.561923+00:00
-- url     : https://prove2.me/submissions/e799ba72-c056-4949-b025-12fbabbd6955

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Theorems.hex_0b.hex_a0.Thm_Formalism_L2_SG_Pf_Cnt_R3_loc_BB_g
import Theorems.hex_0b.hex_9b.Thm_Formalism_L2_SG_Pf_Cnt_R3_loc_BB_ng
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_db.hex_90.Thm_Formalism_L2_SG_Pf_mem_of_forall_prime
import Theorems.hex_97.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7) {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution : MMof D F0 F' = BB D F0 F' := by
  have key : ∀ P : HeightOneSpectrum (𝓞 D.host.E),
      (haveI := P.isPrime; if ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal then Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (MMg D F0 F')
        else Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (UUS D F0 F')) =
      (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (BB D F0 F')) := by
    intro P
    have := P.isPrime
    split_ifs with hg
    · exact (loc_BB_g D F0 F' P.asIdeal hg).symm
    · exact (loc_BB_ng D F0 F' P.asIdeal hg).symm
  refine le_antisymm ?_ ?_
  · intro x hx
    apply Formalism.L2.SG.Pf.mem_of_forall_prime
    intro P
    have := P.isPrime
    have h1 := (Submodule.mem_iInf _).1 hx P
    rw [key P] at h1
    exact h1
  · refine le_iInf fun P => ?_
    have := P.isPrime
    rw [key P]
    exact Formalism.L2.SG.Pf.le_locP' _ _
end Formalism.L2.SG.Pf.Cnt.R3
