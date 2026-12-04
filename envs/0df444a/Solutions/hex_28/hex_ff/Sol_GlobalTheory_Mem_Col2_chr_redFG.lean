-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.chr_redFG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:24:05.023738+00:00
-- url     : https://prove2.me/submissions/d9545736-58a5-4f06-abad-fb4dec04b655

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_00.hex_ff.Thm_GlobalTheory_Mem_Col2_lev_lam_congr
import Theorems.hex_7f.hex_97.Thm_GlobalTheory_Mem_Col2_levQ_chr_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (Λ : LevFam X.E X.K n SG) (Θ : LevFam X.E X.K n Q)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hd : Disjoint SG Q) (g : FrmG Λ (levRedFam Θ)) :
    Λ.chr g.2.1 * (levRedFam Θ).chr g.2.2 = ((Λ.glue Θ).inv.chr (redFG Λ Θ g).2)⁻¹ := by
  classical
  have e : ((Λ.glue Θ).inv.chr (redFG Λ Θ g).2)⁻¹ =
      ∏ w : uSG SG Q, (Λ.glue Θ w).lam ⟨_, redGQ_mem Λ Θ g.2.1 g.2.2 w⟩ := by
    rw [LevFam.chr_apply, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun w _ => inv_inv _
  rw [e, LevFam.chr_apply, levQ_chr_apply, ← Fintype.prod_equiv (Equiv.Finset.union SG Q hd) _ _ (fun _ => rfl),
    Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    exact (lev_lam_congr (LevFam.glue_of_mem Λ Θ (inLeft Q w) w.2) (redGQ_of_mem (g.2.1.1, g.2.2.1) (inLeft Q w) w.2)
      (redGQ_mem Λ Θ g.2.1 g.2.2 (inLeft Q w)) (g.2.1.2 w (Set.mem_univ _))).symm
  · refine Finset.prod_congr rfl fun P _ => ?_
    have h : (inRight SG P).1 ∉ SG := fun hP => Finset.disjoint_left.1 hd hP P.2
    exact (lev_lam_congr (LevFam.glue_of_not Λ Θ (inRight SG P) h) (redGQ_of_not (g.2.1.1, g.2.2.1) (inRight SG P) h)
      (redGQ_mem Λ Θ g.2.1 g.2.2 (inRight SG P)) (g.2.2.2 P (Set.mem_univ _))).symm
end GlobalTheory.Mem.Col2
