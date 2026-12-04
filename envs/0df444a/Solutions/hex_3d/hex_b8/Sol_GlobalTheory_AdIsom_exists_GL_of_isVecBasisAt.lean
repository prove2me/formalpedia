-- Prove2me | solution 1 for GlobalTheory.AdIsom.exists_GL_of_isVecBasisAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:29:33.464724+00:00
-- url     : https://prove2.me/submissions/3e4ebf4a-b118-4637-bb88-957264a5c327

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_50.hex_76.Thm_GlobalTheory_AdIsom_smul_mix_one
import Theorems.hex_b7.hex_7e.Thm_GlobalTheory_AdIsom_smul_mix_zero
import Theorems.hex_ad.hex_b9.Thm_GlobalTheory_AdIsom_exists_GL_smul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3b.hex_e9.Thm_GlobalTheory_AdIsom_eq_idem
import Theorems.hex_29.hex_a4.Thm_GlobalTheory_AdIsom_idem_mul_ne
import Theorems.hex_93.hex_15.Thm_GlobalTheory_AdIsom_idem_mul_self
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
namespace GlobalTheory.AdIsom
theorem _root_.solution {V : HSp D} (S : Finset (Pl D.host.E))
    (B : Pl D.host.E → Matrix (Fin V.rank) (Fin V.rank) (EAf D)) (h : ∀ w ∈ S, IsVecBasisAt V w (B w)) :
    ∃ M : GL (Fin V.rank) (EAf D), ∀ w ∈ S, idem w • M.val = B w := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun w hw => absurd hw (Finset.notMem_empty w)⟩
  | insert w S hw ih =>
    obtain ⟨M, hM⟩ := ih fun w' hw' => h w' (Finset.mem_insert_of_mem hw')
    obtain ⟨e, he, h1, C, h2⟩ := h w (Finset.mem_insert_self w S)
    obtain rfl := eq_idem he
    obtain ⟨M', hM'⟩ := exists_GL_smul (idem_mul_self w) h1 h2
    refine ⟨mixGL (idem_mul_self w) M' M, fun w' hw' => ?_⟩
    rcases Finset.mem_insert.1 hw' with rfl | hw'
    · rw [smul_mix_one _ _ _ (idem_mul_self _), hM']
    · rw [smul_mix_zero _ _ _ (idem_mul_ne (w := w') (w' := w) fun e => hw (by rwa [e] at hw')), hM w' hw']
end GlobalTheory.AdIsom
