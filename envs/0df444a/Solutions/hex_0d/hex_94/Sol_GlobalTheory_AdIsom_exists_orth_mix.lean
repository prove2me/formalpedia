-- Prove2me | solution 1 for GlobalTheory.AdIsom.exists_orth_mix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:57:03.170668+00:00
-- url     : https://prove2.me/submissions/f14c9d27-96f2-4ce3-925a-5036fee469ac

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_8a.hex_da.Thm_GlobalTheory_AdIsom_gram_mix
import Theorems.hex_50.hex_76.Thm_GlobalTheory_AdIsom_smul_mix_one
import Theorems.hex_b7.hex_7e.Thm_GlobalTheory_AdIsom_smul_mix_zero
import Theorems.hex_3d.hex_b8.Thm_GlobalTheory_AdIsom_exists_GL_of_isVecBasisAt
import Theorems.hex_35.hex_05.Thm_GlobalTheory_AdIsom_conjPrime_notMem
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_11.hex_54.Thm_GlobalTheory_AdIsom_exists_dual_frame
import Theorems.hex_56.hex_81.Thm_GlobalTheory_AdIsom_idem_mul_eq_iff
import Theorems.hex_7b.hex_21.Thm_GlobalTheory_IdealIdele_exists_idem
import Theorems.hex_66.hex_71.Thm_GlobalTheory_StdFrames_cpt_ext
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_StdFrames_cpt_sg_eq_zero
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_StdFrames_exists_idem
import Theorems.hex_39.hex_6f.Thm_GlobalTheory_StdFrames_sg_sg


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
theorem _root_.solution {V : HSp D} (β₀ : GL (Fin V.rank) (EAf D)) (h₀ : gramOf V β₀ = 1) {S : Finset (Pl D.host.E)}
    (hS : IndefiniteRowSideFullHecke.FlatSpaceComponents.IsSplitSet S) (B : Pl D.host.E → Matrix (Fin V.rank) (Fin V.rank) (EAf D))
    (h : ∀ w ∈ S, IsVecBasisAt V w (B w)) :
    ∃ β : GL (Fin V.rank) (EAf D), gramOf V β = 1 ∧ (∀ w ∈ S, idem w • β.val = B w) ∧
      ∀ Q, Q ∉ S → cP Q ∉ S → idem Q • β.val = idem Q • β₀.val := by
  obtain ⟨M, hM⟩ := exists_GL_of_isVecBasisAt S B h
  obtain ⟨e, he, -, he1, he0⟩ := exists_idem (S : Set (Pl D.host.E))
  have he' : sg D e * sg D e = sg D e := by rw [← RingHom.map_mul, he]
  have h0 : e * sg D e = 0 := cpt_ext fun Q => by
    rw [RingHom.map_mul, RingHom.map_zero]
    by_cases hQ : Q ∈ S
    · rw [cpt_sg_eq_zero (he0 _ (conjPrime_notMem hS hQ)), mul_zero]
    · rw [he0 Q hQ, zero_mul]
  obtain ⟨M', h1, h2⟩ := exists_dual_frame V M
  have z : ∀ (Q : Pl D.host.E) (a : EAf D), cpt Q a = 0 → idem Q * a = 0 := fun Q a ha => by
    rw [← mul_zero (idem Q), idem_mul_eq_iff, ha, RingHom.map_zero]
  refine ⟨mixGL he M (mixGL he' M' β₀), gram_mix (sg D) sg_sg _ he he' h0 M M' β₀ h1 h2 h₀, fun w hw => ?_,
    fun Q hQ hQ' => ?_⟩
  · rw [smul_mix_one, hM w hw]
    conv_rhs => rw [← mul_one (idem w)]
    rw [idem_mul_eq_iff, he1 w hw, RingHom.map_one]
  · rw [smul_mix_zero _ _ _ (z Q e (he0 Q hQ)), smul_mix_zero _ _ _ (z Q _ (cpt_sg_eq_zero (he0 _ hQ')))]
end GlobalTheory.AdIsom
