-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.nfs_mul_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:01:28.112535+00:00
-- url     : https://prove2.me/submissions/c6d0af6c-f014-48e5-a5e5-02acdf6259b8

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_96.hex_ad.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_gen
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable {L : LevelData A r} {B : Subalgebra ℂ A}
omit [StarRing A]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {P Q : A} {n : ℕ} (hP : ∀ b ∈ B, Commute b P)
    (hQ : ∀ X ∈ hats L, ∀ b ∈ B, X * (b * Q) ∈ NFs L B Q 1) {x y : A} (hx : x ∈ NFs L B P 1) (hy : y ∈ NFs L B Q n) :
    x * y ∈ NFs L B (P * Q) (n + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, h, hl, hh, rfl⟩ := hx
    obtain ⟨X, rfl⟩ := List.length_eq_one_iff.1 hl
    have hX : X ∈ hats L := hh X (by simp)
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b', hb', h', hl', hh', rfl⟩ := hy
      have key : ∀ z ∈ NFs L B Q 1, b * P * z * h'.prod ∈ NFs L B (P * Q) (n + 1) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨b'', hb'', h'', hl'', hh'', rfl⟩ := hz
          have := nfs_gen (L := L) (P := P * Q) (B.mul_mem hb hb'') (h := h'' ++ h') (n := n + 1)
            (by rw [List.length_append, hl'', hl', add_comm])
            (fun a ha => (List.mem_append.1 ha).elim (hh'' a) (hh' a))
          convert this using 1
          rw [List.prod_append]
          have e := (hP b'' hb'').eq
          calc b * P * (b'' * Q * h''.prod) * h'.prod = b * (P * b'') * Q * (h''.prod * h'.prod) := by
                simp only [mul_assoc]
            _ = _ := by rw [← e]; simp only [mul_assoc]
        | zero => rw [mul_zero, zero_mul]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [mul_add, add_mul]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
      have := key _ (hQ X hX b' hb')
      simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using this
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
end Formalism.FourierDecayAlt.P.NormalFormRelations
