-- Prove2me | solution 1 for Formalism.L2.Col.heckeI_comm_heckeD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:11:32.298833+00:00
-- url     : https://prove2.me/submissions/11de52c8-5328-4ff2-92bf-0ed769391f19

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_38.hex_44.Thm_Formalism_L2_Col_isInertNbr_par
import Theorems.hex_a5.hex_54.Thm_Formalism_L2_Col_isHeckeNbr_par
import Theorems.hex_38.hex_f8.Thm_Formalism_L2_Col_IsHeckeNbr_mul_smul_le
import Theorems.hex_cd.hex_59.Thm_Formalism_L2_Col_hiConj_pow
import Theorems.hex_2b.hex_91.Thm_Formalism_L2_Col_hiConj_of_conjP
import Theorems.hex_06.hex_74.Thm_Formalism_L2_Col_hiConj_split
import Theorems.hex_1d.hex_ef.Thm_Formalism_L2_Col_hi_sup_inert_split
import Theorems.hex_b5.hex_d8.Thm_Formalism_L2_Col_hi_sameAt_inert
import Theorems.hex_a4.hex_83.Thm_Formalism_L2_Col_hi_sameAt_split
import Theorems.hex_17.hex_0b.Thm_Formalism_L2_Col_hi_count_eq
import Theorems.hex_06.hex_67.Thm_Formalism_L2_Col_hi_commute
import Theorems.hex_91.hex_d0.Thm_P2M_Formalism_L2_Col_heckeD_op_apply__e8dabbb280e1
import Theorems.hex_02.hex_fa.Thm_P2M_Formalism_L2_Col_heckeI_op_apply__0f484be9212a
import Theorems.hex_6e.hex_dd.Thm_Formalism_L2_Col_DecoSet_mem_heckeNb
import Theorems.hex_18.hex_59.Thm_Formalism_L2_Col_DecoSet_mem_inertNb
import Theorems.hex_dd.hex_86.Thm_Formalism_L2_Col_IsInertNbr_smul_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace Formalism.L2.Col
theorem _root_.solution (c : DecoPts S E n ST SG) {P Q : HeightOneSpectrum (𝓞 E)} (hP : conjPrime₂ P = P)
    (hPQ : P ≠ Q) (hPQ' : P ≠ conjPrime₂ Q) (hST : ∀ R : ST, R.1 ≠ P) (hSG : ∀ w : SG, w.1 ≠ P)
    (hSTQ : ∀ R : ST, R.1 ≠ Q ∧ R.1 ≠ conjPrime₂ Q) (hSGQ : ∀ w : SG, w.1 ≠ Q ∧ w.1 ≠ conjPrime₂ Q) (s : List ℕ) (i : ℕ) :
    Commute (heckeI c P.asIdeal s).op (heckeD c Q.asIdeal i).op := by
  classical
  have hP0 : P.asIdeal ^ s.sum ≠ ⊥ := by
    rw [Ne, ← Ideal.zero_eq_bot]
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact P.ne_bot)
  have hQ0 : Q.asIdeal * (conjPrime₂ Q).asIdeal ≠ ⊥ := by
    rw [Ne, ← Ideal.zero_eq_bot]
    exact mul_ne_zero (by rw [Ideal.zero_eq_bot]; exact Q.ne_bot)
      (by rw [Ideal.zero_eq_bot]; exact (conjPrime₂ Q).ne_bot)
  have hQc : conjIdeal (K := E) Q.asIdeal ≠ ⊥ := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Q.ne_bot
    have hmem : cO E x ∈ conjIdeal (K := E) Q.asIdeal := Ideal.subset_span ⟨x, hx, rfl⟩
    rw [h, Ideal.mem_bot] at hmem
    apply hx0
    rw [← cO_cO x, hmem, map_zero]
  refine hi_commute c _ _ (fun d => d.inertNb P.asIdeal s) (fun d => d.heckeNb Q.asIdeal i)
    (heckeI_op_apply' c P.asIdeal s) (heckeD_op_apply' c Q.asIdeal i) ?_
  intro d f
  exact hi_count_eq (Rx := IsInertNbr P.asIdeal s) (Ry := IsHeckeNbr Q.asIdeal i)
    (hi_sup_inert_split hPQ hPQ' _) (hiConj_pow (hiConj_of_conjP hP) _) (hiConj_split Q)
    hP0 hQ0 (fun N N' h => h.smul_le) (fun N N' h => IsHeckeNbr.mul_smul_le h)
    (fun γ δ X X' Y Y' hgd h1 h2 h3 h4 h => isInertNbr_par hgd h1 h2 h3 h4 h)
    (fun γ δ X X' Y Y' hgd h1 h2 h3 h4 h => isHeckeNbr_par hgd h1 h2 h3 h4 h)
    (fun N N' h R => hi_sameAt_inert (hST R) h) (fun N N' h w => hi_sameAt_inert (hSG w) h)
    (fun N N' h R => hi_sameAt_split (hSTQ R).1 (hSTQ R).2 h)
    (fun N N' h w => hi_sameAt_split (hSGQ w).1 (hSGQ w).2 h)
    _ _ (fun d e => DecoSet.mem_inertNb P.ne_bot s d e) (fun d e => DecoSet.mem_heckeNb Q.ne_bot hQc i d e) d f
end Formalism.L2.Col
