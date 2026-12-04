-- Prove2me | solution 1 for Formalism.L2.Col.heckeI_comm_heckeI_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:11:36.400536+00:00
-- url     : https://prove2.me/submissions/40a18789-9247-462d-bb3e-1d000e1cd941

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_38.hex_44.Thm_Formalism_L2_Col_isInertNbr_par
import Theorems.hex_cd.hex_59.Thm_Formalism_L2_Col_hiConj_pow
import Theorems.hex_2b.hex_91.Thm_Formalism_L2_Col_hiConj_of_conjP
import Theorems.hex_05.hex_82.Thm_Formalism_L2_Col_hi_sup_inert_inert
import Theorems.hex_b5.hex_d8.Thm_Formalism_L2_Col_hi_sameAt_inert
import Theorems.hex_17.hex_0b.Thm_Formalism_L2_Col_hi_count_eq
import Theorems.hex_06.hex_67.Thm_Formalism_L2_Col_hi_commute
import Theorems.hex_02.hex_fa.Thm_P2M_Formalism_L2_Col_heckeI_op_apply__0f484be9212a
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
    (hQ : conjPrime₂ Q = Q) (hPQ : P ≠ Q) (hST : ∀ R : ST, R.1 ≠ P) (hSG : ∀ w : SG, w.1 ≠ P)
    (hSTQ : ∀ R : ST, R.1 ≠ Q) (hSGQ : ∀ w : SG, w.1 ≠ Q) (s t : List ℕ) :
    Commute (heckeI c P.asIdeal s).op (heckeI c Q.asIdeal t).op := by
  classical
  have hP0 : ∀ k : ℕ, P.asIdeal ^ k ≠ ⊥ := fun k => by
    rw [Ne, ← Ideal.zero_eq_bot]
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact P.ne_bot)
  have hQ0 : ∀ k : ℕ, Q.asIdeal ^ k ≠ ⊥ := fun k => by
    rw [Ne, ← Ideal.zero_eq_bot]
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact Q.ne_bot)
  refine hi_commute c _ _ (fun d => d.inertNb P.asIdeal s) (fun d => d.inertNb Q.asIdeal t)
    (heckeI_op_apply' c P.asIdeal s) (heckeI_op_apply' c Q.asIdeal t) ?_
  intro d f
  exact hi_count_eq (Rx := IsInertNbr P.asIdeal s) (Ry := IsInertNbr Q.asIdeal t)
    (hi_sup_inert_inert hPQ _ _) (hiConj_pow (hiConj_of_conjP hP) _) (hiConj_pow (hiConj_of_conjP hQ) _)
    (hP0 _) (hQ0 _) (fun N N' h => h.smul_le) (fun N N' h => h.smul_le)
    (fun γ δ X X' Y Y' hgd h1 h2 h3 h4 h => isInertNbr_par hgd h1 h2 h3 h4 h)
    (fun γ δ X X' Y Y' hgd h1 h2 h3 h4 h => isInertNbr_par hgd h1 h2 h3 h4 h)
    (fun N N' h R => hi_sameAt_inert (hST R) h) (fun N N' h w => hi_sameAt_inert (hSG w) h)
    (fun N N' h R => hi_sameAt_inert (hSTQ R) h) (fun N N' h w => hi_sameAt_inert (hSGQ w) h)
    _ _ (fun d e => DecoSet.mem_inertNb P.ne_bot s d e) (fun d e => DecoSet.mem_inertNb Q.ne_bot t d e) d f
end Formalism.L2.Col
