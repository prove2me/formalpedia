-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_Degree_proof_ff37b5515bd6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:46:36.230578+00:00
-- url     : https://prove2.me/submissions/23061d85-e12c-4fd7-b58a-2e82b9aa6684

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_b1.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections
import Theorems.hex_cc.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_monoBasis_apply_931169a69a93
import Theorems.hex_4d.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_finrank_sections_projectiveLine_7e414e115b1b
import Theorems.hex_33.hex_39.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_mono_dd7600eca9e1
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh Matrix
open ProjScheme SectionsLatticeFS
noncomputable section
open GroundTheory.Heights₂.Heights.ProjectiveLineSections
variable (hfin : SectionsLattice.Finite.Statement) (hl2 : SectionsLattice.L2.Statement)
  (hflat : PNFlat.Statement.{0}) (hred : PNReduced.Statement.{0})
  (hf : FSContinuousFrame.Statement.{0}) (hc : FSNormConj.Statement.{0})
  (hs : FSFullSupport.Statement) (hci : FSConjInvariant.Statement)
namespace GroundTheory.Heights₂.Heights.ProjectiveLineSections
namespace Degree
theorem _root_.solution (hb : MonomialBasis.Statement.{0}) (hm : L2MonomialOrthogonality.Statement) :
    Degree.Statement := by
  intro hfin hl2 hflat hred hf hc hs hci n
  set B := bundle hfin hl2 hflat hred hf hc hs hci n
  let s : Fin (n + 1) → B.carrier := fun k ↦ monoSection n k
  have hs' : s = ⇑(monoBasis hb n) := funext fun k ↦ (monoBasis_apply hb n k).symm
  have hli : LinearIndependent (𝓞 ℚ) s := hs' ▸ (monoBasis hb n).linearIndependent
  have hcard : Fintype.card (Fin (n + 1)) = Module.finrank (𝓞 ℚ) B.carrier := by
    rw [Fintype.card_fin]; exact (finrank_sections_projectiveLine hb n).symm
  have hspan : Submodule.span (𝓞 ℚ) (Set.range s) = ⊤ := hs' ▸ (monoBasis hb n).span_eq
  set c : ℕ → ℝ := fun k ↦ ((k.factorial * (n - k).factorial : ℕ) : ℝ)
  set F : ℝ := ((n + 1).factorial : ℝ)
  have hgram : ∀ σ : ℚ →+* ℂ, gramDet B.metric σ s = ∏ k : Fin (n + 1), (c k / F) := by
    intro σ
    have : gram ℂ (fun k ↦ fibreVec B.metric σ (s k)) =
        diagonal fun k : Fin (n + 1) ↦ (((c k / F : ℝ)) : ℂ) := by
      ext k l
      rw [gram_apply, diagonal_apply]
      exact inner_mono hfin hl2 hflat hred hf hc hs hci hm n σ k l
    rw [gramDet, this, det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hP : ∏ k : Fin (n + 1), c k = ∏ k ∈ Finset.range (n + 1), c k :=
    Fin.prod_univ_eq_prod_range c (n + 1)
  have hPpos : 0 < ∏ k ∈ Finset.range (n + 1), c k :=
    Finset.prod_pos fun k _ ↦ by simp only [c]; positivity
  have hFpos : 0 < F := by simp only [F]; positivity
  rw [HermitianBundle.arithDegree, arithDegree_eq B.metric hli hcard, degreeWith, hspan,
    Nat.card_unique, Nat.cast_one, Real.log_one,
    Fintype.sum_subsingleton _ (Rat.castHom ℂ), hgram, Finset.prod_div_distrib, hP,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.log_div hPpos.ne' (pow_pos hFpos _).ne', Real.log_div (pow_pos hFpos _).ne' hPpos.ne',
    Real.log_pow]
  push_cast
  ring
end Degree
end GroundTheory.Heights₂.Heights.ProjectiveLineSections
