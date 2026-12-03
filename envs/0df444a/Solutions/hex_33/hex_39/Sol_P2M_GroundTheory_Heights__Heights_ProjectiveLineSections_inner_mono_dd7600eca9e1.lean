-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_mono_dd7600eca9e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:41:28.344255+00:00
-- url     : https://prove2.me/submissions/72f64fb7-d847-4516-877c-cc5cf7eaf7bb

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_b1.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections
import Theorems.hex_f1.hex_00.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_inner_eq_0b2ef9fd3fc5
import Theorems.hex_72.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_fubiniStudy_inner_monomial_517026cedec6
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
theorem _root_.solution (hm : L2MonomialOrthogonality.Statement) (n : ℕ) (σ : ℚ →+* ℂ) (k l : Fin (n + 1)) :
    ((bundle hfin hl2 hflat hred hf hc hs hci n).metric.form σ).inner
        ((1 : ComplexAt σ) ⊗ₜ[𝓞 ℚ] monoSection n k) ((1 : ComplexAt σ) ⊗ₜ[𝓞 ℚ] monoSection n l) =
      if k = l then
        ((((k : ℕ).factorial * (n - k).factorial : ℕ) / (n + 1).factorial : ℝ) : ℂ)
      else 0 := by
  refine ((inner_eq hfin hl2 hflat hred hf hc hs hci n σ ((1 : ComplexAt σ) ⊗ₜ[𝓞 ℚ] monoSection n k)
    ((1 : ComplexAt σ) ⊗ₜ[𝓞 ℚ] monoSection n l)).trans
    (fubiniStudy_inner_monomial hm n σ (expo n k) (expo n l) (degree_expo (Nat.lt_succ_iff.mp k.2))
      (degree_expo (Nat.lt_succ_iff.mp l.2)))).trans ?_
  have hinj : expo n k = expo n l ↔ k = l := by
    refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ h ▸ rfl⟩
    simpa using congrArg (fun a ↦ a 0) h
  by_cases hkl : k = l
  · simp [hkl, Fin.prod_univ_two]
  · simp [hinj, hkl]
end GroundTheory.Heights₂.Heights.ProjectiveLineSections
