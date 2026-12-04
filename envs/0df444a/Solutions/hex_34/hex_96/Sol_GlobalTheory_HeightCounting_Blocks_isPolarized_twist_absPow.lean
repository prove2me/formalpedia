-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Blocks.isPolarized_twist_absPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:52:12.833537+00:00
-- url     : https://prove2.me/submissions/fe1bc706-2df8-452f-97b5-242e7f5d9a20

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FillPreservesIdempotent
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeActsByScalarCommutative
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Theorems.hex_62.hex_97.Thm_GlobalTheory_HeightCounting_Blocks_isConjDualBy_resReal
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_fc.hex_b6.Thm_GlobalTheory_GalOfCusp_IsConjDualBy_isPolarized
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Blocks
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp GlobalTheory.ThetaPull GlobalTheory.UnitaryBC Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap continuous_ideleMap ideleMap_principalIdele continuous_adeleMap)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace GlobalTheory.HeightCounting.Blocks
theorem _root_.solution {π : CuspSub E a} (h : π.IsCsd) (s : ℝ) :
    IsPolarized (π.twist (GlobalTheory.HeckeGal.Model.absPow E s))
      (resReal (GlobalTheory.HeckeGal.Model.absPow E s) * quadChar E ^ (0 + a)) := by
  refine (isConjDualBy_resReal h _).isPolarized fun v => ?_
  have h1 : (resReal (GlobalTheory.HeckeGal.Model.absPow E s)).locInf v (-1) *
      (resReal (GlobalTheory.HeckeGal.Model.absPow E s)).locInf v (-1) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (((resReal (GlobalTheory.HeckeGal.Model.absPow E s)).locInf v (-1) : ℂˣ) : ℂ) =
    Complex.exp (s * t) := ⟨_, rfl⟩
  have h2 := congrArg Units.val h1
  rw [Units.val_mul, Units.val_one, mul_self_eq_one_iff] at h2
  refine Units.ext (h2.resolve_right fun e => ?_)
  rw [ht, ← Complex.ofReal_mul, ← Complex.ofReal_exp] at e
  have h3 : Real.exp (s * t) = -1 := by exact_mod_cast e
  linarith [Real.exp_pos (s * t)]
end GlobalTheory.HeightCounting.Blocks
