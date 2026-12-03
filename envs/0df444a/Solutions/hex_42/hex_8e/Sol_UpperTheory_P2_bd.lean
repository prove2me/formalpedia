-- Prove2me | solution 1 for UpperTheory.P2.bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T03:55:33.033165+00:00
-- url     : https://prove2.me/submissions/441860f0-0fd1-4d9c-aef4-621cc63d5713

import Definitions.hex_29.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
import Definitions.hex_7f.hex_44.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingCupPullback
import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
import Definitions.hex_b3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedCommStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Definitions.hex_13.hex_06.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoCore
import Theorems.hex_36.hex_72.Thm_UpperTheory_P2_cast_cast
import Theorems.hex_c9.hex_ce.Thm_UpperTheory_P2_cast_neg
import Theorems.hex_5a.hex_1b.Thm_UpperTheory_P2_gc
import Theorems.hex_21.hex_06.Thm_UpperTheory_P2_mvd_cast
import Theorems.hex_c1.hex_ed.Thm_UpperTheory_P2_mvd_neg
import Theorems.hex_a6.hex_95.Thm_GlobalTheory_EtC_DescLoc_key
import Theorems.hex_3d.hex_f7.Thm_GlobalTheory_PrAcyc_key
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_53.hex_ae.Thm_UpperTheory_mayerVietorisConnecting_cup_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
open UpperTheory UpperTheory.P2
variable {q : ℕ} [NeZero q]
variable {E X W₁ W₂ : Spc} (π : X ⟶ E) (f₁ : W₁ ⟶ X) (f₂ : W₂ ⟶ X)
namespace UpperTheory.P2
theorem _root_.solution (hc : Cover2 (ZMod q) f₁ f₂) (ξ : Ht q X (1 + 1) 1) (κ : Ht q (pullback f₁ f₂) 1 1)
    (hd : IsMVd f₁ f₂ (tw q 1) 1 κ ξ ∨ IsMVd f₁ f₂ (tw q 1) 1 κ (-ξ)) {m j : ℤ} (b : Ht q E m j) :
    IsMVd f₁ f₂ (tw q (j + 1)) (m + 1) (cup q (pull _ (pullback.fst f₁ f₂ ≫ f₁ ≫ π) _ _ b) κ)
        ((cup q (pull _ π _ _ b) ξ).cast (by ring) rfl) ∨
      IsMVd f₁ f₂ (tw q (j + 1)) (m + 1) (cup q (pull _ (pullback.fst f₁ f₂ ≫ f₁ ≫ π) _ _ b) κ)
        (-(cup q (pull _ π _ _ b) ξ).cast (by ring) rfl) := by
  have hB : pull _ (pullback.fst f₁ f₂ ≫ f₁) _ _ (pull _ π _ _ b) = pull _ (pullback.fst f₁ f₂ ≫ f₁ ≫ π) _ _ b := by
    rw [← pull_comp, Category.assoc]
  set B := pull _ (pullback.fst f₁ f₂ ≫ f₁ ≫ π) _ _ b
  set P := pull _ π _ _ b
  have key : ∀ x : Ht q X (1 + 1) 1, IsMVd f₁ f₂ (tw q 1) 1 κ x →
      IsMVd f₁ f₂ (tw q (j + 1)) (m + 1) ((1 * m).negOnePow • cup q B κ) ((cup q P x).cast (by ring) rfl) := by
    intro x hx
    have h := UpperTheory.mayerVietorisConnecting_cup_pullback q f₁ f₂ hc 1 m 1 j κ x P hx
    rw [hB] at h
    have h' := mvd_cast (q := q) f₁ f₂ (n := 1 + m) (n' := m + 1) (i := 1 + j) (i' := j + 1) (by ring) (by ring) (by ring) h
    rw [gc, cast_cast, ← cast_cast (hn := (by ring : 1 + 1 + m = m + (1 + 1))) (hi := (by ring : 1 + j = j + 1)), gc, show ((1 + 1) * m).negOnePow = 1 from ?_, one_smul] at h'
    · exact h'
    · exact Int.negOnePow_even _ ⟨m, by ring⟩
  have neg_both : ∀ {c : Ht q (pullback f₁ f₂) (m + 1) (j + 1)} {x : Ht q X (m + 1 + 1) (j + 1)},
      IsMVd f₁ f₂ (tw q (j + 1)) (m + 1) (-c) x → IsMVd f₁ f₂ (tw q (j + 1)) (m + 1) c (-x) := by
    intro c x h
    simpa using mvd_neg f₁ f₂ hc _ _ h
  set Y : Ht q X (m + 1 + 1) (j + 1) := (cup q P ξ).cast (by ring) rfl with hY
  have hY' : ((cup q P (-ξ)).cast (by ring) rfl : Ht q X (m + 1 + 1) (j + 1)) = -Y := by
    rw [map_neg, cast_neg]
  rcases Int.units_eq_one_or (1 * m).negOnePow with hs | hs <;> rcases hd with hd | hd
  · have := key _ hd; rw [hs, one_smul] at this; exact Or.inl this
  · have := key _ hd; rw [hs, one_smul, hY'] at this; exact Or.inr this
  · have := key _ hd; rw [hs, Units.neg_smul, one_smul] at this; exact Or.inr (neg_both this)
  · have := key _ hd; rw [hs, Units.neg_smul, one_smul, hY'] at this
    have h2 := neg_both this
    rw [neg_neg] at h2
    exact Or.inl h2
end UpperTheory.P2
