-- Prove2me | Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:53:33.513234+00:00
-- url     : https://prove2.me/theorems/f8dd5615-c311-5fc7-8c90-cc4f75a7daf8
-- title:
--   Good Ring
-- statement:
--   Definitions and structural lemmas for Good Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodRing.lean

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Matrix Classical
namespace GlobalTheory.SUCong
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
def piIdeal (S : Subring A) (ϖ : A) : Ideal S := Ideal.span {x : S | (x : A) = ϖ}
abbrev Res (S : Subring A) (ϖ : A) : Type := S ⧸ piIdeal S ϖ
def red (S : Subring A) (ϖ : A) (a : A) : Res S ϖ :=
  if h : a ∈ S then Ideal.Quotient.mk _ ⟨a, h⟩ else 0
def InPow (S : Subring A) (ϖ : A) (k : ℕ) (a : A) : Prop := ∃ s ∈ S, a = ϖ ^ k * s
def congSU (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (k : ℕ) : Subgroup (GL n A) where
  carrier := {g | g ∈ Formalism.UG.UJ σ H ∧ (g : Matrix n n A).det = 1 ∧
    (∀ i j, (g : Matrix n n A) i j ∈ S) ∧ (∀ i j, ((g⁻¹ : GL n A) : Matrix n n A) i j ∈ S) ∧
    ∀ i j, InPow S ϖ k (((g : Matrix n n A) - 1) i j)}
  one_mem' := by
    refine ⟨one_mem _, by simp, fun i j => ?_, fun i j => ?_, fun i j => ⟨0, zero_mem _, by simp⟩⟩
    · simp only [Units.val_one, one_apply]; split_ifs <;> simp [one_mem, zero_mem]
    · simp only [inv_one, Units.val_one, one_apply]; split_ifs <;> simp [one_mem, zero_mem]
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, by rw [Units.val_mul, det_mul, ha.2.1, hb.2.1, one_mul], fun i j => ?_,
      fun i j => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, mul_apply]
      exact Subring.sum_mem _ fun l _ => mul_mem (ha.2.2.1 i l) (hb.2.2.1 l j)
    · rw [_root_.mul_inv_rev, Units.val_mul, mul_apply]
      exact Subring.sum_mem _ fun l _ => mul_mem (hb.2.2.2.1 i l) (ha.2.2.2.1 l j)
    · have e : ((a * b : GL n A) : Matrix n n A) - 1 =
          (a : Matrix n n A) * ((b : Matrix n n A) - 1) + ((a : Matrix n n A) - 1) := by
        rw [Units.val_mul, Matrix.mul_sub, Matrix.mul_one, sub_add_sub_cancel]
      rw [e, Matrix.add_apply, mul_apply]
      choose s hs he using hb.2.2.2.2
      choose t ht hte using ha.2.2.2.2
      refine ⟨(∑ l, (a : Matrix n n A) i l * s l j) + t i j,
        add_mem (Subring.sum_mem _ fun l _ => mul_mem (ha.2.2.1 i l) (hs l j)) (ht i j), ?_⟩
      rw [hte, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [he]; ring
  inv_mem' {a} ha := by
    refine ⟨inv_mem ha.1, ?_, ha.2.2.2.1, by simpa using ha.2.2.1, fun i j => ?_⟩
    · have h := congrArg Matrix.det (Units.inv_mul a)
      rwa [Matrix.det_mul, ha.2.1, mul_one, Matrix.det_one] at h
    · have e : ((a⁻¹ : GL n A) : Matrix n n A) - 1 =
          -(((a⁻¹ : GL n A) : Matrix n n A) * ((a : Matrix n n A) - 1)) := by
        rw [Matrix.mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, neg_sub]
      rw [e, Matrix.neg_apply, mul_apply]
      choose t ht hte using ha.2.2.2.2
      refine ⟨-(∑ l, ((a⁻¹ : GL n A) : Matrix n n A) i l * t l j),
        neg_mem (Subring.sum_mem _ fun l _ => mul_mem (ha.2.2.2.1 i l) (ht l j)), ?_⟩
      rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hte]; ring
def levMap (S : Subring A) (ϖ : A) (k : ℕ) (g : Matrix n n A) : Matrix n n (Res S ϖ) :=
  fun i j => if h : InPow S ϖ k ((g - 1) i j) then red S ϖ (Classical.choose h) else 0
def skewTr (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) : Set (Matrix n n (Res S ϖ)) :=
  {Y | ∃ X : Matrix n n A, (∀ i j, X i j ∈ S) ∧ (∀ i j, Y i j = red S ϖ (X i j)) ∧
    (∀ i j, InPow S ϖ 1 ((Formalism.UG.cT σ X * H + H * X) i j)) ∧ InPow S ϖ 1 X.trace}
def GoodRing (S : Subring A) (σ : A →+* A) (ϖ : A) (q : ℕ) : Prop :=
  (∀ a, σ (σ a) = a) ∧ (∀ s ∈ S, σ s ∈ S) ∧ ϖ ∈ S ∧ σ ϖ = ϖ ∧ (∀ a : A, ϖ * a = 0 → a = 0) ∧
  (∃ w ∈ S, w + σ w = 1 ∧ (∃ u ∈ S, (w - σ w) * u = 1) ∧
    ∀ s ∈ S, ∃ a ∈ S, ∃ b ∈ S, σ a = a ∧ σ b = b ∧ s = a + b * w) ∧
  (∀ a ∈ S, σ a = a → (¬ InPow S ϖ 1 a) → ∃ b ∈ S, a * b = 1) ∧
  Nat.card {x : Res S ϖ // ∃ a ∈ S, σ a = a ∧ x = red S ϖ a} = q
def GoodForm (S : Subring A) (σ : A →+* A) (H : Matrix n n A) : Prop :=
  (∀ i j, H i j ∈ S) ∧ Formalism.UG.cT σ H = H ∧ ∃ H' : Matrix n n A, (∀ i j, H' i j ∈ S) ∧ H * H' = 1
end GlobalTheory.SUCong
namespace GlobalTheory.SUCong
section Concrete
open IsDedekindDomain NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def intA (v : HeightOneSpectrum (𝓞 F)) : Subring (Fv F v ⊗[F] E) :=
  Subring.closure {y | ∃ a ∈ v.adicCompletionIntegers F, ∃ x : 𝓞 E, y = a ⊗ₜ[F] (x : E)}
end Concrete
end GlobalTheory.SUCong


