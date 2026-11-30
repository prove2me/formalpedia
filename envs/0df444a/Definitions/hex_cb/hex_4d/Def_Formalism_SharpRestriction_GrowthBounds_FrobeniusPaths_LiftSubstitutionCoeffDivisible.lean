-- Prove2me | Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:19:17.753527+00:00
-- url     : https://prove2.me/theorems/cb4de291-8d8d-4d52-a0de-17a9c732f82c
-- title:
--   Lift Substitution Coeff Divisible
-- statement:
--   Definitions and structural lemmas for Lift Substitution Coeff Divisible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
section Good
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}
def goodSub (w : O) (δ : (σ →₀ ℕ) → ℕ) (h0 : δ 0 = 0) (hadd : ∀ a b, δ (a + b) = δ a + δ b) :
    Subalgebra O (MvPolynomial σ (KK O)) where
  carrier := {P | ∀ m, ∃ a : O, P.coeff m = algebraMap O (KK O) (w ^ δ m * a)}
  mul_mem' := by
    intro P Q hP hQ m
    classical
    rw [coeff_mul]
    choose a ha using hP
    choose b hb using hQ
    refine ⟨∑ x ∈ antidiagonal m, a x.1 * b x.2, ?_⟩
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [ha, hb, ← map_mul]
    congr 1
    rw [← (mem_antidiagonal.mp hx), hadd, pow_add]; ring
  add_mem' := by
    intro P Q hP hQ m
    obtain ⟨a, ha⟩ := hP m; obtain ⟨b, hb⟩ := hQ m
    exact ⟨a + b, by rw [coeff_add, ha, hb, ← map_add]; congr 1; ring⟩
  algebraMap_mem' := by
    intro c m
    classical
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    by_cases h : 0 = m
    · subst h; exact ⟨c, by simp [h0]⟩
    · exact ⟨0, by simp [h]⟩
end Good
section Sig
variable (p f : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p f) O] {k : ℕ}
def psiO (s : ℤ) : WF p f →+* O := (algebraMap (WF p f) O).comp (sigPow p f s)
end Sig
section PartB
variable (p f : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p f) O] {k : ℕ}
lemma degUS_eq_sum_ite {ι : Type} (LL : LiftLetters ι) (r : ℕ) (m : ι × Fin k →₀ ℕ) :
    degUS LL r m = m.sum (fun v n =>
      if (LL.vec v.1 = true ∧ r ≤ v.2.val) ∨ (LL.vec v.1 = false ∧ v.2.val < r) then n else 0) := rfl
lemma degUS_zero {ι : Type} (LL : LiftLetters ι) (r : ℕ) : degUS (k := k) LL r 0 = 0 := by
  rw [degUS_eq_sum_ite, Finsupp.sum_zero_index]
lemma degUS_add {ι : Type} (LL : LiftLetters ι) (r : ℕ) (a b : ι × Fin k →₀ ℕ) :
    degUS LL r (a + b) = degUS LL r a + degUS LL r b := by
  rw [degUS_eq_sum_ite, degUS_eq_sum_ite, degUS_eq_sum_ite]
  apply Finsupp.sum_add_index'
  · intro v
    split_ifs <;> rfl
  · intro v b1 b2
    split_ifs <;> simp
def usSub {ι : Type} (w : O) (LL : LiftLetters ι) (r : ℕ) : Subalgebra O (MvPolynomial (ι × Fin k) (KK O)) :=
  goodSub w (degUS LL r) (degUS_zero LL r) (degUS_add LL r)
end PartB
section PartA
variable (p f : ℕ) [Fact p.Prime] {k : ℕ}
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p f) O]
open Classical in

def dW {ι : Type} (w : O) (LL : LiftLetters ι) (r : ℕ) (l : ι) (b : Fin k) : O :=
  if (LL.vec l = true ∧ r ≤ b.val) ∨ (LL.vec l = false ∧ b.val < r) then w else 1
def NO {ι : Type} (LL : LiftLetters ι) (g g' : Matrix (Fin k) (Fin k) (WF p f)) (l : ι) (c b : Fin k) : O :=
  if LL.vec l then psiO p f O (LL.pos l) ((g'⁻¹ * g) c b) else psiO p f O (LL.pos l) ((g⁻¹ * g') b c)
def Theta {ι : Type} (A : ι → Fin k → Fin k → O) :
    MvPolynomial (ι × Fin k) (KK O) →ₐ[KK O] MvPolynomial (ι × Fin k) (KK O) :=
  aeval fun v => ∑ c : Fin k, X (v.1, c) * C (algebraMap O (KK O) (A v.1 c v.2))
def intSub (σ : Type) : Subalgebra O (MvPolynomial σ (KK O)) :=
  goodSub (1 : O) (fun _ => 0) rfl (fun _ _ => rfl)
end PartA
end Formalism.MainNotions.LemmaBAlt


