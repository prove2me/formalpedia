-- Prove2me | Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:50:16.577365+00:00
-- url     : https://prove2.me/theorems/786388b5-663c-5508-83bf-ae1b1c8379eb
-- title:
--   Bridge CSB
-- statement:
--   Definitions and structural lemmas for Bridge CSB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_3c.hex_c3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_mul_apply
import Theorems.hex_00.hex_77.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_row
import Theorems.hex_5f.hex_c2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_sq
import Theorems.hex_27.hex_be.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_inv
import Theorems.hex_0b.hex_2d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_nset_iff
import Theorems.hex_ed.hex_d8.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_sgn_mul_self
import Theorems.hex_62.hex_6b.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_sgn_tau
import Theorems.hex_d7.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_tau_tau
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
section
open MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeCSB
def HaarLieN : Prop :=
  ∀ (k r : ℕ) (κ : ℝ≥0∞), κ ≠ 0 → κ ≠ ⊤ →
    Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.Nset k r) (Formalism.MainNotions.S.haarLie (Formalism.QuantumDeterminants.Nset k r) κ)
def ShearMP : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ht : ι → ℕ) (S : (ι → ℝ) → (ι → ℝ)), Measurable S →
    (∀ (i : ι) (x y : ι → ℝ), (∀ j, ht j < ht i → x j = y j) → S x i - x i = S y i - y i) →
    MeasurePreserving S volume volume
end Formalism.MainNotions.BridgeCSB
end
section
open MeasureTheory Matrix
open scoped ENNReal
namespace Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
def mulP (p : Mt k r × Mt k r) : Mt k r := fun i j => (Matrix.of p.1 * Matrix.of p.2) i j
def hPart (x : Mt k r) : Mt k r := fun i j =>
  if (r ≤ i.val ∧ i.val ≤ r + k) ∧ (r ≤ j.val ∧ j.val ≤ r + k) then x i j else if i = j then 1 else 0
def dag (x : Mt k r) : Mt k r := fun i j => (Hpk k r * (Matrix.of x)ᴴ * Hpk k r) i j
theorem dag_mul_self {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UH (Hpk k r)) :
    Matrix.of (dag (k := k) (r := r) g) * g = 1 := by
  have h1 : gᴴ * Hpk k r * g = Hpk k r := hg
  show Hpk k r * gᴴ * Hpk k r * g = 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, h1, hpk_sq]
theorem dag_eq_inv {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UH (Hpk k r)) :
    Matrix.of (dag (k := k) (r := r) g) = g⁻¹ := (Matrix.inv_eq_left_inv (dag_mul_self hg)).symm
def splitP (x : Mt k r) : Mt k r × Mt k r := (hPart x, mulP (dag (hPart x), x))
end Formalism.MainNotions.BridgeCSB
end
section
open MeasureTheory Matrix
open scoped ENNReal
namespace Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
end Formalism.MainNotions.BridgeCSB
end
section
open MeasureTheory
namespace Formalism.MainNotions.BridgeCSB
end Formalism.MainNotions.BridgeCSB
end
section
open Matrix
namespace Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
def dg (k r : ℕ) (i : Fin (2 * r + k + 1)) : ℕ :=
  if i.val < r then i.val else if i.val ≤ r + k then r else i.val - k
theorem dg_le (i : Fin (2 * r + k + 1)) : dg k r i ≤ 2 * r := by
  have := i.isLt; unfold dg; split_ifs <;> omega
theorem tau_val (i : Fin (2 * r + k + 1)) :
    (tau k r i).val = if i.val < r ∨ r + k < i.val then 2 * r + k - i.val else i.val := rfl
theorem dg_tau (i : Fin (2 * r + k + 1)) : dg k r (tau k r i) = 2 * r - dg k r i := by
  have := i.isLt
  unfold dg
  rw [tau_val]
  split_ifs <;> omega
abbrev Mat (k r : ℕ) := Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ
def Fil (p : ℕ) (X : Mat k r) : Prop := ∀ i j, dg k r j < dg k r i + p → X i j = 0
theorem Fil.mono {p q : ℕ} {X : Mat k r} (hpq : p ≤ q) (h : Fil q X) : Fil p X :=
  fun i j hij => h i j (by omega)
theorem Fil.zero (p : ℕ) : Fil p (0 : Mat k r) := fun _ _ _ => rfl
theorem Fil.add {p : ℕ} {X Y : Mat k r} (hX : Fil p X) (hY : Fil p Y) : Fil p (X + Y) :=
  fun i j h => by rw [Matrix.add_apply, hX i j h, hY i j h, add_zero]
theorem Fil.smul {p : ℕ} {X : Mat k r} (c : ℂ) (hX : Fil p X) : Fil p (c • X) :=
  fun i j h => by rw [Matrix.smul_apply, hX i j h, smul_zero]
theorem Fil.sum {p : ℕ} {ι : Type*} (s : Finset ι) (X : ι → Mat k r) (h : ∀ a ∈ s, Fil p (X a)) :
    Fil p (∑ a ∈ s, X a) := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun a ha => h a ha i j hij
theorem Fil.mul {a b : ℕ} {X Y : Mat k r} (hX : Fil a X) (hY : Fil b Y) : Fil (a + b) (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : dg k r l < dg k r i + a
  · rw [hX i l hl, zero_mul]
  · rw [hY l j (by omega), mul_zero]
theorem Fil.one : Fil 0 (1 : Mat k r) := by
  intro i j h
  rw [Matrix.one_apply, if_neg]
  intro e; rw [e] at h; omega
theorem Fil.eq_zero {X : Mat k r} {p : ℕ} (hp : 2 * r + 1 ≤ p) (h : Fil p X) : X = 0 := by
  ext i j
  exact h i j (by have := dg_le (k := k) (r := r) j; omega)
theorem Fil.pow {X : Mat k r} (hX : Fil 1 X) (m : ℕ) : Fil m (X ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact Fil.one
  | succ m ih => rw [pow_succ]; exact ih.mul hX
theorem exp_eq_sum {X : Mat k r} (hX : Fil 1 X) :
    NormedSpace.exp X = ∑ m ∈ Finset.range (2 * r + 2), ((m.factorial : ℂ)⁻¹) • X ^ m := by
  have h : X ^ (2 * r + 2) = 0 := (hX.pow _).eq_zero (by omega)
  rw [NormedSpace.exp_eq_tsum ℂ]
  simp only []
  rw [tsum_eq_sum (s := Finset.range (2 * r + 2))]
  intro m hm
  have hm2 : 2 * r + 2 ≤ m := by simpa using hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm2
  rw [pow_add, h]
  simp
theorem Fil.exp_sub_one {X : Mat k r} (hX : Fil 1 X) : Fil 1 (NormedSpace.exp X - 1) := by
  rw [exp_eq_sum hX, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
  refine Fil.sum _ _ fun m _ => Fil.smul _ ?_
  exact (hX.pow (m + 1)).mono (by omega)
def adjH (X : Mat k r) : Mat k r := Hpk k r * Xᴴ * Hpk k r
theorem adjH_apply (X : Mat k r) (i j : Fin (2 * r + k + 1)) :
    adjH X i j = sgn k r i * star (X (tau k r j) (tau k r i)) * sgn k r j := by
  unfold adjH
  rw [Matrix.mul_assoc, hpk_mul_apply, Matrix.mul_apply, Finset.sum_eq_single (tau k r j)]
  · rw [hpk_row, tau_tau, if_pos rfl, sgn_tau, Matrix.conjTranspose_apply]; ring
  · intro m _ hm
    rw [hpk_row, if_neg, mul_zero]
    intro e; apply hm; rw [e, tau_tau]
  · intro h'; exact absurd (Finset.mem_univ _) h'
theorem star_sgn (i : Fin (2 * r + k + 1)) : star (sgn k r i) = sgn k r i := by
  unfold sgn; split_ifs <;> simp
theorem adjH_mul (X Y : Mat k r) : adjH (X * Y) = adjH Y * adjH X := by
  unfold adjH
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Hpk k r) (Hpk k r), hpk_sq, Matrix.one_mul]
theorem adjH_adjH (X : Mat k r) : adjH (adjH X) = X := by
  ext i j
  rw [adjH_apply, adjH_apply, tau_tau, tau_tau, sgn_tau, sgn_tau, star_mul, star_mul, star_star, star_sgn, star_sgn]
  have hi := sgn_mul_self (k := k) (r := r) i
  have hj := sgn_mul_self (k := k) (r := r) j
  calc sgn k r i * (sgn k r i * (X i j * sgn k r j)) * sgn k r j = (sgn k r i * sgn k r i) * (sgn k r j * sgn k r j) * X i j := by ring
    _ = X i j := by rw [hi, hj]; ring
theorem adjH_one : adjH (1 : Mat k r) = 1 := by
  unfold adjH; rw [Matrix.conjTranspose_one, Matrix.mul_one, hpk_sq]
theorem adjH_add (X Y : Mat k r) : adjH (X + Y) = adjH X + adjH Y := by
  unfold adjH; rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
theorem adjH_smul (c : ℂ) (X : Mat k r) : adjH (c • X) = star c • adjH X := by
  unfold adjH; rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
theorem adjH_pow (X : Mat k r) (m : ℕ) : adjH (X ^ m) = adjH X ^ m := by
  induction m with
  | zero => simp [adjH_one]
  | succ m ih => rw [pow_succ, adjH_mul, ih, ← pow_succ']
theorem adjH_sum {ι : Type*} (s : Finset ι) (X : ι → Mat k r) : adjH (∑ a ∈ s, X a) = ∑ a ∈ s, adjH (X a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adjH]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, adjH_add, ih]
theorem Fil.adjH {p : ℕ} {X : Mat k r} (h : Fil p X) : Fil p (adjH X) := by
  intro i j hij
  rw [adjH_apply, h (tau k r j) (tau k r i) (by
    rw [dg_tau, dg_tau]; have := dg_le (k := k) (r := r) i; have := dg_le (k := k) (r := r) j; omega), star_zero,
    mul_zero, zero_mul]
theorem mem_UH_iff (g : Mat k r) : g ∈ UH (Hpk k r) ↔ adjH g * g = 1 := by
  constructor
  · intro h; exact dag_mul_self h
  · intro h
    show gᴴ * Hpk k r * g = Hpk k r
    have := congrArg (fun M => Hpk k r * M) h
    simp only [Matrix.mul_one, adjH] at this
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Hpk k r) (Hpk k r), hpk_sq, Matrix.one_mul,
      ← Matrix.mul_assoc] at this
    exact this
theorem adjH_exp {X : Mat k r} (hX : Fil 1 X) : adjH (NormedSpace.exp X) = NormedSpace.exp (adjH X) := by
  rw [exp_eq_sum hX, exp_eq_sum hX.adjH, adjH_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [adjH_smul, adjH_pow]
  congr 1
  simp
end Formalism.MainNotions.BridgeCSB
end
section
open Matrix
namespace Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
theorem mem_N_iff (g : Mat k r) : g ∈ Nset k r ↔ g ∈ UH (Hpk k r) ∧ Fil 1 (g - 1) := by
  rw [nset_iff]
  constructor
  · rintro ⟨hU, hc⟩
    refine ⟨hU, fun i j hij => ?_⟩
    rw [Matrix.sub_apply, Matrix.one_apply]
    have hi := i.isLt
    have hj := j.isLt
    by_cases hjk : j.val ≤ r + k
    · rw [hc i j hjk (by unfold dg at hij; split_ifs at hij <;> omega), sub_self]
    · have hg' : adjH g ∈ Nset k r := by
        have := mem_n_inv ((nset_iff g).2 ⟨hU, hc⟩)
        rwa [← dag_eq_inv hU] at this
      have hc' := ((nset_iff _).1 hg').2
      have hi2 : r + k < i.val := by unfold dg at hij; split_ifs at hij <;> omega
      have e : g i j = adjH (adjH g) i j := by rw [adjH_adjH]
      have hτi : (tau k r i).val = 2 * r + k - i.val := by
        rw [tau_val, if_pos (Or.inr (by unfold dg at hij; split_ifs at hij <;> omega))]
      have hτj : (tau k r j).val = 2 * r + k - j.val := by rw [tau_val, if_pos (Or.inr (by omega))]
      rw [e, adjH_apply, hc' (tau k r j) (tau k r i) (by omega) (by unfold dg at hij; split_ifs at hij <;> omega)]
      by_cases hij' : i = j
      · subst hij'
        rw [if_pos rfl, if_pos rfl, star_one, mul_one, sgn_mul_self, sub_self]
      · rw [if_neg (fun e' => hij' (by rw [← tau_tau (k := k) (r := r) i, ← e', tau_tau])), if_neg hij', star_zero,
          mul_zero, zero_mul, sub_zero]
  · rintro ⟨hU, hF⟩
    refine ⟨hU, fun i j hj hi => ?_⟩
    have := hF i j (by unfold dg; split_ifs <;> omega)
    rw [Matrix.sub_apply, Matrix.one_apply, sub_eq_zero] at this
    exact this
def lieN (k r : ℕ) : Set (Mat k r) := {X | Fil 1 X ∧ adjH X + X = 0}
theorem lieN_smul {X : Mat k r} (hX : X ∈ lieN k r) (t : ℝ) : ((t : ℂ) • X) ∈ lieN k r := by
  refine ⟨hX.1.smul _, ?_⟩
  rw [adjH_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, hX.2, smul_zero]
theorem exp_mem_N {X : Mat k r} (hX : X ∈ lieN k r) : NormedSpace.exp X ∈ Nset k r := by
  rw [mem_N_iff]
  refine ⟨?_, hX.1.exp_sub_one⟩
  rw [mem_UH_iff, adjH_exp hX.1, eq_neg_of_add_eq_zero_left hX.2, Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_exp X).map Matrix.detMonoidHom)
theorem exp_smul_inj {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • A) = NormedSpace.exp ((t : ℂ) • B)) : A = B := by
  letI : SeminormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedAlgebra
  have hA : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) (NormedSpace.exp ((0 : ℝ) • A) * A) 0 :=
    hasDerivAt_exp_smul_const A 0
  have hB : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • B)) (NormedSpace.exp ((0 : ℝ) • B) * B) 0 :=
    hasDerivAt_exp_smul_const B 0
  have e : (fun u : ℝ => NormedSpace.exp (u • A)) = fun u : ℝ => NormedSpace.exp (u • B) := by
    funext u
    have hu : ∀ M : Matrix (Fin d) (Fin d) ℂ, u • M = ((u : ℂ) • M) := fun M => (Complex.coe_smul u M).symm
    rw [hu, hu]
    exact h u
  rw [e] at hA
  have := hA.unique hB
  simpa using this
theorem entry_zero_of_const' {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) (c : ℂ)
    (h : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • X) i j = c) : X i j = 0 := by
  letI : SeminormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedAlgebra
  have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X)) (NormedSpace.exp ((0 : ℝ) • X) * X) 0 :=
    hasDerivAt_exp_smul_const X 0
  let L : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have h2 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (L ∘ fun u : ℝ => NormedSpace.exp (u • X)) = fun _ => c := by
    funext u
    have hu : (u • X) = ((u : ℂ) • X) := (Complex.coe_smul u X).symm
    simp only [Function.comp, hu]
    exact h u
  rw [h3] at h2
  have h4 := h2.unique (hasDerivAt_const (0 : ℝ) c)
  have h5 : (NormedSpace.exp ((0 : ℝ) • X) * X) i j = 0 := h4
  simpa using h5
theorem hpk_inv : (Hpk k r)⁻¹ = Hpk k r := Matrix.inv_eq_left_inv hpk_sq
theorem isUnit_hpk : IsUnit (Hpk k r) := ⟨⟨Hpk k r, Hpk k r, hpk_sq, hpk_sq⟩, rfl⟩
theorem adjH_exp_gen (A : Mat k r) : adjH (NormedSpace.exp A) = NormedSpace.exp (adjH A) := by
  unfold adjH
  rw [← Matrix.exp_conjTranspose]
  conv_lhs => rw [← hpk_inv (k := k) (r := r)]
  conv_rhs => rw [show Hpk k r * Aᴴ * Hpk k r = Hpk k r * Aᴴ * (Hpk k r)⁻¹ by rw [hpk_inv]]
  rw [Matrix.exp_conj _ _ isUnit_hpk, hpk_inv]
theorem lieOf_N : lieOf (Nset k r) = lieN k r := by
  ext X
  constructor
  · intro hX
    have hadj : adjH X = -X := by
      apply exp_smul_inj
      intro t
      have hg := hX t
      have hU := ((mem_N_iff _).1 hg).1
      have h1 : adjH (NormedSpace.exp ((t : ℂ) • X)) = (NormedSpace.exp ((t : ℂ) • X))⁻¹ :=
        Matrix.inv_eq_left_inv ((mem_UH_iff _).1 hU) |>.symm
      rw [adjH_exp_gen, adjH_smul, Complex.star_def, Complex.conj_ofReal, ← Matrix.exp_neg] at h1
      rw [h1, smul_neg]
    have hcol : ∀ i j : Fin (2 * r + k + 1), j.val ≤ r + k → (j.val ≤ i.val ∨ r ≤ i.val) → X i j = 0 := by
      intro i j hj hi
      exact entry_zero_of_const' X i j (if i = j then 1 else 0) fun t => ((nset_iff _).1 (hX t)).2 i j hj hi
    refine ⟨fun i j hij => ?_, by rw [hadj, neg_add_cancel]⟩
    have hi := i.isLt
    have hj := j.isLt
    by_cases hjk : j.val ≤ r + k
    · exact hcol i j hjk (by unfold dg at hij; split_ifs at hij <;> omega)
    · have hi2 : r + k < i.val := by unfold dg at hij; split_ifs at hij <;> omega
      have hτi : (tau k r i).val = 2 * r + k - i.val := by
        rw [tau_val, if_pos (Or.inr (by unfold dg at hij; split_ifs at hij <;> omega))]
      have hτj : (tau k r j).val = 2 * r + k - j.val := by rw [tau_val, if_pos (Or.inr (by omega))]
      have e : X i j = -(adjH X i j) := by rw [hadj, Matrix.neg_apply, neg_neg]
      rw [e, adjH_apply, hcol (tau k r j) (tau k r i) (by omega) (by unfold dg at hij; split_ifs at hij <;> omega),
        star_zero, mul_zero, zero_mul, neg_zero]
  · intro hX t
    exact exp_mem_N (lieN_smul hX t)
def Pg (p : ℕ) (M : Mat k r) : Mat k r := fun i j => if dg k r j = dg k r i + p then M i j else 0
theorem Fil.Pg (p : ℕ) (M : Mat k r) : Fil p (Pg p M) := by
  intro i j hij
  unfold Formalism.MainNotions.BridgeCSB.Pg
  rw [if_neg (by omega)]
theorem Pg_add (p : ℕ) (A B : Mat k r) : Pg p (A + B) = Pg p A + Pg p B := by
  ext i j
  rw [Matrix.add_apply]
  unfold Pg
  split_ifs
  · rfl
  · rw [add_zero]
theorem Pg_adjH (p : ℕ) (M : Mat k r) : Pg p (adjH M) = adjH (Pg p M) := by
  ext i j
  rw [adjH_apply]
  unfold Pg
  have hi := dg_le (k := k) (r := r) i
  have hj := dg_le (k := k) (r := r) j
  by_cases e : dg k r j = dg k r i + p
  · rw [if_pos e, if_pos (by rw [dg_tau, dg_tau]; omega), adjH_apply]
  · rw [if_neg e, if_neg (by rw [dg_tau, dg_tau]; omega), star_zero, mul_zero, zero_mul]
theorem lieN_add {X Y : Mat k r} (hX : X ∈ lieN k r) (hY : Y ∈ lieN k r) : X + Y ∈ lieN k r := by
  refine ⟨hX.1.add hY.1, ?_⟩
  rw [adjH_add]
  have := congrArg₂ (· + ·) hX.2 hY.2
  simp only [add_zero] at this
  rw [← this]; abel
theorem zero_mem_lieN : (0 : Mat k r) ∈ lieN k r := ⟨Fil.zero _, by simp [adjH]⟩
end Formalism.MainNotions.BridgeCSB
end
section
set_option linter.style.haveILetI false
open Matrix
namespace Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
def lieNS (k r : ℕ) : Submodule ℝ (Mat k r) where
  carrier := lieN k r
  add_mem' := lieN_add
  zero_mem' := zero_mem_lieN
  smul_mem' := fun c X hX => by
    show c • X ∈ lieN k r
    rw [← Complex.coe_smul]; exact lieN_smul hX c
theorem Pg_apply (p : ℕ) (M : Mat k r) (i j : Fin (2 * r + k + 1)) :
    Pg p M i j = if dg k r j = dg k r i + p then M i j else 0 := rfl
theorem Pg_smul (p : ℕ) (c : ℝ) (M : Mat k r) : Pg p (c • M) = c • Pg p M := by
  ext i j
  rw [Matrix.smul_apply, Pg_apply, Pg_apply, Matrix.smul_apply]
  split_ifs
  · rfl
  · rw [smul_zero]
theorem Pg_zero (p : ℕ) : Pg p (0 : Mat k r) = 0 := by
  ext i j; rw [Pg_apply, Matrix.zero_apply]; split_ifs <;> rfl
theorem Pg_mem {X : Mat k r} (hX : X ∈ lieN k r) (p : ℕ) : Pg p X ∈ lieN k r := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [Pg_apply]
    split_ifs with h
    · exact hX.1 i j hij
    · rfl
  · have := congrArg (Pg p) hX.2
    rw [Pg_add, Pg_adjH, Pg_zero] at this
    exact this
def PgL (p : ℕ) : Mat k r →ₗ[ℝ] Mat k r where
  toFun := Pg p
  map_add' := Pg_add p
  map_smul' := Pg_smul p
def nP (p : ℕ) : Submodule ℝ (Mat k r) := (lieNS k r).map (PgL p)
theorem nP_le_nW (p : ℕ) : nP (k := k) (r := r) p ≤ lieNS k r := by
  rintro _ ⟨X, hX, rfl⟩
  exact Pg_mem hX p
abbrev Ix (k r : ℕ) := Σ p : Fin (2 * r + 1), Fin (Module.finrank ℝ (nP (k := k) (r := r) p))
def bs (p : Fin (2 * r + 1)) : Module.Basis (Fin (Module.finrank ℝ (nP (k := k) (r := r) p))) ℝ (nP (k := k) (r := r) p) :=
  Module.finBasis ℝ _
def htI (i : Ix k r) : ℕ := i.1.val
def bv (i : Ix k r) : Mat k r := ((bs i.1 i.2 : nP (k := k) (r := r) i.1) : Mat k r)
theorem bv_mem (i : Ix k r) : bv i ∈ nP (k := k) (r := r) i.1 := (bs i.1 i.2).2
def Lc : (Ix k r → ℝ) →ₗ[ℝ] Mat k r := ∑ i : Ix k r, (LinearMap.proj i).smulRight (bv i)
theorem Lc_apply (x : Ix k r → ℝ) : Lc x = ∑ i, x i • bv i := by
  simp [Lc, LinearMap.sum_apply]
theorem Lc_mem (x : Ix k r → ℝ) : Lc x ∈ lieN k r := by
  rw [Lc_apply]
  exact Submodule.sum_mem (lieNS k r) fun i _ => Submodule.smul_mem _ _ (nP_le_nW _ (bv_mem i))
end Formalism.MainNotions.BridgeCSB
end
section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
namespace Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
def Ex (x : Ix k r → ℝ) : Mt k r := fun i j => NormedSpace.exp (Lc x) i j
section Cont
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end Cont
def nuN (k r : ℕ) : Measure (Mt k r) := (volume : Measure (Ix k r → ℝ)).map Ex
end Formalism.MainNotions.BridgeCSB
end
section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
namespace Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
open MeasureTheory.Measure
section Cont2
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end Cont2
def RL : Mat k r →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool) where
  toFun X := (WithLp.equiv 2 _).symm (realifyFun X)
  map_add' X Y := by
    ext p
    rcases p with ⟨i, j, b⟩
    cases b <;> simp [realifyFun]
  map_smul' c X := by
    ext p
    rcases p with ⟨i, j, b⟩
    cases b <;> simp [realifyFun]
theorem lieE_N : lieE (Nset k r) = (lieNS k r).map RL := by
  unfold lieE
  rw [lieOf_N]
  have : (fun X => (WithLp.equiv 2 _).symm (realifyFun X)) '' lieN k r = (RL : Mat k r → _) '' (lieNS k r : Set (Mat k r)) := rfl
  rw [this, Submodule.span_image, Submodule.span_eq]
def eL : (Ix k r → ℝ) →ₗ[ℝ] lieE (Nset k r) :=
  (RL ∘ₗ Lc).codRestrict (lieE (Nset k r)) fun x => by rw [lieE_N]; exact ⟨Lc x, Lc_mem x, rfl⟩
end Formalism.MainNotions.BridgeCSB
end
section
open MeasureTheory
open scoped ENNReal NNReal
namespace Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S
end Formalism.MainNotions.BridgeCSB
end
section
open MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.BasicNotions
def vmOfGm (V0 : ∀ r, ValMap 0 r) (Gm : Formalism.MainNotions.HereditaryPositivity.GM) : ∀ k r, ValMap k r
  | 0, r => V0 r
  | k0 + 1, r => (Gm k0 r).toValMap
end Formalism.MainNotions.BridgeCSB
end


