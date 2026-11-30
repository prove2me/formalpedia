-- Prove2me | solution 1 for PI.EntAtD.W.Br.bridge_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:29:03.898154+00:00
-- url     : https://prove2.me/submissions/98d63ffa-9251-4e6d-831c-c05dfb1c5d2b

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_32.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Bridge
import Theorems.hex_4f.hex_4b.Thm_PI_EntAtD_W_Br_coeff_lapT
import Theorems.hex_b1.hex_b0.Thm_PI_EntAtD_W_Br_symm_add_single
import Theorems.hex_90.hex_01.Thm_PI_EntAtD_W_Br_symm_inr
import Theorems.hex_e8.hex_ca.Thm_PI_EntAtD_W_Br_acon_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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


section
noncomputable section
open scoped BigOperators
open Classical
namespace PI.EntAtD.W
open PI.EntAtD
namespace Br
variable {H : Type} {N0 N1 : ℕ}
variable [Fintype H]
variable [DecidableEq H]
private theorem prod_factorial_eq_succ_mul_of_update (n n' : H → ℕ) (s : H) (hn : ∀ u, n u = n' u + if u = s then 1 else 0) :
    (∏ u : H, ((n u).factorial : ℤ)) = ((n' s : ℤ) + 1) * ∏ u : H, ((n' u).factorial : ℤ) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun u => ((n u).factorial : ℤ)) (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ (fun u => ((n' u).factorial : ℤ)) (Finset.mem_univ s)]
  have h1 : ∀ u ∈ (Finset.univ : Finset H).erase s, ((n u).factorial : ℤ) = ((n' u).factorial : ℤ) := by
    intro u hu
    rw [hn u, if_neg (Finset.ne_of_mem_erase hu), add_zero]
  rw [Finset.prod_congr rfl h1]
  try dsimp only
  rw [hn s, if_pos rfl, Nat.factorial_succ]
  push_cast
  ring
private theorem bal_zero_iff (k : ZV H N0 N1 →₀ ℕ) : Bal N0 N1 (fun _ => 0) k ↔ k = 0 := by
  unfold Bal
  constructor
  · rintro ⟨h1, h2⟩
    have hT : ∀ t a b, k ((true, t), a, b) = 0 := by
      intro t a b
      have h : ∑ a : Fin N0, ∑ b : Fin N1, k ((true, t), a, b) = 0 := h2 t
      rw [Finset.sum_eq_zero_iff] at h
      have h' := h a (Finset.mem_univ _)
      rw [Finset.sum_eq_zero_iff] at h'
      exact h' b (Finset.mem_univ _)
    ext ⟨⟨bb, t⟩, a, b⟩
    cases bb
    · simp [h1 t a b, hT t a b]
    · simp [hT t a b]
  · rintro rfl
    exact ⟨fun _ _ _ => rfl, fun _ => by simp⟩
end Br
end PI.EntAtD.W
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
open PI.EntAtD.W.Br
variable {H : Type} {N0 N1 : ℕ}
variable [Fintype H]
variable [DecidableEq H]
namespace PI.EntAtD.W.Br
theorem _root_.solution (L : List H) (P : PolyXZ H N0 N1) (m : XV H N0 →₀ ℕ) (κ : ZV H N0 N1 →₀ ℕ) :
    (∏ t : H, ((L.count t).factorial : ℤ)) * Acon P m κ (fun t => L.count t) =
      MvPolynomial.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (m, κ)) ((L.map (lapT N0 N1)).prod P) := by
  induction L generalizing κ with
  | nil =>
    simp only [List.count_nil, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, one_mul,
      List.map_nil, List.prod_nil, (show ∀ (x : PolyXZ H N0 N1), (1 : Module.End ℤ (PolyXZ H N0 N1)) x = x from fun _ => rfl)]
    unfold Acon
    have key : ∀ μ : XZ (Bool × H) N0 N1 →₀ ℕ,
        (xpart μ = m ∧ κ ≤ zpart μ ∧ Bal N0 N1 (fun _ => 0) (zpart μ - κ)) ↔
          μ = Finsupp.sumFinsuppEquivProdFinsupp.symm (m, κ) := by
      intro μ
      rw [bal_zero_iff, tsub_eq_zero_iff_le]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hz : zpart μ = κ := le_antisymm h3 h2
        rw [← h1, ← hz]
        simp [xpart, zpart]
      · rintro rfl
        simp [xpart, zpart]
    rw [Finset.sum_eq_single (Finsupp.sumFinsuppEquivProdFinsupp.symm (m, κ))]
    · rw [if_pos ((key _).2 rfl)]
      simp [zpart, binomF]
    · intro μ _ hne
      rw [if_neg (fun h => hne ((key μ).1 h))]
    · intro hν
      rw [if_pos ((key _).2 rfl)]
      have h0 : MvPolynomial.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (m, κ)) P = 0 := by
        by_contra h
        exact hν (MvPolynomial.mem_support_iff.2 h)
      rw [h0, zero_mul, zero_mul]
  | cons s L ih =>
    have hn : ∀ u, (s :: L).count u = L.count u + if u = s then 1 else 0 := by
      intro u
      by_cases h : u = s
      · subst h
        simp [List.count_cons]
      · simp [List.count_cons, h, Ne.symm h]
    rw [prod_factorial_eq_succ_mul_of_update (fun u => (s :: L).count u) (fun u => L.count u) s hn]
    rw [List.map_cons, List.prod_cons, (show ∀ (f g : Module.End ℤ (PolyXZ H N0 N1)) (x : PolyXZ H N0 N1), (f * g) x = f (g x) from fun _ _ _ => rfl), coeff_lapT]
    simp only [symm_add_single, symm_inr, ← ih]
    rw [mul_right_comm, acon_step P m κ (fun u => (s :: L).count u) (fun u => L.count u) s
      (fun u => by rw [hn u]; split_ifs <;> rfl),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
end PI.EntAtD.W.Br
