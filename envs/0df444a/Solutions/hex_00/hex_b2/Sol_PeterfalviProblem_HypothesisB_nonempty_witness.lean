-- Prove2me | solution 1 for PeterfalviProblem.HypothesisB.nonempty_witness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:10.213264+00:00
-- url     : https://prove2.me/submissions/3cb5f795-d2d2-4d7d-a3e9-6e2f0868d52f

import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Theorems.hex_63.hex_7f.Thm_PeterfalviProblem_conj_smul_map

set_option autoImplicit false
open PeterfalviProblem
open scoped Pointwise
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
namespace HypothesisB
theorem _root_.solution (hB : HypothesisB p q G) (hq : q.Prime)
    (hA : ¬ q ∣ p - 1) : Nonempty (Witness p q G) := by
  obtain ⟨σ, hσ, Q, hQfin, hQcomm, hQp, y, hyQ, hP0Q, hP0U⟩ := hB
  exact ⟨{
    sigma := σ
    sigma_injective := hσ
    Q := Q
    Q_finite := hQfin
    Q_commutative := hQcomm
    Q_pPrime := hQp
    y := y⁻¹
    y_mem_Q := Q.inv_mem hyQ
    P := (normOneFrobeniusKernel p q).map σ
    U := (normOneFrobeniusComplement p q).map σ
    P0 := (primeLine p q).map σ
    sigma_P_eq_P := rfl
    sigma_U_eq_U := rfl
    sigma_P0_eq_P0 := rfl
    P0_normalizes_Q := hP0Q
    P0_conj_y_normalizes_U := by rw [conj_smul_map]; exact hP0U
    q_prime := hq
    q_not_dvd := hA }⟩
end HypothesisB
end PeterfalviProblem
