-- Prove2me | Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
-- name    : Nikodym_LowerBound_Algebra_BaseChange
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:35:38.761142+00:00
-- url     : https://prove2.me/theorems/798a0f22-c536-59d0-9ffd-4a9d24847d29
-- title:
--   Base Change
-- statement:
--   Definitions and structural lemmas for Base Change, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
section CoeffProj
theorem coeff_sum_monomial_proj (π : K' →ₗ[K] K) (g' : MvPolynomial (Fin d) K')
    (β : Fin d →₀ ℕ) :
    (∑ α ∈ g'.support, monomial α (π (g'.coeff α))).coeff β = π (g'.coeff β) := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]
noncomputable def coeffProj (π : K' →ₗ[K] K) :
    MvPolynomial (Fin d) K' →ₗ[K] MvPolynomial (Fin d) K where
  toFun g' := ∑ α ∈ g'.support, monomial α (π (g'.coeff α))
  map_add' g h := by
    ext β
    rw [coeff_add, coeff_sum_monomial_proj, coeff_sum_monomial_proj, coeff_sum_monomial_proj,
      coeff_add, map_add]
  map_smul' c g := by
    ext β
    rw [RingHom.id_apply, coeff_smul, coeff_sum_monomial_proj, coeff_sum_monomial_proj,
      coeff_smul, map_smul]
end CoeffProj
section Comap
end Comap
section Hilbert
end Hilbert
section Jets
end Jets
end Nikodym.LowerBound


