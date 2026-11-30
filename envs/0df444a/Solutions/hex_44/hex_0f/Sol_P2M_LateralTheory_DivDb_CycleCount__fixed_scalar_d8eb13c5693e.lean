-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_CycleCount__fixed_scalar_d8eb13c5693e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:56:56.55696+00:00
-- url     : https://prove2.me/submissions/8e8c102a-76b8-461a-b56f-24f37882a048

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8c.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowEig
import Definitions.hex_ed.hex_b1.Def_Development_EtaleCohomology_DivisorCycles_CycleCount2
import Theorems.hex_90.hex_40.Thm_P2M_LateralTheory_DivDb_CycleCount__mem_fixSp_a561da9cd37e
import Theorems.hex_c5.hex_48.Thm_P2M_LateralTheory_DivDb_CycleCount__eig_in_1e3950a4dedb
import Theorems.hex_4d.hex_03.Thm_P2M_LateralTheory_DivDb_CycleCount__aeval_eig_69e49c8c0530

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycleCount₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
namespace LateralTheory.DivDb.CycleCount₂
theorem _root_.solution [IsAlgClosed C] {n : ℕ} (p : Fin n → Mat C N) (y : Mat C N) (π : Equiv.Perm (Fin n))
    (hS : Sys p) (hπ : ∀ j, y * p j = p (π j) * y) (hdeg : Deg n y) (hD : Disj y π p)
    (f : Fin n → C) (hf : Function.Injective f) (hfe : ∀ i, ∃ w : Fin N → C, w ≠ 0 ∧
      y *ᵥ w = f i • w ∧ ∀ k, ¬ π.SameCycle i k → p k *ᵥ w = 0) (i : Fin n) (hi : π i = i) :
    ∃ c : C, y * p i = c • p i := by
  classical
  obtain ⟨q, hq0, hqd, hqy⟩ := hdeg
  have hroot : ∀ l (w : Fin N → C), w ≠ 0 → y *ᵥ w = l • w → q.eval l = 0 := by
    intro l w hw h
    have := aeval_eig y l w h q
    rw [hqy, Matrix.zero_mulVec] at this
    exact (smul_eq_zero.mp this.symm).resolve_right hw
  have hsub : Finset.univ.image f ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw0, hwe, -⟩ := hfe i'
    rw [Multiset.mem_toFinset, mem_roots hq0]; exact hroot _ w hw0 hwe
  have hcard : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have h1 : q.roots.toFinset.card ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
  have h2 : Multiset.card q.roots ≤ n := (Polynomial.card_roots' q).trans hqd
  have h3 := Finset.card_le_card hsub
  have hnd : q.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have heq : Finset.univ.image f = q.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have honly : ∀ l (u : Fin N → C), u ≠ 0 → p i *ᵥ u = u → y *ᵥ u = l • u → l = f i := by
    intro l u hu hpu hyu
    have : l ∈ Finset.univ.image f := by
      rw [heq, Multiset.mem_toFinset, mem_roots hq0]; exact hroot l u hu hyu
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp this
    by_cases hc : π.SameCycle i i'
    · rw [hc.eq_of_left hi]
    · exfalso
      obtain ⟨w, hw0, hwe, hws⟩ := hfe i'
      refine hD i i' hc (f i') u w hu hw0 hyu hwe ?_ hws
      intro k hk
      have hki : k ≠ i := fun h => hk (h ▸ Equiv.Perm.SameCycle.refl _ _)
      rw [← hpu, Matrix.mulVec_mulVec, hS.1.ortho hki, Matrix.zero_mulVec]
  set l := f i
  have hlroot : q.IsRoot l := by obtain ⟨w, hw0, hwe, -⟩ := hfe i; exact hroot _ w hw0 hwe
  set q' := q /ₘ (X - Polynomial.C l)
  have hqq : q = q' * (X - Polynomial.C l) := by
    rw [mul_comm]; exact ((mul_divByMonic_eq_iff_isRoot).mpr hlroot).symm
  have hq'l : q'.eval l ≠ 0 := by
    intro h0
    have hdvd : (X - Polynomial.C l) ^ 2 ∣ q := by
      obtain ⟨r, hr⟩ := (Polynomial.dvd_iff_isRoot).mpr h0
      exact ⟨r, by rw [hqq, hr]; ring⟩
    have h4 := (le_rootMultiplicity_iff hq0).mpr hdvd
    rw [← count_roots] at h4
    have h5 := (Multiset.nodup_iff_count_le_one.mp hnd) l
    omega
  have hcomm : y * p i = p i * y := by rw [hπ, hi]
  have hc2 : aeval y q' * y = y * aeval y q' := by
    have := congrArg (aeval y) (mul_comm q' X)
    simpa [aeval_X] using this
  have hinj : ∀ u, p i *ᵥ u = u → aeval y q' *ᵥ u = 0 → u = 0 := by
    intro u hu hq'u
    by_contra hu0
    let W : Submodule C (Fin N → C) := fixSp (p i) ⊓ LinearMap.ker (Matrix.toLin' (aeval y q'))
    have hWm : ∀ x ∈ W, y *ᵥ x ∈ W := by
      intro x hx
      rw [Submodule.mem_inf, mem_fixSp, LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
      refine ⟨?_, ?_⟩
      · rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hx.1]
      · rw [Matrix.mulVec_mulVec, hc2, ← Matrix.mulVec_mulVec, hx.2, Matrix.mulVec_zero]
    obtain ⟨u', hu'W, hu'0, c, hc⟩ := eig_in W y hWm ⟨u, by
      rw [Submodule.mem_inf, mem_fixSp, LinearMap.mem_ker, Matrix.toLin'_apply]; exact ⟨hu, hq'u⟩, hu0⟩
    rw [Submodule.mem_inf, mem_fixSp, LinearMap.mem_ker, Matrix.toLin'_apply] at hu'W
    have hcl : c = l := honly c u' hu'0 hu'W.1 hc
    have h6 := aeval_eig y c u' hc q'
    rw [hu'W.2, hcl] at h6
    exact hq'l ((smul_eq_zero.mp h6.symm).resolve_right hu'0)
  refine ⟨l, ?_⟩
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun u => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.smul_mulVec]
  have hc3 : p i * (y - l • 1) = (y - l • 1) * p i := by
    rw [mul_sub, sub_mul, ← hcomm, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have h4 : aeval y q' * (y - l • 1) = 0 := by
    rw [← hqy, hqq, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have hz := hinj ((y - l • 1) *ᵥ (p i *ᵥ u)) (by
      simp only [Matrix.mulVec_mulVec]; rw [← mul_assoc, hc3, mul_assoc, (hS.1.idem i).eq])
    (by simp only [Matrix.mulVec_mulVec]; rw [← mul_assoc, h4, Matrix.zero_mul, Matrix.zero_mulVec])
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, Matrix.mulVec_mulVec] at hz
  exact hz
end LateralTheory.DivDb.CycleCount₂
