-- Prove2me | solution 1 for CVQKD.Fock.normalizedCoherent_copy_split
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:11.818543+00:00
-- url     : https://prove2.me/submissions/3f9725dc-200e-4057-9ccd-aca71d8aba12

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Theorems.hex_89.hex_34.Thm_CVQKD_Fock_coherentSector_copy_split

noncomputable section

section
/-! Full coherent copy tensor identification through physical occupation coordinates.
Scalar coordinate series are absolutely summable because their actual Hilbert
series converge; no absolute summability of Hilbert norms is assumed. -/

open scoped BigOperators ComplexOrder TensorProduct
namespace CVQKD.Fock

private theorem unnormalizedCoherent_copy_split (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (A : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef) :
    modeRename (splitModes n m) (unnormalizedCoherent (n + m) A) =
      modeUnionTensorIsometry (unnormalizedCoherent n A ⊗ₜ[ℂ] unnormalizedCoherent m A) := by
  apply lp.ext
  funext d
  let d₁ : Occupation (PhysicalModes n) := (Finsupp.sumFinsuppEquivProdFinsupp d).1
  let d₂ : Occupation (PhysicalModes m) := (Finsupp.sumFinsuppEquivProdFinsupp d).2
  have hf := (lp.evalCLM ℂ (fun _ : Occupation (PhysicalModes n) => ℂ) 2 d₁).hasSum
    (hasSum_unnormalizedCoherent n hn A hA)
  have hg := (lp.evalCLM ℂ (fun _ : Occupation (PhysicalModes m) => ℂ) 2 d₂).hasSum
    (hasSum_unnormalizedCoherent m hm A hA)
  change HasSum (fun k => coherentSector n k A d₁) (unnormalizedCoherent n A d₁) at hf
  change HasSum (fun k => coherentSector m k A d₂) (unnormalizedCoherent m A d₂) at hg
  have hp := hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm
  rw [hf.tsum_eq, hg.tsum_eq] at hp
  have hs := (lp.evalCLM ℂ (fun _ : Occupation (PhysicalModes n ⊕ PhysicalModes m) => ℂ) 2 d).hasSum
    ((modeRename (splitModes n m)).toContinuousLinearEquiv.toContinuousLinearMap.hasSum
      (hasSum_unnormalizedCoherent (n + m) (by omega) A hA))
  change HasSum (fun k => modeRename (splitModes n m) (coherentSector (n+m) k A) d)
    (modeRename (splitModes n m) (unnormalizedCoherent (n+m) A) d) at hs
  have hterm (k : ℕ) : modeRename (splitModes n m) (coherentSector (n+m) k A) d =
      ∑ j ∈ Finset.range (k+1), coherentSector n j A d₁ * coherentSector m (k-j) A d₂ := by
    rw [coherentSector_copy_split]
    simp only [lp.coeFn_sum, Finset.sum_apply, modeUnionTensorIsometry_tmul_apply]
    rfl
  simp only [hterm] at hs
  exact hs.unique hp

/-- Determinant prefactors multiply over the number of physical copies. -/
private theorem coherentPrefactor_add (n m : ℕ) (A : ParameterMatrix) :
    coherentPrefactor (n+m) A = coherentPrefactor n A * coherentPrefactor m A :=
  pow_add _ n m
end CVQKD.Fock
end

/-! Full coherent copy tensor identification through physical occupation coordinates.
Scalar coordinate series are absolutely summable because their actual Hilbert
series converge; no absolute summability of Hilbert norms is assumed. -/
open scoped BigOperators ComplexOrder TensorProduct
open CVQKD
open CVQKD.Fock

theorem solution (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (A : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef) :
    modeRename (splitModes n m) (normalizedCoherent (n + m) A) =
      modeUnionTensorIsometry (normalizedCoherent n A ⊗ₜ[ℂ] normalizedCoherent m A) := by
  simp only [normalizedCoherent]
  rw [LinearMapClass.map_smul_of_tower, unnormalizedCoherent_copy_split n m hn hm A hA,
    coherentPrefactor_add]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (coherentPrefactor n A),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (coherentPrefactor m A),
    TensorProduct.smul_tmul_smul, map_smul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  exact_mod_cast (rfl : coherentPrefactor n A * coherentPrefactor m A = _)
