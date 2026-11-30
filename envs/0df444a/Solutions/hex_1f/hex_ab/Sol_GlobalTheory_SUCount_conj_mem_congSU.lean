-- Prove2me | solution 1 for GlobalTheory.SUCount.conj_mem_congSU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:58:19.588778+00:00
-- url     : https://prove2.me/submissions/06c51c54-a695-45ca-9ff3-506a388d753b

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepsModKM
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeRealCompletion
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceIffCompletion
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitary
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
import Theorems.hex_0a.hex_19.Thm_GlobalTheory_SUCount_coe_toAd
import Theorems.hex_8a.hex_f9.Thm_GlobalTheory_SUCount_isSA_toAd
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_UCls_Model_isUA_inv
import Theorems.hex_11.hex_cd.Thm_GlobalTheory_UCls_Model_isUA_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SUCount
open GlobalTheory.UCls.Model GlobalTheory.SUVol.TamModel
open scoped Pointwise nonZeroDivisors TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.SUCount
theorem _root_.solution {G : Matrix (Fin r) (Fin r) E} {L : Set (Fin r → E)}
    {t : GL (Fin r) (RA (maximalRealSubfield E) E)} (ht : IsSA G (t : Matrix (Fin r) (Fin r) _))
    {β : GL (Fin r) E} (hβ : β ∈ ratStab G L (t : Matrix (Fin r) (Fin r) _)) :
    t⁻¹ * toAd E r β * t ∈ congSU G L 1 := by
  have hβ' := isSA_toAd (G := G) (γ := β) ⟨hβ.1, hβ.2.1⟩
  have back : ∀ z, z ∈ (t : Matrix (Fin r) (Fin r) _).mulVec '' (hat (maximalRealSubfield E) L : Set _) →
      ((t⁻¹ : GL (Fin r) _) : Matrix (Fin r) (Fin r) _) *ᵥ z ∈ hat (maximalRealSubfield E) L := by
    rintro z ⟨y, hy, rfl⟩
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]; exact hy
  refine ⟨⟨?_, fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
    exact isUA_mul _ G (isUA_mul _ G (isUA_inv _ G ht.1) hβ'.1) ht.1
  · refine ⟨_, sub_mem ?_ hx, (one_smul _ _).symm⟩
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact back _ ((hβ.2.2 _).2 ⟨x, hx, rfl⟩)
  · have h1 := back _ ((((ratStab G L _).inv_mem hβ).2.2 _).2 ⟨x, hx, rfl⟩)
    refine ⟨_, h1, ?_⟩
    rw [← coe_toAd, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
      ← Units.val_mul, map_inv]
    have : t⁻¹ * toAd E r β * t * t⁻¹ * (toAd E r β)⁻¹ * t = 1 := by group
    rw [this, Units.val_one, one_mulVec]
  · have h1 := congrArg Matrix.det t.inv_mul
    rw [det_mul, ht.2, mul_one, det_one] at h1
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, ht.2, coe_toAd, hβ'.2, mul_one, mul_one]
    exact h1
end GlobalTheory.SUCount
