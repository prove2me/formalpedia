-- Prove2me | solution 1 for GlobalTheory.HCChar.weylOrder_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:27:49.326202+00:00
-- url     : https://prove2.me/submissions/f85b70b2-1ac0-4c36-a70e-bb61c6a642bc

import Mathlib
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_ca.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylGroupOrderNeZero
import Theorems.hex_3c.hex_b0.Thm_GlobalTheory_HCChar_finite_comm_charpoly
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial GlobalTheory.Orb GlobalTheory.HCChar
open Formalism.REAL (UJ)
open GlobalTheory GlobalTheory.HCChar
namespace GlobalTheory.HCChar
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (T : Subgroup (UJ ε)), IsCartanSub T → weylOrder T ≠ 0 := by
  rintro n ε T ⟨s, hs, rfl⟩
  have hF := (finite_comm_charpoly hs).to_subtype
  have hinj : Function.Injective (ujMat ε) := Units.val_injective.comp Subtype.val_injective
  let φ : Subgroup.normalizer (cent s : Set (UJ ε)) →
      {M : Matrix (Fin n) (Fin n) ℂ | M * ujMat ε s = ujMat ε s * M ∧ M.charpoly = (ujMat ε s).charpoly} :=
    fun x => ⟨ujMat ε (x * s * x⁻¹), by
      have := mem_cent.1 ((Subgroup.mem_normalizer_iff.1 x.2 s).1 (mem_cent.2 rfl))
      rw [← map_mul, ← map_mul]
      exact congrArg _ this, by
      have := Matrix.charpoly_units_conj x.1.1 (ujMat ε s)
      rw [← Matrix.coe_units_inv] at this
      exact this⟩
  have hφ : ∀ x y, φ x = φ y → x⁻¹ * y ∈ (cent s).subgroupOf (Subgroup.normalizer (cent s : Set (UJ ε))) :=
    fun x y h => by
      have h1 : (x : UJ ε) * s * (x : UJ ε)⁻¹ = y * s * (y : UJ ε)⁻¹ := hinj (congrArg Subtype.val h)
      rw [Subgroup.mem_subgroupOf, mem_cent]
      push_cast
      calc (x : UJ ε)⁻¹ * y * s = (x : UJ ε)⁻¹ * (y * s * (y : UJ ε)⁻¹) * y := by group
        _ = s * ((x : UJ ε)⁻¹ * y) := by rw [← h1]; group
  have : Finite (Subgroup.normalizer (cent s : Set (UJ ε)) ⧸
      (cent s).subgroupOf (Subgroup.normalizer (cent s : Set (UJ ε)))) :=
    Finite.of_injective (fun q => φ q.out) fun q r h => by
      rw [← q.out_eq, ← r.out_eq]
      exact QuotientGroup.eq.2 (hφ _ _ h)
  exact Subgroup.index_ne_zero_of_finite
end GlobalTheory.HCChar
