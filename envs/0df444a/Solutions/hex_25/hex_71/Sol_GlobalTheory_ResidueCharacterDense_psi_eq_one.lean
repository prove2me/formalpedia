-- Prove2me | solution 1 for GlobalTheory.ResidueCharacterDense.psi_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:51:06.638321+00:00
-- url     : https://prove2.me/submissions/699d10cf-078c-4883-88d3-a9816ec8347d

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_92.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_T2SpaceIsNonarchimedeanLocalFieldSingleBlock
import Theorems.hex_d1.hex_c1.Thm_GlobalTheory_ResidueCharacterDense_exists_int_of_norm_le
import Theorems.hex_21.hex_65.Thm_GlobalTheory_ResidueCharacterDense_psi_eq
import Theorems.hex_0c.hex_a8.Thm_GlobalTheory_ResidueCharacterDense_exp_int
import Theorems.hex_c6.hex_aa.Thm_GlobalTheory_ResidueCharacterDense_exists_mul_pow_int
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.ResidueCharacterDense
open Formalism.MainNotions.S.Loc
namespace GlobalTheory.ResidueCharacterDense
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (hE : Module.finrank F E = 2) {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)}
    (A : LocAt F E sig p) {l : ℕ} (hl : l.Prime) (hp : resChar p ≠ l) (y : E)
    (hy : IsIntegral ℤ y) (k : ℕ) : A.psiE (A.ιE (y / (l : E) ^ k)) = 1 := by
  have := A.ellPrime
  have := A.qlFin
  have := A.char0
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨a, ⟨n, hn⟩, h2, h3⟩ := psi_eq hE A (y / (l : E) ^ k)
  have e1 : y / (l : E) ^ k = ((l : F) ^ k)⁻¹ • y := by
    rw [Algebra.smul_def]; simp [div_eq_inv_mul]
  have e2 : A.ιF (Algebra.trace F E (y / (l : E) ^ k)) =
      ((l : ℚ_[resChar p]) ^ k)⁻¹ • A.ιF (Algebra.trace F E y) := by
    rw [e1, map_smul, Algebra.smul_def, Algebra.smul_def]; simp
  have i1 : IsIntegral ℤ (Algebra.trace ℚ_[resChar p] A.Fp (A.ιF (Algebra.trace F E y))) :=
    Algebra.isIntegral_trace ((Algebra.isIntegral_trace hy).map A.ιF.toIntAlgHom)
  have n1 : ‖(l : ℚ_[resChar p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes A.ellPrime.out hl).mpr hp
  have n2 : ‖Algebra.trace ℚ_[resChar p] A.Fp (A.ιF (Algebra.trace F E (y / (l : E) ^ k)))‖ ≤ 1 := by
    rw [e2, map_smul, norm_smul, norm_inv, norm_pow, n1]
    simpa using norm_le_one_of_isIntegral i1
  have n3 : ‖(a : ℚ_[resChar p])‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max _ _ |>.trans (max_le n2 ((norm_neg _).trans_le h2))
    simpa using this
  obtain ⟨m, hm⟩ := exists_mul_pow_int a _ n hn n le_rfl
  obtain ⟨c, rfl⟩ := exists_int_of_norm_le a n m hm n3
  rw [h3, exp_int]
end GlobalTheory.ResidueCharacterDense
