-- Prove2me | Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:55:54.51006+00:00
-- url     : https://prove2.me/theorems/067db2b5-b27c-5ae0-bb8a-20b3982116fe
-- title:
--   Ne Zero Of Norm
-- statement:
--   Definitions and structural lemmas for Ne Zero Of Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/NeZeroOfNorm.lean

import Definitions.hex_45.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_PairsK
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_13.hex_6c.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_omega_sq
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply


set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.G (unitBall)
namespace CalcPAux
variable {p : ℕ} [Fact p.Prime]
def Zc (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] := (Int.castRingHom ℂ_[p]).range.topologicalClosure
variable (dK : ℕ) (ι : ℂ ≃+* ℂ_[p])
def em (mn : ℤ × ℤ) : ℂ_[p] × ℂ_[p] :=
  (ι ((mn.1 : ℂ) + (mn.2 : ℂ) * omegaK dK), ι ((mn.1 : ℂ) + (mn.2 : ℂ) * (1 - omegaK dK)))
theorem em_add (a b : ℤ × ℤ) : em dK ι a + em dK ι b = em dK ι (a.1 + b.1, a.2 + b.2) := by
  refine Prod.ext ?_ ?_
  · show ι _ + ι _ = ι _
    rw [← map_add]
    congr 1
    push_cast
    ring
  · show ι _ + ι _ = ι _
    rw [← map_add]
    congr 1
    push_cast
    ring
theorem em_neg (a : ℤ × ℤ) : -em dK ι a = em dK ι (-a.1, -a.2) := by
  refine Prod.ext ?_ ?_
  · show -ι _ = ι _
    rw [← map_neg]
    congr 1
    push_cast
    ring
  · show -ι _ = ι _
    rw [← map_neg]
    congr 1
    push_cast
    ring
theorem em_int (k : ℤ) : em dK ι (k, 0) = ((k : ℂ_[p]), (k : ℂ_[p])) := by
  refine Prod.ext ?_ ?_
  · show ι _ = _
    simp
  · show ι _ = _
    simp
theorem em_swap (a : ℤ × ℤ) : (em dK ι a).swap = em dK ι (a.1 + a.2, -a.2) := by
  refine Prod.ext ?_ ?_
  · show ι _ = ι _
    congr 1
    push_cast
    ring
  · show ι _ = ι _
    congr 1
    push_cast
    ring
variable {dK}
theorem omega_sq' (hmod : dK % 4 = 3) :
    omegaK dK ^ 2 = omegaK dK - (((((dK : ℤ) + 1) / 4 : ℤ)) : ℂ) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (dK : ℤ) + 1 = 4 * k := ⟨((dK : ℤ) + 1) / 4, by omega⟩
  have hdiv : ((dK : ℤ) + 1) / 4 = k := by omega
  have hk' : (dK : ℂ) + 1 = 4 * (k : ℂ) := by exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) hk
  rw [hdiv, Formalism.L2.Th1.D.CurveNormEndomorphisms.omega_sq]
  linear_combination (-1 / 4 : ℂ) * hk'
theorem em_mul (hmod : dK % 4 = 3) (a b : ℤ × ℤ) : em dK ι a * em dK ι b =
    em dK ι (a.1 * b.1 - a.2 * b.2 * (((dK : ℤ) + 1) / 4), a.1 * b.2 + b.1 * a.2 + a.2 * b.2) := by
  have h := omega_sq' hmod
  refine Prod.ext ?_ ?_
  · show ι _ * ι _ = ι _
    rw [← map_mul]
    congr 1
    push_cast at h ⊢
    linear_combination ((a.2 : ℂ) * (b.2 : ℂ)) * h
  · show ι _ * ι _ = ι _
    rw [← map_mul]
    congr 1
    push_cast at h ⊢
    linear_combination ((a.2 : ℂ) * (b.2 : ℂ)) * h
def S0 (hmod : dK % 4 = 3) : Subring (ℂ_[p] × ℂ_[p]) where
  carrier := Set.range (em dK ι)
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, (em_mul ι hmod a b).symm⟩
  one_mem' := ⟨(1, 0), by rw [em_int]; simp⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, (em_add dK ι a b).symm⟩
  zero_mem' := ⟨(0, 0), by rw [em_int]; simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (em_neg dK ι a).symm⟩
def OO (hmod : dK % 4 = 3) : Subring (ℂ_[p] × ℂ_[p]) := (S0 ι hmod).topologicalClosure
theorem swap_mem (hmod : dK % 4 = 3) {z : ℂ_[p] × ℂ_[p]} (hz : z ∈ OO ι hmod) :
    z.swap ∈ OO ι hmod :=
  map_mem_closure continuous_swap hz (by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (em_swap dK ι a).symm⟩)
@[reducible] def starOO (hmod : dK % 4 = 3) : StarRing (OO ι hmod) where
  star z := ⟨z.1.swap, swap_mem ι hmod z.2⟩
  star_involutive z := Subtype.ext (Prod.swap_swap z.1)
  star_mul a b := Subtype.ext (by
    show (a.1 * b.1).swap = b.1.swap * a.1.swap
    rw [mul_comm]
    rfl)
  star_add a b := Subtype.ext rfl
def tau (hmod : dK % 4 = 3) : OO ι hmod →+* ℂ_[p] :=
  (RingHom.fst ℂ_[p] ℂ_[p]).comp (OO ι hmod).subtype
def Dn (hmod : dK % 4 = 3) : Set (OO ι hmod) :=
  {z | ∃ a : ℤ × ℤ, ¬ (p : ℤ) ∣ normInt dK a.1 a.2 ∧ z.1 = em dK ι a}
end CalcPAux
end Formalism.L2.Th1.Top


