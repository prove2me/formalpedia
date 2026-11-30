-- Prove2me | Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T10:00:59.891117+00:00
-- url     : https://prove2.me/theorems/7c5b643e-abc6-4965-b804-8c54469d9b6d
-- title:
--   Cayley Gaussian Integrals Congr Fact
-- statement:
--   Definitions and structural lemmas for Cayley Gaussian Integrals Congr Fact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyGaussianIntegralsCongrFact.lean

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_d5.hex_85.Thm_Formalism_L2_Th1_F_cmThetaEq
import Theorems.hex_e6.hex_6b.Thm_Formalism_L2_Th1_H_mem_stdLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply


set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
instance stdLat_fg (L : PeriodPair) (m : Type) [Finite m] : AddGroup.FG (stdLat L m) := by
  rw [← Module.Finite.iff_addGroup_fg]
  have : Module.Finite ℤ L.lattice := ZLattice.module_finite ℝ L.lattice
  let e : (m → L.lattice) ≃+ stdLat L m :=
    { toFun := fun f => ⟨fun i => (f i : ℂ), (mem_stdLat L m _).2 fun i => (f i).2⟩
      invFun := fun x i => ⟨x.1 i, (mem_stdLat L m _).1 x.2 i⟩
      left_inv := fun f => rfl
      right_inv := fun x => rfl
      map_add' := fun f g => rfl }
  exact Module.Finite.equiv e.toIntLinearEquiv
instance imgLat_fg {V : Type} [AddCommGroup V] [Module ℂ V] (g : V →ₗ[ℂ] V) (M : AddSubgroup V) [AddGroup.FG M] :
    AddGroup.FG (imgLat g M) :=
  AddGroup.fg_of_surjective (f := g.toAddMonoidHom.addSubgroupMap M) (g.toAddMonoidHom.addSubgroupMap_surjective M)
abbrev L7 : PeriodPair := cmL 1 1 7 one_pos (by norm_num) 1 one_ne_zero
abbrev th : ℂ := cmTheta 1 7
def uu : ℂ := th ^ 2 / 2
theorem th_rel : th ^ 2 = th - 2 ∧ th + conj th = 1 ∧ th * conj th = 2 := by
  have h := Formalism.L2.Th1.F.cmThetaEq 1 1 2 7 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have := h.1; push_cast at this; rw [this]; ring
  · have := h.2.1; push_cast at this; exact this
  · have := h.2.2; push_cast at this; rw [this]; ring
theorem uu_norm : uu * conj uu = 1 := by
  have h := th_rel.2.2
  simp only [uu, map_div₀, map_pow, map_ofNat]
  have : th ^ 2 / 2 * (conj th ^ 2 / 2) = (th * conj th) ^ 2 / 4 := by ring
  rw [this, h]; norm_num
theorem uu_ne : uu ≠ 0 := fun h => by have := uu_norm; rw [h] at this; simp at this
theorem th_im : th.im = Real.sqrt 7 / 2 := by
  simp [th, cmTheta]
theorem uu_ne_one : uu ≠ 1 := by
  intro h
  have h2 : th ^ 2 = 2 := by
    have := congrArg (· * 2) h
    simp only [uu] at this
    linear_combination this
  have h4 : th = 4 := by linear_combination h2 - th_rel.1
  have h5 := congrArg Complex.im h4
  rw [th_im] at h5
  have : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
  norm_num at h5
def smulU (m : Type) : (m → ℂ) ≃ₗ[ℂ] (m → ℂ) := LinearEquiv.smulOfNeZero ℂ _ uu uu_ne
variable (n : Type) [Fintype n] [DecidableEq n]
def gU : (Fin 4 × n → ℂ) ≃ₗ[ℂ] (Fin 4 × n → ℂ) := smulU (Fin 4 × n)
def alpha7 (m : Type) [Fintype m] [DecidableEq m] : (m → ℂ) → ℂ := alphaQ (Real.sqrt (7 : ℕ) / 2) (stdH L7 m)
theorem one_sub_inv_uu_ne : (1 : ℂ) - uu⁻¹ ≠ 0 := by
  intro h
  apply uu_ne_one
  have : uu⁻¹ = 1 := by linear_combination -h
  exact inv_eq_one.1 this
def AeU (m : Type) : (m → ℂ) ≃ₗ[ℂ] (m → ℂ) := LinearEquiv.smulOfNeZero ℂ _ (1 - uu⁻¹) one_sub_inv_uu_ne
def w3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ))
def phi3 (x : ZMod 3) : ℂ := w3 ^ (x.val ^ 2)
def b3 (x y : ZMod 3) : ℂ := w3 ^ (2 * x.val * y.val)
end Formalism.L2.Th1.H.Inh


