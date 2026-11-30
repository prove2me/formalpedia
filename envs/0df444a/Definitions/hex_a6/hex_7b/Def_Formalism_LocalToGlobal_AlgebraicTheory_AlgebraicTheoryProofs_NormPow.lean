-- Prove2me | Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
-- name    : Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:22:28.855389+00:00
-- url     : https://prove2.me/theorems/a67bd52e-ab37-4bb7-8b3b-17f0bce0882f
-- title:
--   Norm Pow
-- statement:
--   Definitions and structural lemmas for Norm Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/NormPow.lean

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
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
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
namespace RepresentativeBijection
section Reps
variable {V : Type} [AddCommGroup V]
end Reps
section Slices
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
def sl (i : I) (w : M' → ℂ) : M → ℂ := fun m => w (e.symm (m, i))
def asm (f : I → M → ℂ) : M' → ℂ := fun m' => f (e m').2 (e m').1
theorem sl_asm (f : I → M → ℂ) (i : I) : sl e i (asm e f) = f i := by
  funext m
  simp [sl, asm]
theorem asm_sl (w : M' → ℂ) : asm e (fun i => sl e i w) = w := by
  funext m'
  simp [sl, asm]
theorem sl_add (i : I) (x y : M' → ℂ) : sl e i (x + y) = sl e i x + sl e i y := rfl
theorem sl_smul (i : I) (c : ℂ) (x : M' → ℂ) : sl e i (c • x) = c • sl e i x := rfl
def prodSub (A : AddSubgroup (M → ℂ)) : AddSubgroup (M' → ℂ) where
  carrier := {w | ∀ i, sl e i w ∈ A}
  zero_mem' := fun _ => A.zero_mem
  add_mem' := fun hx hy i => A.add_mem (hx i) (hy i)
  neg_mem' := fun hx i => A.neg_mem (hx i)
variable [DecidableEq I]
variable (H : Sesq (M → ℂ)) (H' : Sesq (M' → ℂ)) (hHd : ∀ x y, H' x y = ∑ i, H (sl e i x) (sl e i y))
include hHd
end Slices
section Std
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] [DecidableEq M] [DecidableEq M'] (e : M' ≃ M × I)
end Std
section Pow
variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [Fintype I] [DecidableEq I]
def eP (n I : Type) : Fin 4 × (n × I) ≃ (Fin 4 × n) × I := (Equiv.prodAssoc (Fin 4) n I).symm
def powEquiv {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M × I) (g : (M → ℂ) ≃ₗ[ℂ] (M → ℂ)) : (M' → ℂ) ≃ₗ[ℂ] (M' → ℂ) where
  toFun z := asm e fun i => g (sl e i z)
  invFun z := asm e fun i => g.symm (sl e i z)
  map_add' x y := by
    funext m'
    show g (sl e (e m').2 (x + y)) (e m').1 = g (sl e (e m').2 x) (e m').1 + g (sl e (e m').2 y) (e m').1
    rw [sl_add, map_add]; rfl
  map_smul' c x := by
    funext m'
    show g (sl e (e m').2 (c • x)) (e m').1 = c * g (sl e (e m').2 x) (e m').1
    rw [sl_smul, map_smul]; rfl
  left_inv z := by
    show asm e (fun i => g.symm (sl e i (asm e fun i => g (sl e i z)))) = z
    simp only [sl_asm, LinearEquiv.symm_apply_apply, asm_sl]
  right_inv z := by
    show asm e (fun i => g (sl e i (asm e fun i => g.symm (sl e i z)))) = z
    simp only [sl_asm, LinearEquiv.apply_symm_apply, asm_sl]
end Pow
end RepresentativeBijection
open RepresentativeBijection
end Formalism.L2.AlgTh


