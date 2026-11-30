-- Prove2me | solution 1 for GlobalTheory.comm_iff_dualContraction_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:30.989875+00:00
-- url     : https://prove2.me/submissions/3a21d997-be10-4b87-b513-24d05d15b32e

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_54.hex_df.Thm_GlobalTheory_dualContraction_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.pderivEval_X


section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
namespace GlobalTheory
section Comodule
open CartierDual
variable {R C M M' : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
private theorem tensorToHom_rTensor (f : M →ₗ[R] M') (x : M ⊗[R] C) (w : CartierDual R C) :
    tensorToHom R M' C (f.rTensor C x) w = f (tensorToHom R M C x w) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul n m => simp
variable [Coalgebra R C]
end Comodule
section Augmented
variable {R : Type*} [CommRing R]
section Noncommutative
variable {D : Type*} [Ring D] [Algebra R D] {M : Type*} [AddCommGroup M] [Module R M] [Module D M]
  [IsScalarTower R D M]
end Noncommutative
variable {D D' : Type*} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']
end Augmented
section Invariants
variable {R H M : Type*} [CommRing R] [Semiring H] [Bialgebra R H] [Module.Finite R H]
  [Module.Projective R H] [AddCommGroup M] [Module R M]
end Invariants
section Unramified
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
end Unramified
section BaseChange
variable {R D : Type*} (K : Type*) [CommRing R] [CommRing D] [Algebra R D] [CommRing K]
  [Algebra R K]
variable {K}
end BaseChange
section GenericFibre
variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]
  (K : Type*) [Field K] [IsDomain R] [Algebra R K] [IsFractionRing R K]
  [Module.IsTorsionFree R D] [Algebra.FormallyUnramified K (K ⊗[R] D)]
  [Algebra.EssFiniteType K (K ⊗[R] D)]
end GenericFibre
section ComoduleBaseChange
open CartierDual
variable {R K H M M' : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [Module K M'] [IsScalarTower R K M']
variable [Semiring H] [Bialgebra R H] [Module.Finite R H] [Module.Projective R H] [IsCocomm R H]
end ComoduleBaseChange
section Cramer
open Matrix
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
open MvPowerSeries
variable {R : Type*} [CommRing R]
variable {D : Type*} [CommRing D] [Algebra R D]
end Cramer
universe u v w
section Examples
example : ¬ ∀ w : CartierDual ℤ (AddMonoidAlgebra ℤ (ZMod 2)),
    dualContraction (comul (R := ℤ)) w (AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℤ)) =
      w 1 • AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℤ) := fun h => by
  have h1 := h ((CartierDual.addMonoidAlgebraEquiv ℤ (ZMod 2)).symm (Pi.single 0 1))
  rw [dualContraction_apply, AddMonoidAlgebra.one_def] at h1
  simp [eq_comm] at h1
open MvPowerSeries in

example : ∃ ε : (MvPowerSeries Unit ℤ ⧸
      Ideal.span (Set.range fun _ : Unit => (2 + X ()) * (X () : MvPowerSeries Unit ℤ))) →ₐ[ℤ] ℤ,
    Ideal.Quotient.mk _ (2 + X ()) ∈ (RingHom.ker ε).annihilator ∧
      ε (Ideal.Quotient.mk _ (2 + X ())) = 2 := by
  have h := cramer_quotient (a := Matrix.of fun _ _ : Unit => (2 + X () : MvPowerSeries Unit ℤ))
    (f := fun _ : Unit => (2 + X ()) * X ()) (by simp)
  refine ⟨_, by simpa using h.2.1, ?_⟩
  simp [map_ofNat]
end Examples
end GlobalTheory
end
end

set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
open CartierDual
variable {R C M M' : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
namespace GlobalTheory
theorem _root_.solution [Module.Finite R C] [Module.Projective R C]
    {ρ : M →ₗ[R] M ⊗[R] C} {ρ' : M' →ₗ[R] M' ⊗[R] C} {f : M →ₗ[R] M'} :
    (∀ m, ρ' (f m) = f.rTensor C (ρ m)) ↔
      ∀ (w : CartierDual R C) (m : M), dualContraction ρ' w (f m) = f (dualContraction ρ w m) :=
  ⟨dualContraction_map, fun h m => eq_of_forall_tensorToHom fun w => by
    rw [tensorToHom_rTensor]; exact h w m⟩
end GlobalTheory
