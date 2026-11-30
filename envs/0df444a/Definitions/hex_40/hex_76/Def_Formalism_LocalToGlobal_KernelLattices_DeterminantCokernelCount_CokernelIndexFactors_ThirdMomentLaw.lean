-- Prove2me | Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
-- name    : Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:34:25.943377+00:00
-- url     : https://prove2.me/theorems/4076e530-ca21-4e10-8eb4-7aa229ef80cb
-- title:
--   Third Moment Law
-- statement:
--   Definitions and structural lemmas for Third Moment Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
def chiRatio (χ : Γ →* Cˣ) (M M' : ℕ) (dg dg' dg₁ dg₂ : Γ) : C :=
  ((χ dg₁ ^ (M' : ℤ) * χ dg₂ ^ (-(M : ℤ))) / (χ dg ^ (M' : ℤ) * χ dg' ^ (-(M : ℤ))) : Cˣ)
def idxExp (M M' : ℕ) (a a' : ℤ) : ℤ := 2 * ((M' : ℤ) * a - (M : ℤ) * a')
section Val
variable {V : Type*} [Fintype V]
end Val
section Index
def matLat (O K : Type*) [CommRing O] [Field K] [Algebra O K] (N N' : ℕ) : AddSubgroup (Matrix (Fin N') (Fin N) K) where
  carrier := {x | ∀ i j, x i j ∈ (algebraMap O K).range}
  add_mem' := fun ha hb i j => Subring.add_mem _ (ha i j) (hb i j)
  zero_mem' := fun _ _ => Subring.zero_mem _
  neg_mem' := fun ha i j => Subring.neg_mem _ (ha i j)
def movHom (K : Type*) [Field K] {N N' : ℕ} (k : GL (Fin N) K) (k' : GL (Fin N') K) :
    Matrix (Fin N') (Fin N) K →+ Matrix (Fin N') (Fin N) K where
  toFun x := (k' : Matrix (Fin N') (Fin N') K) * x * ((k⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K)
  map_zero' := by simp
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
def movLat (O K : Type*) [CommRing O] [Field K] [Algebra O K] {N N' : ℕ} (k : GL (Fin N) K) (k' : GL (Fin N') K) :
    AddSubgroup (Matrix (Fin N') (Fin N) K) :=
  (matLat O K N N').map (movHom K k k')
def RelIndexFormula : Prop :=
  ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (ϖ : O), Irreducible ϖ → ∀ (Q : ℕ), Nat.card (IsLocalRing.ResidueField O) = Q →
    ∀ (N N' : ℕ) (k : GL (Fin N) K) (k' : GL (Fin N') K) (a a' : ℤ) (w w' : Oˣ),
      (k : Matrix (Fin N) (Fin N) K).det = algebraMap O K ϖ ^ a * algebraMap O K (w : O) →
      (k' : Matrix (Fin N') (Fin N') K).det = algebraMap O K ϖ ^ a' * algebraMap O K (w' : O) →
      matLat O K N N' ≤ movLat O K k k' →
      0 ≤ (N' : ℤ) * a - (N : ℤ) * a' ∧
        (matLat O K N N').relIndex (movLat O K k k') = Q ^ ((N' : ℤ) * a - (N : ℤ) * a').toNat
end Index
section IdxProof
alias card_quot_range_toLin' := DVRLatticeIndex.card_quot_range_toLin_clean
end IdxProof
section IdxMain
open scoped Matrix
end IdxMain
section Model
variable {F M : Type*} [AddCommGroup F] [Module C F] [AddCommGroup M] [Module C M]
def eNat (χ : Γ →* Cˣ) (M₀ M₀' : ℕ) (dg dg' : Γ) (Th : M) : M :=
  (((χ dg ^ (M₀' : ℤ) * χ dg' ^ (-(M₀ : ℤ)) : Cˣ) : C)) • Th
def xiNat (χ : Γ →* Cˣ) (M₀ M₀' : ℕ) (dg₁ dg₂ : Γ) (ΞTh : F →ₗ[C] M) : F →ₗ[C] M :=
  (((χ dg₁ ^ (M₀' : ℤ) * χ dg₂ ^ (-(M₀ : ℤ)) : Cˣ) : C)) • ΞTh
def MapsToUpToSign (ΞTh : F →ₗ[C] M) (oneYP : F) (ThY : M) (s : C) : Prop :=
  ∃ ε : C, (ε = 1 ∨ ε = -1) ∧ ΞTh (s • oneYP) = ε • ThY
end Model
section Assembled
end Assembled
end UnitaryThetaMoves
end


