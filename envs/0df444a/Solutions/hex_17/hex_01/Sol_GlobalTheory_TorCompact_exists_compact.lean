-- Prove2me | solution 1 for GlobalTheory.TorCompact.exists_compact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:05:05.089638+00:00
-- url     : https://prove2.me/submissions/14cf6bd1-ff87-4934-9425-ddb50ed685ac

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_c4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneSmallMultiplesByCocompactSubgroup
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAlgebraAdelicLatticeProof
import Definitions.hex_3d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FieldAdelicUnitTranslateBoundedOfSmallMultiples
import Definitions.hex_b7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneBoundedOfUnitBoundedOfAdelicLattice
import Definitions.hex_6d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusCompactQuotientFiniteVolume
import Theorems.hex_28.hex_08.Thm_GlobalTheory_RegSSLattice_tensorLattice
import Theorems.hex_b5.hex_88.Thm_GlobalTheory_TorCompact_continuous_swapE
import Theorems.hex_30.hex_ac.Thm_GlobalTheory_TorCompact_normBounded
import Theorems.hex_d0.hex_90.Thm_GlobalTheory_TorCompact_ratOf_mem
import Theorems.hex_35.hex_84.Thm_GlobalTheory_TorCompact_swapE_inclE
import Theorems.hex_92.hex_51.Thm_GlobalTheory_TorCompact_swapE_sigR
import Theorems.hex_6c.hex_1b.Thm_GlobalTheory_TorCompact_torUnit_injective
import Theorems.hex_75.hex_27.Thm_GlobalTheory_TorCompact_torUnit_ratOf
import Theorems.hex_c0.hex_83.Thm_GlobalTheory_TorCompact_torUnit_torOf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
variable {σ r} (P : PPol σ r)
variable (k : Type) [CommRing k] [Algebra F k]
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {P k J}
end Poly
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
end GlobalTheory.TorCompact
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
theorem solution (h : IsCMExt F E σ) (P : PPol σ r) :
    ∃ C : Set (Tor P (AF F)), IsCompact C ∧ ∀ t : Tor P (AF F), ∃ γ ∈ ratPts (star' P) (one₁ P), γ * t ∈ C := by
  obtain ⟨D, hD, hDu⟩ := normBounded h P
  letI tL : TopologicalSpace (Fld P ⊗[F] AF F) := Formalism.BasicNotions.tensTopL (F := F) (E := Fld P) (AF F)
  obtain ⟨hTR, -, hT2, -, -, -, -⟩ := GlobalTheory.RegSSLattice.tensorLattice F (Fld P)
  haveI := hTR
  haveI := hT2
  letI : Algebra (AF F) (Fld P ⊗[F] AF F) := Algebra.TensorProduct.rightAlgebra
  haveI : IsModuleTopology (AF F) (Fld P ⊗[F] AF F) := ⟨rfl⟩
  haveI : ContinuousAdd (Fld P ⊗[F] AF F) := ModuleTopology.continuousAdd (AF F) (Fld P ⊗[F] AF F)
  haveI : ContinuousSMul (AF F) (Fld P ⊗[F] AF F) := ModuleTopology.continuousSMul (AF F) (Fld P ⊗[F] AF F)
  have hsig : Continuous (Formalism.UG.sigR (star' P) (AF F)) := by
    let f : (Fld P ⊗[F] AF F) →ₗ[AF F] (Fld P ⊗[F] AF F) :=
      { toFun := Formalism.UG.sigR (star' P) (AF F)
        map_add' := map_add _
        map_smul' := fun c u => by
          rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1
          show Formalism.UG.sigR (star' P) (AF F) ((1 : Fld P) ⊗ₜ[F] c) = (1 : Fld P) ⊗ₜ[F] c
          simp [Formalism.UG.sigR] }
    exact IsModuleTopology.continuous_of_linearMap f
  have hsw := continuous_swapE P
  let N : Set (Fld P ⊗[F] AF F) := {u | u * Formalism.UG.sigR (star' P) (AF F) u = 1}
  have hN : IsClosed N := isClosed_eq (continuous_id.mul hsig) continuous_const
  have hK : IsCompact (D ∩ N) := hD.inter_right hN
  have hmul : ∀ x : N, swapE P x.1 * swapE P (Formalism.UG.sigR (star' P) (AF F) x.1) = 1 := fun x => by
    rw [← map_mul, x.2, map_one]
  have hmul' : ∀ x : N, swapE P (Formalism.UG.sigR (star' P) (AF F) x.1) * swapE P x.1 = 1 := fun x => by
    rw [mul_comm, hmul]
  let uN : N → (AF F ⊗[F] Fld P)ˣ := fun x =>
    ⟨swapE P x.1, swapE P (Formalism.UG.sigR (star' P) (AF F) x.1), hmul x, hmul' x⟩
  have hwN : ∀ x : N, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) (star' P) (uN x) * uN x = 1 := fun x => by
    show Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) (star' P) (swapE P x.1) * swapE P x.1 = 1
    rw [← swapE_sigR]
    exact hmul' x
  let Ψ : N → Tor P (AF F) := fun x => torOf P (uN x) (hwN x)
  have hΨ : Continuous Ψ := by
    have hsc : Continuous fun x : N => Matrix.GeneralLinearGroup.scalar (Fin 1) (uN x) := by
      refine Units.continuous_iff.2 ⟨?_, ?_⟩
      · have he : (Units.val ∘ fun x : N => Matrix.GeneralLinearGroup.scalar (Fin 1) (uN x)) =
            fun x => Matrix.diagonal fun _ => swapE P x.1 := by
          funext x
          ext i j
          fin_cases i
          fin_cases j
          simp [uN, Matrix.GeneralLinearGroup.scalar]
        rw [he]
        exact (continuous_pi fun _ => hsw.comp continuous_subtype_val).matrix_diagonal
      · have he : (fun x : N => (((Matrix.GeneralLinearGroup.scalar (Fin 1) (uN x))⁻¹ : GL (Fin 1) _) :
              Matrix (Fin 1) (Fin 1) _)) =
            fun x => Matrix.diagonal fun _ => swapE P (Formalism.UG.sigR (star' P) (AF F) x.1) := by
          funext x
          ext i j
          fin_cases i
          fin_cases j
          simp [uN, Matrix.GeneralLinearGroup.scalar]
        rw [he]
        exact (continuous_pi fun _ => hsw.comp (hsig.comp continuous_subtype_val)).matrix_diagonal
    exact hsc.subtype_mk _
  let Ks : Set N := Subtype.val ⁻¹' (D ∩ N)
  have hKs : IsCompact Ks := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_comm, Set.inter_assoc, Set.inter_self]
    exact hK
  refine ⟨Ψ '' Ks, hKs.image hΨ, fun t => ?_⟩
  have hwn := torUnit_norm t
  let u := (swapE P).symm (torUnit t).1
  have hsu : swapE P u = (torUnit t).1 := (swapE P).apply_symm_apply _
  have hu : u * Formalism.UG.sigR (star' P) (AF F) u = 1 := by
    apply (swapE P).injective
    rw [map_mul, swapE_sigR, hsu, map_one]
    exact hwn
  obtain ⟨β, hβ, hβD⟩ := hDu u hu
  have hiβ : Formalism.UG.sigR (star' P) (AF F) (Formalism.UG.inclE (F := F) (AF F) β) =
      Formalism.UG.inclE (F := F) (AF F) (star' P β) := by
    apply (swapE P).injective
    rw [swapE_sigR, swapE_inclE, swapE_inclE, sigR_inclR]
  have hmem : u * Formalism.UG.inclE (F := F) (AF F) β ∈ N := by
    show _ * _ = _
    rw [map_mul, hiβ, mul_mul_mul_comm, hu, one_mul, ← map_mul, hβ, map_one]
  refine ⟨ratOf P β hβ, ratOf_mem P β hβ, ⟨u * Formalism.UG.inclE (F := F) (AF F) β, hmem⟩, ⟨hβD, hmem⟩, ?_⟩
  apply torUnit_injective P
  rw [show Ψ ⟨u * Formalism.UG.inclE (F := F) (AF F) β, hmem⟩ = torOf P (uN ⟨_, hmem⟩) (hwN ⟨_, hmem⟩) from rfl,
    torUnit_torOf, map_mul]
  apply Units.ext
  rw [Units.val_mul]
  show swapE P (u * Formalism.UG.inclE (F := F) (AF F) β) = _
  rw [map_mul, swapE_inclE, hsu, torUnit_ratOf, mul_comm]
