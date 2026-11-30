-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.lat_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:29:28.105748+00:00
-- url     : https://prove2.me/submissions/ce2a3570-90fd-499e-bd60-925014a69e8a

import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
import Definitions.hex_39.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_IsUnimodularCliffordLatticeStabilizer
import Theorems.hex_bd.hex_22.Thm_UpperTheory_V_Z_Sym_Loc_latCls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution (L : IsLoc O Δ) (hD : τ ^ 2 - 4 ≠ 0) {Λ : Set (Etau K τ)} (h : IsLat O τ Λ) :
    ∃ y₁ y₂ : Etau K τ, (y₂ * star y₁).im ≠ 0 ∧ ∀ b, b ∈ Λ ↔ ∃ p q : O, b = algebraMap O K p • y₁ + algebraMap O K q • y₂ := by
  obtain ⟨y, x, hx, -, -, rfl⟩ := latCls O K Δ τ L hD Λ h
  have hs : ∀ (p : O) (z : Etau K τ), p • z = algebraMap O K p • z := fun p z => (algebraMap_smul K p z).symm
  have hn : QuadraticAlgebra.norm (y : Etau K τ) ≠ 0 :=
    (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp y.isUnit).ne_zero
  refine ⟨y, y * x, ?_, ?_⟩
  · have e : (y : Etau K τ) * x * star (y : Etau K τ) = x * algebraMap K _ (QuadraticAlgebra.norm (y : Etau K τ)) := by
      rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      ring
    rw [e, QuadraticAlgebra.im_mul]
    simp
    exact ⟨hx, hn⟩
  · intro b
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_span_pair]
    constructor
    · rintro ⟨z, ⟨p, q, rfl⟩, rfl⟩
      refine ⟨p, q, ?_⟩
      rw [hs, hs, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    · rintro ⟨p, q, rfl⟩
      refine ⟨p • 1 + q • x, ⟨p, q, rfl⟩, ?_⟩
      rw [hs, hs, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
end UpperTheory.V.Z.Sym.Loc.CP
