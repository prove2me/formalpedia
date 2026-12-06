-- Prove2me | Definitions.hex_27.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointTraceDual
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointTraceDual
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:19.508987+00:00
-- url     : https://prove2.me/theorems/275b9569-576b-5c40-af9b-3ffc44a8e6ac
-- title:
--   PAdic Point Trace Dual
-- statement:
--   Definitions and structural lemmas for PAdic Point Trace Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicPointTraceDual.lean

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit Classical
open scoped TensorProduct NNReal
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EigGlue
section Alg
variable {O R ι : Type} [CommRing O] [Field R] [DecidableEq ι] {σ : ι → O →+* R}
end Alg
section Act
variable {p : ℕ} [Fact p.Prime] (C : Type) [Field C] [Algebra ℤ_[p] C] {E : Type} [Field E]
  {T : Type} [AddCommGroup T] [Module ℤ_[p] T] (ρ : 𝓞 E →+* Module.End ℤ_[p] T)
def inclC : ℤ_[p] ⊗[ℤ] 𝓞 E →ₐ[ℤ_[p]] C ⊗[ℤ] 𝓞 E :=
  Algebra.TensorProduct.map (Algebra.ofId ℤ_[p] C) (AlgHom.id ℤ (𝓞 E))
variable {m : ℕ} (ℓ : Fin m → (T →ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] 𝓞 E))
def coordC (j : Fin m) : C ⊗[ℤ_[p]] T →ₗ[C] C ⊗[ℤ] 𝓞 E :=
  ((inclC C).toLinearMap ∘ₗ ℓ j).liftBaseChange C
variable {ρ ℓ}
end Act
section Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C]
  {E : Type} [Field E]
def intPart (O C E : Type) [CommRing O] [Field C] [Algebra O C] [Field E] :
    Submodule O (C ⊗[ℤ] 𝓞 E) :=
  Submodule.span O (Set.range fun a : 𝓞 E => (1 : C) ⊗ₜ[ℤ] a)
end Point
end GlobalTheory.EigGlue


