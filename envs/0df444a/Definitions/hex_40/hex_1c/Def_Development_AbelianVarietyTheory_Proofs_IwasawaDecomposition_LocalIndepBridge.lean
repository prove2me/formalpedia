-- Prove2me | Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:25:09.89159+00:00
-- url     : https://prove2.me/theorems/401c667e-d646-52cf-9df9-cc55bed16fdc
-- title:
--   Local Indep Bridge
-- statement:
--   Definitions and structural lemmas for Local Indep Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIndepBridge.lean

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
namespace GlobalTheory.Pst
namespace BridgeInd
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
end BridgeInd
end GlobalTheory.Pst
namespace GlobalTheory.Pst
namespace BridgeInd
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O O' : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O']
end BridgeInd
end GlobalTheory.Pst
namespace GlobalTheory.Pst
namespace BridgeInd
section Transport
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
end Transport
end BridgeInd
end GlobalTheory.Pst
namespace GlobalTheory.Pst
namespace BridgeInd
section Tensor
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable (LL V) in

def conjB (g : GQ l) : V ⊗[ℚ_[l]] P.R.B ≃ₗ[LL] V ⊗[ℚ_[l]] P.R.B :=
  AlgebraTensorModule.congr (LinearEquiv.refl LL V) (P.actQ g).toLinearEquiv
variable (LL V) in

def conjdR (g : GQ l) : V ⊗[ℚ_[l]] P.R.BdR ≃ₗ[LL] V ⊗[ℚ_[l]] P.R.BdR :=
  AlgebraTensorModule.congr (LinearEquiv.refl LL V) (P.actQdR g).toLinearEquiv
variable {K K' : FinExt l} {g : GQ l} {ρ : Representation LL ↥(GK K) V} {ρ' : Representation LL ↥(GK K') V}
  (hρ : ∀ (h : ↥(GK K)) (h' : ↥(GK K')), (h' : GQ l) = g * h * g⁻¹ → ρ' h' = ρ h)
variable (hK : ∀ x, x ∈ K.1 ↔ g x ∈ K'.1)
include hρ hK
end Tensor
end BridgeInd
end GlobalTheory.Pst
namespace GlobalTheory.Pst
namespace BridgeInd
section Fil
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
def botExt (l : ℕ) [Fact l.Prime] : FinExt l := ⟨⊥, inferInstance⟩
variable {K K' : FinExt l} {g : GQ l} {ρ : Representation LL ↥(GK K) V} {ρ' : Representation LL ↥(GK K') V}
  (hρ : ∀ (h : ↥(GK K)) (h' : ↥(GK K')), (h' : GQ l) = g * h * g⁻¹ → ρ' h' = ρ h)
  (hK : ∀ x, x ∈ K.1 ↔ g x ∈ K'.1)
include hρ hK
end Fil
end BridgeInd
end GlobalTheory.Pst
namespace GlobalTheory.Pst
namespace BridgeInd
section Bridges
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O O' : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O']
  (B : LocBridge l E Ω Gw O) (B' : LocBridge l E Ω Gw O') {g : GQ l} (hg : ∀ x, g (B.j x) = B'.j x)
include hg
end Bridges
variable {l : ℕ} [Fact l.Prime]
def pullExt {K K' : FinExt l} (g : GQ l) (hK : ∀ x, x ∈ K.1 ↔ g x ∈ K'.1) : ↥K'.1 →ₐ[ℚ_[l]] ↥K.1 :=
  ((g⁻¹ : GQ l).toAlgHom.comp K'.1.val).codRestrict K.1.toSubalgebra fun c =>
    (hK _).2 (by show g (g⁻¹ (c : Om l)) ∈ K'.1; rw [show g (g⁻¹ (c : Om l)) = c from g.apply_symm_apply _]; exact c.2)
end BridgeInd
end GlobalTheory.Pst


