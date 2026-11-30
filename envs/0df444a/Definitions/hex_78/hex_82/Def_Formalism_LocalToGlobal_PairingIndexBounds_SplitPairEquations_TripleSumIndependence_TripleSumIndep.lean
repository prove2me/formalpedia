-- Prove2me | Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:31:53.464116+00:00
-- url     : https://prove2.me/theorems/7882054e-adc6-43cf-b806-9ee3f100a52c
-- title:
--   Triple Sum Indep
-- statement:
--   Definitions and structural lemmas for Triple Sum Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def tf (H : Sesq V) (α : V → ℂ) (Λ₁ : AddSubgroup V) (z y : V) : ℂ :=
  if z + y ∈ Λ₁ then psiT H α z y else 0
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
def partP (p : V →+ V) (Λ : AddSubgroup V) : AddSubgroup V where
  carrier := {x | x ∈ Λ ∧ p x = x}
  add_mem' := fun {a b} ha hb => ⟨Λ.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
  zero_mem' := ⟨Λ.zero_mem, map_zero p⟩
  neg_mem' := fun {a} ha => ⟨Λ.neg_mem ha.1, by rw [map_neg, ha.2]⟩
def partQ (p : V →+ V) (Λ : AddSubgroup V) : AddSubgroup V where
  carrier := {x | x ∈ Λ ∧ p x = 0}
  add_mem' := fun {a b} ha hb => ⟨Λ.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨Λ.zero_mem, map_zero p⟩
  neg_mem' := fun {a} ha => ⟨Λ.neg_mem ha.1, by rw [map_neg, ha.2, neg_zero]⟩
structure SignData (H : Sesq V) (α : V → ℂ) (Λ₁ Λ₂ Λ₃ : AddSubgroup V) (p σ m m' r : V →+ V) (e : ℕ) : Prop where
  pp : ∀ x, p (p x) = p x
  porth : ∀ x y, H (p x) (y - p y) = 0
  p1 : ∀ x ∈ Λ₁, p x ∈ Λ₁
  p2 : ∀ x ∈ Λ₂, p x ∈ Λ₂
  p3 : ∀ x ∈ Λ₃, p x ∈ Λ₃
  σσ : ∀ x, σ (σ x) = x
  σp : ∀ x, p (σ x) = σ x - σ (p x)
  σH : ∀ x y, H (σ x) (σ y) = H x y
  σα : ∀ x, α (σ x) = α x
  σ1 : ∀ x ∈ Λ₁, σ x ∈ Λ₁
  σ2 : ∀ x ∈ Λ₂, σ x ∈ Λ₂
  σ3 : ∀ x ∈ Λ₃, σ x ∈ Λ₃
  mp : ∀ x, m (p x) = p (m x)
  m'p : ∀ x, m' (p x) = p (m' x)
  m1 : ∀ x ∈ Λ₁, m x ∈ Λ₁
  m2 : ∀ x ∈ Λ₂, m x ∈ Λ₂
  m3 : ∀ x ∈ Λ₃, m x ∈ Λ₃
  m'1 : ∀ x ∈ Λ₁, m' x ∈ Λ₁
  m'2 : ∀ x ∈ Λ₂, m' x ∈ Λ₂
  m'3 : ∀ x ∈ Λ₃, m' x ∈ Λ₃
  r2 : ∀ x ∈ Λ₂, r x ∈ Λ₂
  r3 : ∀ x ∈ Λ₃, r x ∈ Λ₃
  inv : ∀ x, m' (m x) = x + e • r x
  inv' : ∀ x, m (m' x) = x + e • r x
  e21 : ∀ x ∈ Λ₂, e • x ∈ Λ₁
  e31 : ∀ x ∈ Λ₃, e • x ∈ Λ₁
  e32 : ∀ x ∈ Λ₃, e • x ∈ Λ₂
  mα1 : ∀ x ∈ Λ₁, α (m x) = α x
  mα2 : ∀ x ∈ Λ₂, α (m x) = α x
  mα3 : ∀ x ∈ Λ₃, α (m x) = α x
  mH : ∀ z ∈ Λ₃, ∀ y ∈ Λ₂, ∃ k : ℤ, altE H (m z) (m y) = -altE H z y + 2 * k
end Formalism.L2.PairingIndexBounds.Eq.Mu


