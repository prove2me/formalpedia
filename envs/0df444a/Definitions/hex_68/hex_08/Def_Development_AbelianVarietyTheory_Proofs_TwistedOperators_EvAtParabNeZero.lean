-- Prove2me | Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:50:29.461627+00:00
-- url     : https://prove2.me/theorems/68084618-2d24-4c09-8308-5c2db769045f
-- title:
--   Ev At Parab Ne Zero
-- statement:
--   Definitions and structural lemmas for Ev At Parab Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EvAtParabNeZero.lean

import Mathlib
import Definitions.hex_e3.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DepthZeroGoodLines
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.TypeDim
section Finite
variable {F : Type} [Field F] {N : ℕ} {V V' W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V'] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
def IsCuspLevi (b : Fin N → ℕ) (μ : Representation ℂ (Parabolic.levi F b) W) : Prop :=
  ∀ c : Fin N → ℕ, (∃ i j, b i = b j ∧ c i ≠ c j) → ∀ x : W,
    (∀ m : Parabolic.levi F b, (m : GL (Fin N) F) ∈ FiniteGL.unipRadical F c → μ m x = x) → x = 0
def IsCuspPair (b : Fin N → ℕ) (μ : Representation ℂ (Parabolic.levi F b) W) : Prop :=
  μ.IsIrreducible ∧ IsCuspLevi b μ
def Conj (b : Fin N → ℕ) (μ : Representation ℂ (Parabolic.levi F b) W)
    (b' : Fin N → ℕ) (μ' : Representation ℂ (Parabolic.levi F b') W') : Prop :=
  ∃ w : Equiv.Perm (Fin N), (∀ i j, b' (w i) = b' (w j) ↔ b i = b j) ∧ ∃ φ : W ≃ₗ[ℂ] W',
    ∀ (m : Parabolic.levi F b) (m' : Parabolic.levi F b') (x : W),
      (m' : GL (Fin N) F) = Parabolic.permGL F w * m * (Parabolic.permGL F w)⁻¹ → φ (μ m x) = μ' m' (φ x)
def HasChar (b : Fin N → ℕ) (μ : Representation ℂ (Parabolic.levi F b) W) (θ : Fˣ →* ℂˣ) : Prop :=
  ∃ i, (∀ j, b j = b i → j = i) ∧ ∀ m : Parabolic.levi F b,
    (∀ p q, (p ≠ i ∨ q ≠ i) → (m : GL (Fin N) F).val p q = (1 : Matrix (Fin N) (Fin N) F) p q) →
      ∀ x, μ m x = (θ (Matrix.GeneralLinearGroup.det (m : GL (Fin N) F)) : ℂ) • x
def IsCharFin (ρ : Representation ℂ (GL (Fin N) F) V) (θ : Fˣ →* ℂˣ) : Prop :=
  N = 1 ∧ ∀ g y, ρ g y = (θ (Matrix.GeneralLinearGroup.det g) : ℂ) • y
def Link (τ : Representation ℂ (GL (Fin N) F) V) (τ' : Representation ℂ (GL (Fin N) F) V') : Prop :=
  ∃ (b : Fin N → ℕ) (φ : (Parabolic.hcRes b τ).IntertwiningMap (Parabolic.hcRes b τ')), φ ≠ 0
def Occurs (b : Fin N → ℕ) (μ : Representation ℂ (Parabolic.levi F b) W)
    (τ : Representation ℂ (GL (Fin N) F) V) : Prop :=
  Parabolic.Embeds μ (Parabolic.hcRes b τ)
end Finite
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r t : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev part (r t : ℕ) := two (stdSum (rfl : r + t = r + t))
abbrev LiftSp (t : ℕ) (σ : Representation ℂ (GL (Fin r) k) V) (χW χV : kˣ →* ℂˣ) : Type :=
  IndSp (part r t) ((extTensor (twist σ (detChar (Fin r) (χW * χV⁻¹))) (detRep (Fin t) χW)).comp
    (leviTwo k (Fin r) (Fin t)).symm.toMonoidHom)
def evAt (t : ℕ) (σ : Representation ℂ (GL (Fin r) k) V) (χW χV : kˣ →* ℂˣ) (g : GL (Fin (r + t)) k) :
    LiftSp t σ χW χV →ₗ[ℂ] V where
  toFun f := TensorProduct.rid ℂ V (f.1.1 g)
  map_add' f f' := map_add (TensorProduct.rid ℂ V) (f.1.1 g) (f'.1.1 g)
  map_smul' c f := map_smul (TensorProduct.rid ℂ V) c (f.1.1 g)
variable {σ : Representation ℂ (GL (Fin r) k) V} {χW χV : kˣ →* ℂˣ}
def diagO (a : GL (Fin r) 𝒪[k]) (d : GL (Fin t) 𝒪[k]) : GL (Fin (r + t)) 𝒪[k] :=
  emb₂ 𝒪[k] (stdSum (rfl : r + t = r + t)) (a, d)
def Nice (r t : ℕ) (w : Equiv.Perm (Fin (r + t))) (S : Finset (Fin r)) : Prop :=
  (∀ i, i ∉ S → w (Fin.castAdd t i) = Fin.castAdd t i) ∧
  (∀ i ∈ S, r ≤ (w (Fin.castAdd t i) : ℕ) ∧ r ≤ (w.symm (Fin.castAdd t i) : ℕ)) ∧ (S = ∅ → w = 1)
end Local
end GlobalTheory.TypeDim


