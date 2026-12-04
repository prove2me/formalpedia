-- Prove2me | Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:34:59.192254+00:00
-- url     : https://prove2.me/theorems/7cba6567-4378-57c3-a300-f89ccb78f39b
-- title:
--   Theta Distribution Unfolded
-- statement:
--   Definitions and structural lemmas for Theta Distribution Unfolded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaDistributionUnfolded.lean

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
section Wt
open MvPolynomial Formalism.L2.DIV
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b n : ℕ}
def liftL (φ : Pol K ι b →ₐ[K] Pol K ι b) :
    MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K →ₐ[K] MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K :=
  aeval (Sum.elim (fun v => rename Sum.inl (φ (X v))) fun w => X (Sum.inr w))
def resB (h : a ≤ b) (β : ι → Matrix (Fin b) (Fin b) K) : ι → Matrix (Fin a) (Fin a) K :=
  fun τ r s => β τ (Fin.castLE h r) (Fin.castLE h s)
end Wt
section BaseCh
open MvPolynomial Formalism.L2.DIV
variable {K L : Type} [Field K] [Field L] {ι : Type} [Fintype ι] {a b : ℕ}
end BaseCh
section UnfG
open MvPolynomial Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {a b : ℕ} {Y Y' : Type}
end UnfG
section VVWt
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {r n : ℕ}
def colSub1 (β : Matrix (Fin n) (Fin n) K) : MvPolynomial (Fin r × Fin n) K →ₐ[K] MvPolynomial (Fin r × Fin n) K :=
  aeval fun v => ∑ w : Fin n, C (β w v.2) * X (v.1, w)
def colSc (t : Fin n) (d : K) : MvPolynomial (Fin r × Fin n) K →ₐ[K] MvPolynomial (Fin r × Fin n) K :=
  aeval fun v => C (if v.2 = t then d else 1) * X v
def colAddS (t : Fin n) (S : Finset (Fin n)) (c : Fin n → K) : MvPolynomial (Fin r × Fin n) K →ₐ[K] MvPolynomial (Fin r × Fin n) K :=
  aeval fun v => if v.2 = t then X v + ∑ l ∈ S, C (c l) * X (v.1, l) else X v
def colOne (β : Matrix (Fin n) (Fin n) K) (t : Fin n) : MvPolynomial (Fin r × Fin n) K →ₐ[K] MvPolynomial (Fin r × Fin n) K :=
  aeval fun v => if v.2 = t then ∑ w : Fin n, C (β w t) * X (v.1, w) else X v
open Classical in

def cutCol (β : Matrix (Fin n) (Fin n) K) (t : Fin n) : Matrix (Fin n) (Fin n) K :=
  fun w s => if s = t then (if w = t then 1 else 0) else β w s
variable {ι : Type} [Fintype ι]
end VVWt
section WtVVA
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {r n : ℕ}
end WtVVA
section WtVVB
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ} {ι : Type}
abbrev Off (ι : Type) (n : ℕ) (τ : ι) : Type := {v : ι × Fin n × Fin n // v.1 ≠ τ}
open Classical in

def psi (τ : ι) : Pol K ι n →ₐ[K] MvPolynomial (Off ι n τ) (MvPolynomial (Fin n × Fin n) K) :=
  aeval fun v => if h : v.1 = τ then C (X v.2) else X ⟨v, h⟩
def psi' (τ : ι) : MvPolynomial (Off ι n τ) (MvPolynomial (Fin n × Fin n) K) →+* Pol K ι n :=
  eval₂Hom (blockEmb K τ).toRingHom fun w => X w.1
def gOf (τ : ι) (m : ι × Fin n × Fin n →₀ ℕ) : Fin n × Fin n →₀ ℕ := m.comapDomain (Prod.mk τ) (Prod.mk_right_injective τ).injOn
def rOf (τ : ι) (m : ι × Fin n × Fin n →₀ ℕ) : Off ι n τ →₀ ℕ := m.comapDomain Subtype.val Subtype.val_injective.injOn
def atPos (τ : ι) (π : MvPolynomial (Fin n × Fin n) K →ₗ[K] MvPolynomial (Fin n × Fin n) K) : Pol K ι n →ₗ[K] Pol K ι n :=
  (basisMonomials _ K).constr K fun m => psi' τ (monomial (rOf τ m) (π (monomial (gOf τ m) 1)))
def TS [Fintype ι] (W : ι → Submodule K (MvPolynomial (Fin n × Fin n) K)) (S : Finset ι) : Submodule K (Pol K ι n) :=
  Submodule.span K {P | ∃ F : ι → MvPolynomial (Fin n × Fin n) K, (∀ σ ∈ S, F σ ∈ W σ) ∧ P = ∏ σ, blockEmb K σ (F σ)}
end WtVVB
section Unf
open MvPolynomial
end Unf
end GlobalTheory.KerWt


