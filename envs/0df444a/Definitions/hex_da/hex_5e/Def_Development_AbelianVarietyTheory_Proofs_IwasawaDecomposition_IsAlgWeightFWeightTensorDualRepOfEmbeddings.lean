-- Prove2me | Definitions.hex_da.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgWeightFWeightTensorDualRepOfEmbeddings
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgWeightFWeightTensorDualRepOfEmbeddings
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:59:20.04708+00:00
-- url     : https://prove2.me/theorems/da5ee2f5-e1e4-5daa-8070-8ef5520b1eaf
-- title:
--   Is Alg Weight FWeight Tensor Dual Rep Of Embeddings
-- statement:
--   Definitions and structural lemmas for Is Alg Weight FWeight Tensor Dual Rep Of Embeddings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgWeightFWeightTensorDualRepOfEmbeddings.lean

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.AlgWtF
open Formalism.L2.DIV
open scoped Matrix
section Gen
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {K : Type} [Field K]
def awfPt (γ₀ : Matrix (Fin n) (Fin n) L) : (L →+* K) × Fin n × Fin n → K := fun p => p.1 (γ₀ p.2.1 p.2.2)
def awfLin {κ : Type} [Fintype κ] (e : Module.Basis κ ℚ L) (p : (L →+* K) × Fin n × Fin n) :
    MvPolynomial (κ × Fin n × Fin n) K :=
  ∑ k : κ, MvPolynomial.C (p.1 (e k)) * MvPolynomial.X (k, p.2.1, p.2.2)
end Gen
section Poly
variable {ι : Type} [Fintype ι] {n : ℕ} {K : Type} [Field K]
def awfUniv : Pol K ι n →ₐ[K] MvPolynomial (ι × Fin n × Fin n) (MvPolynomial (ι × Fin n × Fin n) K) :=
  MvPolynomial.aeval fun v => ∑ b : Fin n, MvPolynomial.C (MvPolynomial.X (v.1, b, v.2.1)) * MvPolynomial.X (v.1, b, v.2.2)
def awfCf (ℓ : Pol K ι n →ₗ[K] K)
    (Q : MvPolynomial (ι × Fin n × Fin n) (MvPolynomial (ι × Fin n × Fin n) K)) : MvPolynomial (ι × Fin n × Fin n) K :=
  ∑ m ∈ Q.support, MvPolynomial.coeff m Q * MvPolynomial.C (ℓ (MvPolynomial.monomial m 1))
def awfCoord (lam : ι → DomWeight n) (i : VVIdx lam) : Pol K ι n →ₗ[K] K :=
  (LinearMap.exists_extend ((bVV K lam).coord i)).choose
def awfCoef (lam : ι → DomWeight n) (i j : VVIdx lam) : MvPolynomial (ι × Fin n × Fin n) K :=
  awfCf (awfCoord lam i) (awfUniv (bVVfun K lam j))
end Poly
section Alg
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι] {K : Type} [Field K]
def awfDetP (σ : L →+* K) : MvPolynomial ((L →+* K) × Fin n × Fin n) K :=
  (Matrix.of fun a b => (MvPolynomial.X (σ, a, b) : MvPolynomial ((L →+* K) × Fin n × Fin n) K)).det
def awfTwP (emb : ι → L →+* K) (lam : ι → DomWeight n) : MvPolynomial ((L →+* K) × Fin n × Fin n) K :=
  ∏ τ, if 0 ≤ (lam τ).detShift then awfDetP (emb τ) ^ (lam τ).detShift.toNat
    else awfDetP ((emb τ).comp (IsCMField.complexConj L : L →+* L)) ^ (-(lam τ).detShift).toNat
def awfTenP (emb : ι → L →+* K) (lam : ι → DomWeight n) (i j : VVIdx lam) :
    MvPolynomial ((L →+* K) × Fin n × Fin n) K :=
  awfTwP emb lam * MvPolynomial.aeval
    (fun y : ι × Fin n × Fin n => (MvPolynomial.X (emb y.1, y.2.1, y.2.2) : MvPolynomial ((L →+* K) × Fin n × Fin n) K))
    (awfCoef (K := K) lam i j)
end Alg
section Dual
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι] {K : Type} [Field K]
end Dual
end GlobalTheory.AlgWtF


