-- Prove2me | Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:36:07.2511+00:00
-- url     : https://prove2.me/theorems/1366026f-b59a-5f65-ace1-80043b3c14dd
-- title:
--   Weight Tensor Dual Rep Dual Highest Weight At Embedding
-- statement:
--   Definitions and structural lemmas for Weight Tensor Dual Rep Dual Highest Weight At Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorDualRepDualHighestWeightAtEmbedding.lean

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a8.hex_07.Thm_PI_WGB_natW_anti_A

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
namespace GlobalTheory.AlgWtF.DDHw
section Extremal
variable (K : Type) [Field K]
end Extremal
section Poly
variable {ι : Type} [Fintype ι] {n : ℕ} {K : Type} [Field K]
def univ : Pol K ι n →ₐ[K] MvPolynomial (ι × Fin n × Fin n) (MvPolynomial (ι × Fin n × Fin n) K) :=
  aeval fun v => ∑ b : Fin n, C (X (v.1, b, v.2.1)) * X (v.1, b, v.2.2)
def cf (ℓ : Pol K ι n →ₗ[K] K)
    (Q : MvPolynomial (ι × Fin n × Fin n) (MvPolynomial (ι × Fin n × Fin n) K)) : MvPolynomial (ι × Fin n × Fin n) K :=
  ∑ m ∈ Q.support, coeff m Q * C (ℓ (monomial m 1))
def coord (lam : ι → DomWeight n) (i : VVIdx lam) : Pol K ι n →ₗ[K] K :=
  (LinearMap.exists_extend ((bVV K lam).coord i)).choose
def coef (lam : ι → DomWeight n) (i j : VVIdx lam) : MvPolynomial (ι × Fin n × Fin n) K :=
  cf (coord lam i) (univ (bVVfun K lam j))
end Poly
section Alg
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι] {K : Type} [Field K]
abbrev cL (L : Type) [Field L] [NumberField L] [IsCMField L] : L →+* L := (IsCMField.complexConj L : L →+* L)
def detP (σ : L →+* K) : MvPolynomial ((L →+* K) × Fin n × Fin n) K :=
  (Matrix.of fun a b => (X (σ, a, b) : MvPolynomial ((L →+* K) × Fin n × Fin n) K)).det
def twP (emb : ι → L →+* K) (lam : ι → DomWeight n) : MvPolynomial ((L →+* K) × Fin n × Fin n) K :=
  ∏ τ, if 0 ≤ (lam τ).detShift then detP (emb τ) ^ (lam τ).detShift.toNat
    else detP ((emb τ).comp (cL L)) ^ (-(lam τ).detShift).toNat
def pt (γ₀ : Matrix (Fin n) (Fin n) L) : (L →+* K) × Fin n × Fin n → K := fun p => p.1 (γ₀ p.2.1 p.2.2)
def tenPF (emb : ι → L →+* K) (lam : ι → DomWeight n) (i j : VVIdx lam) : MvPolynomial ((L →+* K) × Fin n × Fin n) K :=
  twP emb lam * aeval (fun y : ι × Fin n × Fin n => (X (emb y.1, y.2.1, y.2.2) : MvPolynomial _ K)) (coef (K := K) lam i j)
end Alg
section HW
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι] {K : Type} [Field K]
def bDD (lam : ι → DomWeight n) [DecidableEq (VVIdx lam)] :
    Module.Basis (VVIdx lam) K (Module.Dual K (Module.Dual K (VV K lam))) :=
  (bVV K lam).dualBasis.dualBasis
def hwV (lam : ι → DomWeight n) : VV K lam :=
  ⟨ten fun τ => extremal K n (lam τ), Submodule.subset_span ⟨fun τ => extremal K n (lam τ),
    fun τ => Formalism.GradedWeylDivisibility.hwMem K n n le_rfl _ (PI.WGB.natW_anti_A (lam τ)), rfl⟩⟩
end HW
section Main
end Main
end GlobalTheory.AlgWtF.DDHw


