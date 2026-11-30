-- Prove2me | solution 1 for GlobalTheory.NormSum.RepAt.exists_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:47:00.497566+00:00
-- url     : https://prove2.me/submissions/58a7c5e4-663b-4916-ad36-60d078561fbc

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimes
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Theorems.hex_61.hex_78.Thm_Formalism_UG_P_afsplitC_apply
import Theorems.hex_25.hex_3a.Thm_Formalism_UG_P_afsplitC_decomp
import Theorems.hex_da.hex_63.Thm_Formalism_UG_P_afsplitU_coe
import Theorems.hex_bd.hex_ff.Thm_Formalism_UG_P_afsplitU_inv_coe
import Theorems.hex_a2.hex_28.Thm_Formalism_UG_P_afsplitU_mem
import Theorems.hex_5e.hex_9a.Thm_Formalism_UG_P_afsplitU_mul
import Theorems.hex_07.hex_3e.Thm_Formalism_UG_P_afsplit_decomp
import Theorems.hex_71.hex_cf.Thm_Formalism_UG_P_afsplit_eps_int
import Theorems.hex_6c.hex_ee.Thm_Formalism_UG_P_afsplit_one_mem
import Theorems.hex_03.hex_80.Thm_Formalism_UG_P_afsplit_sigR_eps
import Theorems.hex_67.hex_d8.Thm_Formalism_UG_P_csScale_sigR_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RepAt
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.NormSum.RepAt
theorem _root_.solution (c : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (h : GL (Fin n) 𝒜)
    (hh : h ∈ UPts c (1 : Matrix (Fin n) (Fin n) E) 𝔸)
    (hinv : ((h⁻¹ : GL (Fin n) 𝒜) : Matrix (Fin n) (Fin n) 𝒜) = ((h : Matrix (Fin n) (Fin n) 𝒜).map (sigR c 𝔸))ᵀ)
    (hi : ∀ i j, afsplitEps E v * (h : Matrix (Fin n) (Fin n) 𝒜) i j ∈ 𝒮) :
    ∃ k ∈ UPts c (1 : Matrix (Fin n) (Fin n) E) 𝔸,
      (∀ i j, (k : Matrix (Fin n) (Fin n) 𝒜) i j ∈ 𝒮 ∧
        ((k⁻¹ : GL (Fin n) 𝒜) : Matrix (Fin n) (Fin n) 𝒜) i j ∈ 𝒮) ∧
      ∀ i j, ((h * k : GL (Fin n) 𝒜) : Matrix (Fin n) (Fin n) 𝒜) i j - (1 : Matrix (Fin n) (Fin n) 𝒜) i j =
        (1 - afsplitEps E v) * ((h : Matrix (Fin n) (Fin n) 𝒜) i j - (1 : Matrix (Fin n) (Fin n) 𝒜) i j) := by
  have ho : ∀ i j, (1 - afsplitEps E v) * (1 : Matrix (Fin n) (Fin n) 𝒜) i j ∈ 𝒮 := fun i j =>
    mul_mem (sub_mem (one_mem _) (afsplit_eps_int v)) (afsplit_one_mem _ i j)
  refine ⟨afsplitU v (bc (prV (E := E) v) h⁻¹) 1,
    afsplitU_mem v c _ _ _ (afsplit_bc_mem c _ v _ (inv_mem hh)) (one_mem _), fun i j => ⟨?_, ?_⟩, fun i j => ?_⟩
  · rw [afsplitU_coe, afsplitC_apply, afsplit_coe_bc_prV, Matrix.map_apply, afsplit_decomp, hinv,
      Matrix.transpose_apply, Matrix.map_apply]
    refine add_mem ?_ (ho i j)
    have := csScale_sigR_mem c (hi j i)
    rwa [map_mul, afsplit_sigR_eps] at this
  · rw [afsplitU_inv_coe, ← map_inv, inv_inv, inv_one, afsplitC_apply, afsplit_coe_bc_prV, Matrix.map_apply,
      afsplit_decomp]
    exact add_mem (hi i j) (ho i j)
  · have : h * afsplitU v (bc (prV (E := E) v) h⁻¹) 1 = afsplitU v 1 h := by
      have e := afsplitU_mul v (bc (prV (E := E) v) h) (bc (prV (E := E) v) h⁻¹) h 1
      rw [← map_mul, mul_inv_cancel, map_one, mul_one] at e
      rw [e]
      congr 1
      exact (Units.ext (afsplitC_decomp v (h : Matrix (Fin n) (Fin n) 𝒜))).symm
    rw [this, afsplitU_coe, afsplitC_apply, Units.val_one, ← Matrix.map_apply (f := afsplitIE v),
      afsplit_one_map, Matrix.smul_apply, smul_eq_mul]
    ring
end GlobalTheory.NormSum.RepAt
