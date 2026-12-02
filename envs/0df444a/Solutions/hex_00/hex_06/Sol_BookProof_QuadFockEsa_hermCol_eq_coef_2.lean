-- Prove2me | solution 2 for BookProof.QuadFockEsa.hermCol_eq_coef
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:05:03.104896+00:00
-- url     : https://prove2.me/submissions/4e49d7a9-aa37-41fc-a434-639bca6731b0

-- Generated from ChapterQuadraticFockEsa.lean — theorem BookProof.QuadFockEsa.hermCol_eq_coef
import Definitions.hex_a5.hex_9c.Def_ChapterGradedBandSchurEsa
import Definitions.hex_cd.hex_93.Def_ChapterGradedBandSchurEsaPromoted
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
import Theorems.hex_47.hex_4f.Thm_BookProof_HermiteBand_pgLp_hpsi
import Theorems.hex_ca.hex_1a.Thm_BookProof_FockSecondQuantization_opCol_apply
import Theorems.hex_7f.hex_8f.Thm_BookProof_YangMillsHermite_CoreRep_op_apply
open BookProof.HermiteBand
open BookProof.HermiteProductBasis
open BookProof.HermiteProductCore
open BookProof.QuadFockEsa



open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.GradedBandSchur
open BookProof.FockSecondQuantization BookProof.NavierStokesFlow
open BookProof.HermiteGalerkin BookProof.FarisLavine
open BookProof.YangMillsHermite BookProof.FullQuadratic
open BookProof.NavierStokesFlow.DifferentialL2

noncomputable section

variable {d : ℕ}

private theorem more_pgLp_hcomb (f : (Fin d →₀ ℕ) →₀ ℂ) :
    pgLp (hcomb f) = ∑ γ ∈ f.support, f γ • hermiteMvLp γ := by
  change pgMap (Finsupp.linearCombination ℂ hpsi f) = _
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    pgMap_apply, pgLp_hpsi]

private theorem more_inner_hermiteMvLp_hcomb (f : (Fin d →₀ ℕ) →₀ ℂ) (β : Fin d →₀ ℕ) :
    (inner ℂ (hermiteMvLp β) (pgLp (hcomb f)) : ℂ) = f β := by
  rw [more_pgLp_hcomb]
  simp only [inner_sum, inner_smul_right, inner_hermiteMvLp, mul_ite, mul_one, mul_zero]
  classical
  by_cases h : β ∈ f.support
  · simp [h, eq_comm]
  · simp [h, eq_comm, Finsupp.notMem_support_iff.mp h]

private theorem more_symm_equiv_hermBasisN (e : ℕ ≃ (Fin d →₀ ℕ)) (k : ℕ) :
    (coreRepHerm e).equiv.symm ⟨hermBasisN e k, Submodule.subset_span ⟨k, rfl⟩⟩ = hpsi (e k) := by
  apply (coreRepHerm e).equiv.injective
  apply Subtype.ext
  simp only [LinearEquiv.apply_symm_apply, (coreRepHerm e).coe_equiv,
    hermBasisN_apply, pgLp_hpsi]

private theorem more_hermCol_apply (e : ℕ ≃ (Fin d →₀ ℕ)) (T : Module.End ℂ (MvPolynomial (Fin d) ℂ))
    (k j : ℕ) :
    hermCol e T k j = (inner ℂ (hermiteMvLp (e j)) (pgLp (T (hpsi (e k)))) : ℂ) := by
  rw [hermCol, opCol_apply, CoreRep.op_apply]
  rw [(coreRepHerm e).coe_equiv, more_symm_equiv_hermBasisN, hermBasisN_apply]

theorem solution (e : ℕ ≃ (Fin d →₀ ℕ)) {T : Module.End ℂ (MvPolynomial (Fin d) ℂ)}
    {f : (Fin d →₀ ℕ) →₀ ℂ} {k : ℕ} (hf : T (hpsi (e k)) = hcomb f) (j : ℕ) :
    hermCol e T k j = f (e j) := by
  rw [more_hermCol_apply, hf, more_inner_hermiteMvLp_hcomb]
