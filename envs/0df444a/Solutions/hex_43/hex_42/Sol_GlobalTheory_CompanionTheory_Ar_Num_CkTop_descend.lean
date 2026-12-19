-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.CkTop.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T04:58:12.03358+00:00
-- url     : https://prove2.me/submissions/1f61c42b-f70e-45a3-bbc3-c936c936a695

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_ee.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartRingsNoetherianFractionStatement
import Definitions.hex_95.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverPrimePermModuleLatticeStatement
import Definitions.hex_72.hex_08.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFactsStatement
import Definitions.hex_29.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelComparisonStatement
import Definitions.hex_6f.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelChernStatement
import Definitions.hex_b7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelStatement
import Definitions.hex_22.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFactsOfNormalHoldsStatement
import Definitions.hex_35.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHoldsStatement
import Definitions.hex_ed.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelRefinementExistsStatement
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeEigenSplitStatement
import Definitions.hex_0c.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DescentRelationsFromModels
import Theorems.hex_82.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Num_CkTop_inj_of_model
import Theorems.hex_e9.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Num_CkTop_sameGeneric_of
import Theorems.hex_8a.hex_ad.Thm_GlobalTheory_T_chart_rings_noetherian_fraction
import Theorems.hex_af.hex_46.Thm_GlobalTheory_T_lattice_family_injective_model
import Theorems.hex_3a.hex_1c.Thm_GlobalTheory_T_model_over_prime_perm_module_lattice
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d1.hex_72.Thm_PositivityTheory_Xgn_A_s_blowupfibre_hfam
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.CkTop
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {x : (Σ k, ι k) → Ω} {d : ℕ}
  {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} [Fintype Sg] {r s : Sg → ℕ}
  {p : ℕ} {w : O} {χ : Sg → F → O} {φ : Equiv.Perm Sg} {D : (∀ k, ι k) → LieLatticeData Ω F n Sg r s}
namespace GlobalTheory.CompanionTheory.Ar.Num.CkTop
theorem _root_.solution (hmod : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d) (hfn : fnField O x = ⊤) (hp : p.Prime) (hfam : IsLatticeFamily O x p w χ φ D)
    {K' : Type} [Fintype K'] [DecidableEq K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
    (z : (Σ k, ι' k) → Ω)
    (hmod' : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O (joinCoord x z)) d)
    (h : ∀ (Lie' W' : ∀ τ, ChartBundle O (mseg (joinCoord x z)) (r τ) (Fin (r τ) → Ω))
      (Om' OmHT' : ∀ τ, ChartBundle O (mseg (joinCoord x z)) (s τ) (Fin (s τ) → Ω)),
      HasBundles O (joinCoord x z) (pullFamily O x z D) Lie' W' Om' OmHT' →
        CkRelations O (joinCoord x z) d p φ Lie' W' Om' OmHT') :
    ∀ (Lie W : ∀ τ, ChartBundle O (mseg x) (r τ) (Fin (r τ) → Ω)) (Om OmHT : ∀ τ, ChartBundle O (mseg x) (s τ) (Fin (s τ) → Ω)), HasBundles O x D Lie W Om OmHT → CkRelations O x d p φ Lie W Om OmHT := by
  intro Lie W Om OmHT hb
  obtain ⟨-, -, hpull⟩ := GlobalTheory.T.lattice_family_injective_model O Ω K ι x (inj_of_model hmod) p hp w χ φ D hfam K' ι' z
  obtain ⟨Lie', W', Om', OmHT', hb', hP⟩ := hpull Lie W Om OmHT hb
  have hfn' := ((GlobalTheory.T.chart_rings_noetherian_fraction O Ω K ι x).2.2 K' ι' z).1 hfn
  exact GlobalTheory.T.model_over_prime_perm_module_lattice O Ω K ι x d hmod p hfam.char.1 φ Lie W Om OmHT
    (sameGeneric_of hp hfam Lie W Om OmHT hb) K' ι' z hmod' (hfn'.trans hfn.symm)
    Lie' W' Om' OmHT' hP (h _ _ _ _ hb')
end GlobalTheory.CompanionTheory.Ar.Num.CkTop
