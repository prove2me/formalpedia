-- Prove2me | solution 1 for GlobalTheory.RegularRing.exists_pow_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:14:26.879801+00:00
-- url     : https://prove2.me/submissions/5c9ad945-91bd-4441-820c-3b90f60daffa

import Mathlib
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismTensorEquiv
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfFixed
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_31.hex_90.Thm_GlobalTheory_Published_FontaineBcris_fund
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.FontCmp
open scoped Formalism.Per
open GlobalTheory GlobalTheory.RegularRing
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
variable {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
variable [IsDomain B]
variable (LL) [FiniteDimensional Qp LL]
omit [FiniteDimensional Qp LL]
namespace GlobalTheory.RegularRing
theorem _root_.solution (hc : Nat.card (K₀ →ₐ[Qp] LL) = finrank Qp K₀) (τ τ' : K₀ →ₐ[Qp] LL) :
    ∃ n : ℕ, ∀ c, τ' c = τ (PD.σ^[n] c) := by
  haveI := PD.finK₀
  let s : K₀ ≃ₐ[Qp] K₀ := AlgEquiv.ofBijective PD.σ PD.σ_bij
  have hfix : IntermediateField.fixedField (Subgroup.zpowers s) = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    have h1 : PD.σ c = c := (IntermediateField.mem_fixedField_iff _ _).1 hc s (Subgroup.mem_zpowers s)
    obtain ⟨x, hx⟩ := PD.fund (algebraMap K₀ B c) (by rw [PD.φ_K₀, h1]) (by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K₀ K BdR, Algebra.algebraMap_eq_smul_one]
      exact (PD.Fil 0).smul_mem _ PD.one_mem)
    rw [IsScalarTower.algebraMap_apply Qp K₀ B] at hx
    exact ⟨x, (algebraMap K₀ B).injective hx⟩
  have hcard : Nat.card (Subgroup.zpowers s) = finrank Qp K₀ := by
    rw [← IntermediateField.finrank_fixedField_eq_card, hfix, IntermediateField.finrank_bot']
  let F : Subgroup.zpowers s → (K₀ →ₐ[Qp] LL) := fun γ => τ.comp (γ.1 : K₀ →ₐ[Qp] K₀)
  have hF : Function.Injective F := fun a b h =>
    Subtype.ext (AlgEquiv.ext fun c => τ.toRingHom.injective (AlgHom.congr_fun h c))
  obtain ⟨⟨γ, hγ⟩, rfl⟩ := (hF.bijective_of_nat_card_le (hc.trans hcard.symm).le).2 τ'
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 hγ
  refine ⟨n, fun c => ?_⟩
  change τ ((s ^ n) c) = _
  rw [AlgEquiv.coe_pow]
  rfl
end GlobalTheory.RegularRing
