-- Prove2me | solution 1 for GlobalTheory.BasePairs.sameSS_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:21:21.371524+00:00
-- url     : https://prove2.me/submissions/3f49a6a6-8249-43c7-80d3-db94810adcff

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_81.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsQuotOfAdmissible
import Theorems.hex_5f.hex_9b.Thm_GlobalTheory_BasePairs_latRep_twLat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_45.hex_38.Thm_GlobalTheory_AdmLoc_SameSS_piRep
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_05.hex_3f.Thm_GlobalTheory_BasePairs_IsTrace_trans
import Theorems.hex_d4.hex_0a.Thm_GlobalTheory_BasePairs_exists_quot_equiv
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_BasePairs_exists_ref_equiv
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_BasePairs_sameSS_twist_residue
import Theorems.hex_90.hex_b2.Thm_GlobalTheory_BasePairs_sumFull_sameSS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.BasePairs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O} {k : Type} [Field k] [Algebra O k]
namespace GlobalTheory.BasePairs
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL] (hlam : Irreducible Γ.lam)
    (hs : Function.Surjective (algebraMap O k)) (hk : ∀ x, algebraMap O k x = 0 ↔ Γ.lam ∣ x)
    (hθ : Continuous fun g => algebraMap O LL (Γ.χ₁⁻¹ g)) {A₀ A : Ob k G}
    {q₀ : ↥(twLat Γ.T₀ Γ.χ₁⁻¹ hθ).L.T →ₗ[O] (Fin A₀.m → k)} (h₀ : Onto (twLat Γ.T₀ Γ.χ₁⁻¹ hθ) A₀ q₀)
    (hK₀ : KerIs Γ.lam q₀) (ω : G →* kˣ) (hω : ∀ g, (ω g : k) = algebraMap O k (Γ.ε g))
    {t μ : ℕ} {U : ZMod n → Multiset ℤ} {T : LocLat G Qp LL O} (hT : SumFull PD emb Γ t U μ T)
    {q : ↥(twLat T Γ.χ₁⁻¹ hθ).L.T →ₗ[O] (Fin A.m → k)} (h : Onto (twLat T Γ.χ₁⁻¹ hθ) A q) (hK : KerIs Γ.lam q) :
    SameSS A.ρ (piRep fun _ : Fin μ => refSum A₀ ω t) := by
  obtain ⟨e₀, he₀⟩ := exists_ref_equiv Γ hs hk A₀ q₀ h₀.1 hK₀
    (fun g x => (congrArg q₀ (latRep_twLat Γ.T₀ _ hθ g x).symm).trans (h₀.2 g x)) ω hω t
  obtain ⟨e, he⟩ := exists_quot_equiv (M := ↥T.L.T) q h.1 hK
  refine sameSS_twist_residue (π := modRep (latRep T.L) Γ.lam) (π' := piRep fun _ : Fin μ => Γ.refRep t)
    hs Γ.χ₁⁻¹ e (fun g x => ?_) (LinearEquiv.piCongrRight fun _ => e₀)
    (fun g x => funext fun j => he₀ g (x j)) (sumFull_sameSS hlam hT)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (he (twistRep (latRep T.L) Γ.χ₁⁻¹ g x)).trans
    (((congrArg q (latRep_twLat T _ hθ g x).symm).trans (h.2 g x)).trans (congrArg (A.ρ g) (he x).symm))
end GlobalTheory.BasePairs
