-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geometric_sum_mem_cocycles_02ed7d6bd5b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:17:11.21148+00:00
-- url     : https://prove2.me/submissions/f0c9e5bd-45d5-4946-925e-32558dabec6d

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_90.hex_c9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_add_0fc564849df1
import Theorems.hex_68.hex_aa.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_periodic_1c0ded0ee970
import Theorems.hex_46.hex_46.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_deg_mul_9ecb394ad1ac
import Theorems.hex_d2.hex_57.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_continuous_comp_of_isOpen_ker_733f687d7b21
import Theorems.hex_15.hex_eb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_rho_eq_pow_26935f0703ca
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {R : Type*} [CommRing R] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  {I : Subgroup D} {φ : D}
variable {rho : Representation R D M}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
theorem _root_.solution (hc : ContAction rho) (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hI : ∀ σ ∈ I, rho σ = 1) {N : ℕ} [NeZero N] (d : D →* Multiplicative (ZMod N))
    (hd : IsOpen (d.ker : Set D)) (hdI : ∀ σ ∈ I, d σ = 1)
    (hdφ : d φ = Multiplicative.ofAdd 1) (hN : rho φ ^ N = 1) (m : M)
    (hS : geo (rho φ) m N = 0) : (fun g => geo (rho φ) m (deg d g)) ∈ Z1 rho := by
  refine ⟨continuous_comp_of_isOpen_ker d hd (fun z => geo (rho φ) m (Multiplicative.toAdd z).val),
    fun g h => ?_⟩
  show geo (rho φ) m (deg d (g * h)) = geo (rho φ) m (deg d g) + rho g (geo (rho φ) m (deg d h))
  rw [deg_mul, (geo_periodic _ _ hS).map_mod_nat, geo_add,
    rho_eq_pow hc hgen hI d hd hdI hdφ hN g]
end GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
