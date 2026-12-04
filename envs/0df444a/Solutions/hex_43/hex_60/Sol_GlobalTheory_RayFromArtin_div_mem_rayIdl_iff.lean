-- Prove2me | solution 1 for GlobalTheory.RayFromArtin.div_mem_rayIdl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:50:22.084731+00:00
-- url     : https://prove2.me/submissions/41b9cbd3-fe72-4580-b9fc-e31440810127

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenConnectedComponentOfOneInf
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Theorems.hex_fc.hex_5c.Thm_GlobalTheory_RayFromArtin_mem_rayUnits_iff
import Theorems.hex_f1.hex_26.Thm_GlobalTheory_RayFromArtin_mem_connectedComponentOfOne_of_pos
import Theorems.hex_9d.hex_ac.Thm_GlobalTheory_RayFromArtin_infPart_unifIdl
import Theorems.hex_72.hex_81.Thm_GlobalTheory_RayFromArtin_ev_unifIdl
import Theorems.hex_9e.hex_59.Thm_GlobalTheory_RayFromArtin_valued_unifIdl
import Theorems.hex_84.hex_f2.Thm_GlobalTheory_RayFromArtin_valued_algebraMap
import Theorems.hex_00.hex_2c.Thm_GlobalTheory_RayFromArtin_ev_diagUnits
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_94.hex_1e.Thm_GlobalTheory_AdicValuationCountFactors_valuation_eq_exp_neg_count
import Theorems.hex_a4.hex_18.Thm_GlobalTheory_HeckeGal_pos_of_mem_connectedComponentOfOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.RayFieldCompare GlobalTheory.Mem.Chr GlobalTheory.Mem.LocTriv
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RayFromArtin
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.RayFromArtin
theorem _root_.solution {𝔪 : Ideal (𝓞 K)} (hm : 𝔪 ≠ ⊥) (J : idealsPrimeTo 𝔪) (k : Kˣ) :
    diagUnits K k * (unifIdl 𝔪 J)⁻¹ ∈ rayIdl 𝔪 ↔ k ∈ rayUnits 𝔪 ∧ toPrincipalIdeal (𝓞 K) K k = J.1 := by
  have e0 : ∀ v, ev v ((diagUnits K k * (unifIdl 𝔪 J)⁻¹ : Ideles K) : AdeleRing (𝓞 K) K) =
      algebraMap K (v.adicCompletion K) k * (ev v (unifIdl 𝔪 J : AdeleRing (𝓞 K) K))⁻¹ := fun v => by
    rw [Units.val_mul, map_mul, ev_diagUnits, map_units_inv]
  have e1 : diagUnits K k * (unifIdl 𝔪 J)⁻¹ ∈ unitIdl K ↔ toPrincipalIdeal (𝓞 K) K k = J.1 := by
    have : ∀ v, Valued.v (ev v ((diagUnits K k * (unifIdl 𝔪 J)⁻¹ : Ideles K) : AdeleRing (𝓞 K) K)) = 1 ↔
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (k : K)) =
          FractionalIdeal.count K v (J.1 : FractionalIdeal (𝓞 K)⁰ K) := fun v => by
      rw [e0, map_mul, map_inv₀, valued_unifIdl, valued_algebraMap, mul_inv_eq_one₀ WithZero.exp_ne_zero,
        GlobalTheory.Idele.valuation_eq_exp_neg_count v k.ne_zero, WithZero.exp_inj, neg_inj]
    rw [Units.ext_iff, coe_toPrincipalIdeal]
    exact ⟨fun h => GlobalTheory.Idele.eq_of_count_eq (FractionalIdeal.spanSingleton_ne_zero_iff.2 k.ne_zero) J.1.ne_zero
      fun v => (this v).1 (h v), fun h v => (this v).2 (by rw [h])⟩
  have e2 : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪 →
      Valued.v (ev v ((diagUnits K k * (unifIdl 𝔪 J)⁻¹ : Ideles K) : AdeleRing (𝓞 K) K) - 1) =
        v.valuation K ((k : K) - 1) := fun v hv => by
    rw [e0, ev_unifIdl, J.2 v hv, zpow_zero, inv_one, mul_one, ← valued_algebraMap, map_sub (algebraMap K _), map_one]
  have e3 : infPart (diagUnits K k * (unifIdl 𝔪 J)⁻¹) =
      Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom k := by
    rw [map_mul, map_inv, infPart_unifIdl, inv_one, mul_one]
    exact Units.ext rfl
  rw [mem_rayUnits_iff hm]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun v hv => e2 v hv ▸ h2 v hv, pos_of_mem_connectedComponentOfOne K k (e3 ▸ h3)⟩, e1.1 h1⟩
  · rintro ⟨⟨h2, h3⟩, h1⟩
    exact ⟨e1.2 h1, fun v hv => (e2 v hv).symm ▸ h2 v hv, e3 ▸ mem_connectedComponentOfOne_of_pos k h3⟩
end GlobalTheory.RayFromArtin
