-- Prove2me | solution 1 for Formalism.MainNotions.N.K.CoefT.len_sel_le_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:51:04.520972+00:00
-- url     : https://prove2.me/submissions/71809bc5-b004-40ee-a448-9c0642e61cb3

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_3e.hex_99.Def_Formalism_AdmissibleDesigns_H1MapMemLocallyConstant
import Theorems.hex_1e.hex_1f.Thm_Formalism_MainNotions_N_K_CoefT_h1Map_mk_alt
import Theorems.hex_36.hex_19.Thm_Formalism_MainNotions_N_K_CoefT_h1Map_mem_selmer
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset IsLocalRing Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.GaloisCohomology
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.CoefT
open Formalism.MainNotions.N.K.ShaT
variable {R S G M M' : Type} [CommRing R] [CommRing S] [Algebra S R] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M] [AddCommGroup M'] [Module S M']
namespace Formalism.MainNotions.N.K.CoefT
theorem _root_.solution (ρ : Representation R G M) (ρ' : Representation S G M') {ι : Type} [Fintype ι]
    (Φ : M ≃ₗ[S] (ι → M')) (hΦ : ∀ g m j, Φ (ρ g m) j = ρ' g (Φ m j)) {V VS : Type} (J : V → Subgroup G)
    (JS : VS → Subgroup G) (D : ℕ → Subgroup G) (Iq : ∀ w, Subgroup (D w)) (qs P : Finset ℕ) :
    Module.length S ↥(selRep2 ρ J JS D (Fsha ρ D Iq qs) P) ≤
      (Fintype.card ι : ℕ∞) * Module.length S ↥(selRep2 ρ' J JS D (Fsha ρ' D Iq qs) P) := by
  let π : ι → (M →ₗ[S] M') := fun j => (LinearMap.proj j).comp Φ.toLinearMap
  have hπ : ∀ j g m, π j (ρ g m) = ρ' g (π j m) := fun j g m => hΦ g m j
  let Fm : ↥(selRep2 ρ J JS D (Fsha ρ D Iq qs) P) →ₗ[S] (ι → ↥(selRep2 ρ' J JS D (Fsha ρ' D Iq qs) P)) :=
    { toFun := fun x j => ⟨h1MapAlt ρ ρ' (π j) (hπ j) x, h1Map_mem_selmer ρ ρ' (π j) (hπ j) J JS D Iq qs P x.2⟩
      map_add' := fun x y => funext fun j => Subtype.ext (map_add (h1MapAlt ρ ρ' (π j) (hπ j)) (x : H1z ρ) (y : H1z ρ))
      map_smul' := fun a x => funext fun j => Subtype.ext (map_smul (h1MapAlt ρ ρ' (π j) (hπ j)) a (x : H1z ρ)) }
  have hinj : Function.Injective Fm := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ h0
    rw [LinearMap.mem_ker] at h0
    have h0' : ∀ j, h1MapAlt ρ ρ' (π j) (hπ j) x = 0 := fun j => congrArg Subtype.val (congrFun h0 j)
    apply Subtype.ext
    show x = 0
    clear h0 hx
    induction x using Submodule.Quotient.induction_on with
    | H c =>
      have hj : ∀ j, ∃ v : M', ∀ g, ρ' g v - v = π j ((c : G → M) g) := by
        intro j
        have := h0' j
        rw [h1Map_mk_alt, Submodule.Quotient.mk_eq_zero] at this
        obtain ⟨v, hv⟩ := this
        exact ⟨v, fun g => congrFun hv g⟩
      choose v hv using hj
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨Φ.symm v, funext fun g => ?_⟩
      show ρ g (Φ.symm v) - Φ.symm v = (c : G → M) g
      apply Φ.injective
      funext j
      rw [map_sub, Pi.sub_apply, hΦ, LinearEquiv.apply_symm_apply]
      exact hv j g
  calc Module.length S ↥(selRep2 ρ J JS D (Fsha ρ D Iq qs) P)
      ≤ Module.length S (ι → ↥(selRep2 ρ' J JS D (Fsha ρ' D Iq qs) P)) := Module.length_le_of_injective Fm hinj
    _ = (Fintype.card ι : ℕ∞) * Module.length S ↥(selRep2 ρ' J JS D (Fsha ρ' D Iq qs) P) := by
      rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end Formalism.MainNotions.N.K.CoefT
