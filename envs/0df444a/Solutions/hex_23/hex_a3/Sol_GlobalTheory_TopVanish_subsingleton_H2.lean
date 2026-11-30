-- Prove2me | solution 1 for GlobalTheory.TopVanish.subsingleton_H2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:33:32.841684+00:00
-- url     : https://prove2.me/submissions/42e520bb-77d8-4ebb-b4c9-45fa75278e94

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_89.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZeroStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep GoodO)
open GlobalTheory GlobalTheory.TopVanish
namespace GlobalTheory.TopVanish
theorem _root_.solution {N : ℕ} {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    (Φ : G' ≃* G) (h1 : Continuous Φ) (h2 : Continuous Φ.symm) {O M : Type} [CommRing O] [AddCommGroup M]
    [Module O M] [Module (ZMod N) M] [TopologicalSpace M] [DiscreteTopology M] (π : Representation O G' M)
    (χ : G →* (ZMod N)ˣ) (rho : Representation (ZMod N) G M) (hrho : ∀ g m, rho g m = π (Φ.symm g) m)
    (hb : Function.Injective (ReciprocityTheory.Gal.cup20 χ rho (MonoidHom.id _)))
    (hφ : ∀ φ : M →+ ZMod N, (∀ g m, φ (π g m) = (χ (Φ g) : ZMod N) * φ m) → φ = 0) :
    Subsingleton (ReciprocityTheory.Def.H2 π ⊤) := by
  have h0 : ∀ φ : ReciprocityTheory.Gal.H0 ((ReciprocityTheory.Gal.twDual χ rho).comp (MonoidHom.id G)), φ = 0 := fun φ => by
    have h := hφ (show M →ₗ[ZMod N] ZMod N from φ.1).toAddMonoidHom fun g m => by
      have h3 := congrArg (fun f : ReciprocityTheory.Gal.TDual (ZMod N) M => f (π g m)) (φ.2 (Φ g))
      change (χ (Φ g) : ZMod N) * φ.1 (rho (Φ g)⁻¹ (π g m)) = φ.1 (π g m) at h3
      rw [hrho, map_inv, Φ.symm_apply_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply] at h3
      exact h3.symm
    exact Subtype.ext (ReciprocityTheory.Gal.TDual.ext fun m => DFunLike.congr_fun h m)
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hz' : (fun p : G × G => z (Φ.symm p.1, Φ.symm p.2)) ∈ ReciprocityTheory.Gal.Z2 (rho.comp (MonoidHom.id G)) := by
    refine ⟨hz.1.1.continuous.comp (h2.prodMap h2), fun g h k => ?_⟩
    have h3 := congrFun hz.2 (Φ.symm g, Φ.symm h, Φ.symm k)
    change rho g _ - _ + _ - _ = 0
    beta_reduce
    rw [hrho, map_mul, map_mul]
    exact h3
  have h4 : (Submodule.Quotient.mk ⟨_, hz'⟩ : ReciprocityTheory.Gal.H2 (rho.comp (MonoidHom.id G))) = 0 := by
    apply hb
    ext φ
    rw [h0 φ, map_zero, map_zero]
  obtain ⟨b, hb1, hb2⟩ := (Submodule.Quotient.mk_eq_zero _).1 h4
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨fun g => b (Φ g),
    ⟨(IsLocallyConstant.iff_continuous _).2 (Continuous.comp hb1 h1), fun _ => trivial⟩, funext fun p => ?_⟩
  have h5 := congrFun hb2 (Φ p.1, Φ p.2)
  change rho (Φ p.1) (b (Φ p.2)) - b (Φ p.1 * Φ p.2) + b (Φ p.1) = z (Φ.symm (Φ p.1), Φ.symm (Φ p.2)) at h5
  rw [hrho, ← map_mul, Φ.symm_apply_apply, Φ.symm_apply_apply] at h5
  exact h5
end GlobalTheory.TopVanish
