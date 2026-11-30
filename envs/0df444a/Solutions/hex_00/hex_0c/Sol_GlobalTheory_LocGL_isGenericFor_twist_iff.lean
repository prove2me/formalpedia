-- Prove2me | solution 1 for GlobalTheory.LocGL.isGenericFor_twist_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:28:14.027819+00:00
-- url     : https://prove2.me/submissions/268f5540-78be-4fe0-bd89-80f3b27c8aec

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_cd.hex_bc.Thm_GlobalTheory_SmGL_det_eq_one_of_mem_unipRad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open scoped Topology
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}
namespace GlobalTheory.LocGL
theorem _root_.solution {ψ : AddChar k Circle} {π : Representation ℂ (GL (Fin N) k) V} (χ : kˣ →* ℂˣ) :
    IsGenericFor ψ (twist π (detChar (Fin N) χ)) ↔ IsGenericFor ψ π := by
  have hdet : ∀ u : unipB k (Fin N), ((detChar (Fin N) χ (u : GL (Fin N) k) : ℂˣ) : ℂ) = 1 := by
    intro u
    rw [detChar_apply, det_eq_one_of_mem_unipRad k u.2, map_one, Units.val_one]
  unfold IsGenericFor
  constructor
  · intro h
    refine nontrivial_twJacquet_of_surjective (ρ := π) LinearMap.id Function.surjective_id
      (fun u v => ?_) h
    have e : π u v = twist π (detChar (Fin N) χ) u v := by rw [twist_apply, hdet u, one_smul]
    rw [LinearMap.id_apply, e]
    exact sub_smul_mem_twKer' _ _ _ _ u.2 _
  · intro h
    refine nontrivial_twJacquet_of_surjective (σ := π) LinearMap.id Function.surjective_id
      (fun u v => ?_) h
    have e : twist π (detChar (Fin N) χ) u v = π u v := by rw [twist_apply, hdet u, one_smul]
    rw [LinearMap.id_apply, e]
    exact sub_smul_mem_twKer' _ _ _ _ u.2 _
end GlobalTheory.LocGL
