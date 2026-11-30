-- Prove2me | solution 1 for UpperTheory.GalC.Alg.length_le_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:26.143139+00:00
-- url     : https://prove2.me/submissions/2d0ae81a-0281-49ad-9bcd-6f778f005e3e

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_d9.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
namespace UpperTheory.GalC.Alg
theorem _root_.solution {O Q C : Type} [CommRing O] [AddCommGroup Q] [Module O Q] [AddCommGroup C] [Module O C] {m : ℕ}
    (b : Fin m → Q) (hb : Submodule.span O (Set.range b) = ⊤) (π : Q →ₗ[O] C) (hπ : Function.Surjective π) (A : O)
    (hA : ∀ q, A • π q = 0) : Module.length O C ≤ m * Module.length O (O ⧸ Ideal.span {A}) := by
  classical
  have hI : ∀ i, (Ideal.span {A} : Submodule O O) ≤ LinearMap.ker (LinearMap.toSpanSingleton O C (π (b i))) := by
    intro i x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp [LinearMap.mem_ker, mul_smul, hA]
  let g : (Fin m → O ⧸ Ideal.span {A}) →ₗ[O] C :=
    ∑ i, ((Ideal.span {A} : Submodule O O).liftQ (LinearMap.toSpanSingleton O C (π (b i))) (hI i)).comp
      (LinearMap.proj i)
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨q, rfl⟩ := hπ c
    have hq : q ∈ Submodule.span O (Set.range b) := hb ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hq
    refine ⟨fun i => Submodule.Quotient.mk (r i), ?_⟩
    simp [g, ← hr, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => rfl
  calc Module.length O C ≤ Module.length O (Fin m → O ⧸ Ideal.span {A}) := Module.length_le_of_surjective g hg
    _ = m * Module.length O (O ⧸ Ideal.span {A}) := by simp
end UpperTheory.GalC.Alg
