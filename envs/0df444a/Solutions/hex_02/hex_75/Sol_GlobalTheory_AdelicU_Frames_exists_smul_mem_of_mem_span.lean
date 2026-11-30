-- Prove2me | solution 1 for GlobalTheory.AdelicU.Frames.exists_smul_mem_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:03.613189+00:00
-- url     : https://prove2.me/submissions/5b09a78e-2243-493c-9f95-c2044cb99b48

import Mathlib
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Frames
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField F] [NumberField E]
namespace GlobalTheory.AdelicU.Frames
theorem _root_.solution (M : Submonoid (𝓞 F)) {A : Type} [CommRing A] [Algebra A E]
    (hA : ∀ a : A, ∃ s ∈ M, ∃ r : 𝓞 E, algebraMap F E s * algebraMap A E a = r)
    {L : Submodule (𝓞 E) (Fin n → E)} {x : Fin n → E} (hx : x ∈ Submodule.span A (L : Set (Fin n → E))) :
    ∃ s ∈ M, algebraMap F E s • x ∈ L := by
  have hL : ∀ (s : 𝓞 F), ∀ y ∈ L, algebraMap F E s • y ∈ L := fun s y hy =>
    L.smul_mem (algebraMap (𝓞 F) (𝓞 E) s) hy
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_mem _, hL _ _ hy⟩
  | zero => exact ⟨1, one_mem _, hL _ _ (zero_mem _)⟩
  | add y z _ _ hy hz =>
    obtain ⟨s, hs, hy⟩ := hy
    obtain ⟨t, ht, hz⟩ := hz
    refine ⟨s * t, mul_mem hs ht, ?_⟩
    have := add_mem (hL t _ hy) (hL s _ hz)
    rwa [smul_smul, smul_smul, mul_comm, ← smul_add, ← map_mul, ← map_mul] at this
  | smul a y _ hy =>
    obtain ⟨s, hs, hy⟩ := hy
    obtain ⟨t, ht, r, hr⟩ := hA a
    refine ⟨s * t, mul_mem hs ht, ?_⟩
    have : (r : E) • algebraMap F E s • y ∈ L := L.smul_mem r hy
    convert this using 1
    rw [← hr, ← algebraMap_smul E a y, smul_smul, smul_smul, RingOfIntegers.coe_eq_algebraMap (s * t),
      map_mul, map_mul]
    congr 1
    ring
end GlobalTheory.AdelicU.Frames
