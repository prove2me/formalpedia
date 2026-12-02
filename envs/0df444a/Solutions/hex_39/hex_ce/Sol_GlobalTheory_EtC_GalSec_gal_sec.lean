-- Prove2me | solution 1 for GlobalTheory.EtC.GalSec.gal_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:34:47.386423+00:00
-- url     : https://prove2.me/submissions/0913ff13-ed28-4137-9514-bf9308eadae5

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeSheafHomValueAtCechNerveSimplexBijectiveStatement
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_cc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisLocallyConstantTupleRingTensorPowerUniversStatement
import Definitions.hex_8a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsLimitWidePullbackStatement
import Definitions.hex_27.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecLocallyConstantStatement
import Definitions.hex_d5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisActionFinitarySheafSectionLocallyConstantStatement
import Definitions.hex_43.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentFreeSheafCechLevelSepClosure
import Theorems.hex_1f.hex_a7.Thm_GlobalTheory_EtC_GalSec_gal_sec_of
import Theorems.hex_26.hex_45.Thm_GlobalTheory_EtC_FreeHom_ext
import Theorems.hex_a5.hex_2d.Thm_GlobalTheory_T_galoisAction_finitarySheafSection_locallyConstant
import Theorems.hex_16.hex_ef.Thm_GlobalTheory_T_galoisLocallyConstantTupleRing_tensorPower_universal
import Theorems.hex_fd.hex_25.Thm_GlobalTheory_T_sec_exists_of_isLocallyConstant_locallyConstant
import Theorems.hex_76.hex_2c.Thm_GlobalTheory_T_spec_widePushout_isLimit_widePullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open Simplicial
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GalSec
namespace GlobalTheory.EtC.GalSec
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (k : ℕ), Function.Injective (fun (s : (free R).obj ((cech (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj (op ⦋k⦌)) ⟶ F) (σ : Fin (k + 1) → (Ω ≃ₐ[K] Ω)) => val s (Spec (CommRingCat.of Ω)) (cechPt (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) k (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) (fun i => Spec.map (CommRingCat.ofHom ((σ i : Ω ≃ₐ[K] Ω) : Ω →+* Ω))) (fun i => by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext fun x => (σ i).commutes x))) ∧ (∀ s : (free R).obj ((cech (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj (op ⦋k⦌)) ⟶ F, IsLocallyConstant (fun σ : Fin (k + 1) → (Ω ≃ₐ[K] Ω) => val s (Spec (CommRingCat.of Ω)) (cechPt (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) k (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) (fun i => Spec.map (CommRingCat.ofHom ((σ i : Ω ≃ₐ[K] Ω) : Ω →+* Ω))) (fun i => by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext fun x => (σ i).commutes x)))) ∧ ∀ φ : (Fin (k + 1) → (Ω ≃ₐ[K] Ω)) → Sec F (Spec (CommRingCat.of Ω)), IsLocallyConstant φ → (∀ (τ : Ω ≃ₐ[K] Ω) (σ : Fin (k + 1) → (Ω ≃ₐ[K] Ω)), φ (fun i => τ * σ i) = Sec.res (Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω))) (φ σ)) → ∃ s : (free R).obj ((cech (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj (op ⦋k⦌)) ⟶ F, ∀ σ, val s (Spec (CommRingCat.of Ω)) (cechPt (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) k (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) (fun i => Spec.map (CommRingCat.ofHom ((σ i : Ω ≃ₐ[K] Ω) : Ω →+* Ω))) (fun i => by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext fun x => (σ i).commutes x)) = φ σ :=
  gal_sec_of GlobalTheory.T.galoisLocallyConstantTupleRing_tensorPower_universal GlobalTheory.T.spec_widePushout_isLimit_widePullback GlobalTheory.T.sec_exists_of_isLocallyConstant_locallyConstant GlobalTheory.T.galoisAction_finitarySheafSection_locallyConstant
end GlobalTheory.EtC.GalSec
