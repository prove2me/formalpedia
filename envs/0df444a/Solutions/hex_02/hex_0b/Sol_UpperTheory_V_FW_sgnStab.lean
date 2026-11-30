-- Prove2me | solution 1 for UpperTheory.V.FW.sgnStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:33:23.70904+00:00
-- url     : https://prove2.me/submissions/eb6d43ab-4d63-4808-bb1b-a60897d0bdee

import Definitions.hex_1e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CycRepApply
import Definitions.hex_27.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_ConjEq
import Definitions.hex_a7.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_SgnStab
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c6.hex_3c.Thm_UpperTheory_V_FW_conjEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Stick UpperTheory.V.FW
open scoped nonZeroDivisors
private theorem embT_mul (M : ℕ) [NeZero M] (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {M} ℚ L]
    (φ : L →+* ℂ) (g x : (ZMod M)ˣ) (a : L) : embT M L φ (g * x) a = embT M L φ x (sg M L g a) := by
  rw [mul_comm g x]
  simp [embT, map_mul, AlgEquiv.mul_apply]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Stick UpperTheory.V.FW
open scoped nonZeroDivisors
namespace UpperTheory.V.FW
theorem _root_.solution :
    ∀ (M : ℕ) [NeZero M] (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {M} ℚ L] [IsCMField L] (φ : L →+* ℂ), Function.Surjective (embT M L φ) ∧ (∀ a : L, cE L a = a → sgn (embT M L φ) a ∈ evenF (-1 : (ZMod M)ˣ)) ∧ (∀ f ∈ sgnE (embT M L φ), ∀ g, (fun x => f (g * x)) ∈ sgnE (embT M L φ)) ∧ (fun _ => (1 : ZMod 2)) ∈ sgnE (embT M L φ) := by
  intro M _ L _ _ _ _ φ
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {M} ℚ L
  have hc : ∀ a : L, sg M L (-1) a = cE L a := fun a => by
    have h := congrArg (fun e : L ≃+* L => e a) (conjEq M L).1
    simpa using h
  have hcomm : ∀ (g : (ZMod M)ˣ) (a : L), cE L (sg M L g a) = sg M L g (cE L a) := by
    intro g a
    rw [← hc, ← hc, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ψ
    obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ ψ
      (Subsingleton.elim _ _)
    refine ⟨(sg M L).symm σ.symm, ?_⟩
    rw [← hσ]
    ext x
    simp [embT]
  · intro a ha g
    simp only [sgn]
    rw [embT_mul, hc, ha]
  · intro f hf g
    induction hf using AddSubgroup.closure_induction with
    | mem f hf =>
      obtain ⟨u, hu, rfl⟩ := hf
      apply AddSubgroup.subset_closure
      have hv : ((Units.map (sgO M L g).toMonoidHom u : 𝓞 L) : L) = sg M L g ((u : 𝓞 L) : L) := by
        simp [sgO, RingOfIntegers.mapRingEquiv_apply]
      refine ⟨Units.map (sgO M L g).toMonoidHom u, ?_, ?_⟩
      · rw [hv, hcomm, hu]
      · funext x
        simp only [sgn, hv, embT_mul]
    | zero => exact zero_mem _
    | add f h _ _ hf hh => exact add_mem hf hh
    | neg f _ hf => exact neg_mem hf
  · apply AddSubgroup.subset_closure
    refine ⟨-1, ?_, ?_⟩
    · simp
    · funext x
      simp [sgn]
end UpperTheory.V.FW
