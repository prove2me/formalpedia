-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.CovH.smul_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:25:13.499177+00:00
-- url     : https://prove2.me/submissions/e1789d89-1d46-4b43-b694-d85a6914c8d7

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
import Theorems.hex_77.hex_ea.Thm_GlobalTheory_SnMass_VolN_CovH_form_projF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d4.hex_ec.Thm_GlobalTheory_SnMass_FrameDual_Stab_inv
import Theorems.hex_c9.hex_47.Thm_GlobalTheory_SnMass_VolN_form_conj
import Theorems.hex_dd.hex_e1.Thm_GlobalTheory_SnMass_VolN_form_mem_inv
import Theorems.hex_e9.hex_20.Thm_GlobalTheory_SnMass_VolN_projF_mem
import Theorems.hex_27.hex_06.Thm_GlobalTheory_SnMass_VolN_projF_orth
import Theorems.hex_63.hex_e7.Thm_P2M_GlobalTheory_SnMass_VolN_form_smul_left__355df9c79b52


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable {E : Type} [Field E] [NumberField E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.SnMass.VolN.CovH
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j)
    {Λ : Submodule (𝓞 E) (Fin n → E)} (hSD : GlobalTheory.SgGlob.SelfDual σ J Λ) {r : ℕ} (e g : Fin r → Fin n → E)
    (hee : ∀ c d, form σ J (e c) (e d) = 0) (hgg : ∀ c d, form σ J (g c) (g d) = 0)
    (hge : ∀ c d, form σ J (g c) (e d) = if c = d then 1 else 0)
    (heg : ∀ c d, form σ J (e c) (g d) = if c = d then 1 else 0)
    (𝔞 : Fin r → FractionalIdeal (𝓞 E)⁰ E) (h0 : ∀ c, 𝔞 c ≠ 0) (hs : ∀ c, Stab σ (𝔞 c))
    (he : ∀ c, ∀ x ∈ 𝔞 c, x • e c ∈ Λ) (hg : ∀ c, ∀ x ∈ (𝔞 c)⁻¹, x • g c ∈ Λ)
    {I : FractionalIdeal (𝓞 E)⁰ E} (hI : I ≠ 0) (hIs : Stab σ I) {t : Fin n → E}
    (ht : ∀ b, form σ J t (e b) = 0 ∧ form σ J t (g b) = 0) :
    (∀ c ∈ I⁻¹, c • t ∈ Λ) ↔
      ∀ x ∈ Λ, (∀ b, form σ J x (e b) = 0 ∧ form σ J x (g b) = 0) → form σ J x t ∈ I := by
  have hΛ : ∀ v ∈ Λ, ∀ w ∈ Λ, form σ J v w ∈ (algebraMap (𝓞 E) E).range :=
    fun v hv w hw => (hSD.2 v).1 hv w hw
  constructor
  · intro h x hx _
    have := form_mem_inv σ J hσ hΛ (inv_ne_zero hI) (hIs.inv hσ hI) h hx
    rwa [inv_inv] at this
  · intro h c hc
    refine (hSD.2 _).2 fun w hw => ?_
    have h1 := h _ (projF_mem σ J hσ hΛ 𝔞 h0 hs e g he hg hw) (projF_orth σ J e g hee hgg hge heg w)
    rw [form_projF σ J hσ hJ e g ht] at h1
    rw [form_smul_left', ← form_conj σ J hσ hJ]
    have h2 := FractionalIdeal.mul_mem_mul hc (hIs _ h1)
    rw [inv_mul_cancel₀ hI] at h2
    exact (FractionalIdeal.mem_one_iff _).1 h2 |>.elim fun d hd => ⟨d, hd⟩
end GlobalTheory.SnMass.VolN.CovH
