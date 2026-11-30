-- Prove2me | solution 1 for GlobalTheory.Doubling.HgtDenom.lat_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:50.047182+00:00
-- url     : https://prove2.me/submissions/dde1f425-0e6f-4bda-a835-f964273162a7

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_2a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocal
import Theorems.hex_62.hex_1b.Thm_GlobalTheory_Doubling_HgtDenom_std_denom
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6b.hex_87.Thm_GlobalTheory_AdelicU_Frames_exists_isLatticeFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Doubling GlobalTheory.Doubling.HgtDenom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Doubling.HgtDenom
theorem _root_.solution {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E))
    [Submodule.IsLattice E L] (v : HeightOneSpectrum (𝓞 F))
    (M : GL (Fin n) (Fv F v ⊗[F] E)) (hM : ∀ x ∈ latLoc F L v, M.1 *ᵥ x ∈ latLoc F L v) :
    ‖Algebra.norm (Fv F v) M.1.det‖₊ ≤ 1 ∧ ∀ m : ℕ, ‖(m : Fv F v)‖₊ ≤ ‖Algebra.norm (Fv F v) M.1.det‖₊ →
      ∀ y ∈ latLoc F L v, m • ((M⁻¹).1 *ᵥ y) ∈ latLoc F L v := by
  obtain ⟨a, ha⟩ := Frames.exists_isLatticeFrame (F := F) L
  have hb := ha v
  set b := Formalism.UG.bc (compFin F E v) a
  have hb' : ∀ y ∈ latLoc F L v, ∀ i, ((b⁻¹).1 *ᵥ y) i ∈ intLoc F E v := fun y hy =>
    (hb _).2 (by rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec])
  have hent : ∀ i j, (b⁻¹ * M * b).1 i j ∈ intLoc F E v := fun i j => by
    have h1 : ∀ k, (Pi.single j 1 : Fin n → Fv F v ⊗[F] E) k ∈ intLoc F E v := fun k => by
      rw [Pi.single_apply]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    have h2 := hb' _ (hM _ ((hb _).1 h1)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h2
    exact h2
  have hdet : (b⁻¹ * M * b).1.det = M.1.det := by
    rw [Units.val_mul, Units.val_mul]; exact Matrix.det_units_conj' b M.1
  obtain ⟨h1, h2⟩ := std_denom hσ v _ hent
  rw [hdet] at h1 h2
  refine ⟨h1, fun m hm y hy => ?_⟩
  have h3 := (hb _).1 (h2 m hm _ (hb' y hy))
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul] at h3
  have e : b * (b⁻¹ * M * b)⁻¹ * b⁻¹ = M⁻¹ := by group
  rwa [e] at h3
end GlobalTheory.Doubling.HgtDenom
