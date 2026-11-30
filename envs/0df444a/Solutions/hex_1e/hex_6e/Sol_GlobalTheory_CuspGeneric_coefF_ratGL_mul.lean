-- Prove2me | solution 1 for GlobalTheory.CuspGeneric.coefF_ratGL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:09:34.425166+00:00
-- url     : https://prove2.me/submissions/3514b7f9-ed88-4400-bdf0-8436c20c3b6f

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquivStatement
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
import Theorems.hex_21.hex_79.Thm_GlobalTheory_CuspGeneric_MirCol_blkU_mul
import Theorems.hex_ff.hex_e5.Thm_GlobalTheory_CuspGeneric_MirCol_colEquiv_mem
import Theorems.hex_07.hex_3a.Thm_GlobalTheory_CuspGeneric_MirCol_dot_colAct
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_db.hex_ef.Thm_GlobalTheory_CuspGeneric_isCoLat_ratV
import Theorems.hex_12.hex_56.Thm_GlobalTheory_CuspGeneric_isMir_blkU
import Theorems.hex_3c.hex_9e.Thm_GlobalTheory_CuspGeneric_per_coef
import Theorems.hex_ed.hex_30.Thm_GlobalTheory_T_quotientAverage_map_lattice_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspGeneric
open MirCol
namespace GlobalTheory.CuspGeneric
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (ψ : AddChar (Ad E) ℂ), StdPsi ψ → ∀ (m : ℕ)
    (f : GA E a → ℂ), Continuous f → (∀ γ : GL (Fin a) E, IsMir (m + 1) γ → ∀ g, f (ratGL E a γ * g) = f g) →
    ∀ γ : GL (Fin a) E, IsMir (m + 1) γ → ∀ (ξ : UnipotentBlockColumnIndex a (m + 1) (m + 1) → E) (g : GA E a),
    coefF ψ (m + 1) ξ f (ratGL E a γ * g) =
      coefF ψ (m + 1) (fun t => ∑ s : UnipotentBlockColumnIndex a (m + 1) (m + 1), ξ s * γ.val s.1.1 t.1.1) f g := by
  intro E _ _ a ψ hψ m f hf hl γ hγ ξ g
  have hr : ∀ i l : Fin a, m + 1 ≤ (i : ℕ) → γ.val i l = (1 : Matrix (Fin a) (Fin a) E) i l :=
    fun i l h => hγ i l (Or.inl h)
  have hri := inv_rows γ hr
  have hper := per_coef hψ (fun t => ∑ s : UnipotentBlockColumnIndex a (m + 1) (m + 1), ξ s * γ.val s.1.1 t.1.1) hf
    (fun c g => hl _ (isMir_blkU c) g) g
  have hmem : ∀ x : UnipotentBlockColumnIndex a (m + 1) (m + 1) → Ad E,
      colEquiv γ⁻¹ hri x ∈ ratV E (UnipotentBlockColumnIndex a (m + 1) (m + 1)) ↔ x ∈ ratV E (UnipotentBlockColumnIndex a (m + 1) (m + 1)) :=
    fun x => colEquiv_mem γ⁻¹ hri x
  have key := GlobalTheory.T.quotientAverage_map_lattice_equiv _ _ (ratV E (UnipotentBlockColumnIndex a (m + 1) (m + 1))) (ratV E (UnipotentBlockColumnIndex a (m + 1) (m + 1)))
    (isCoLat_ratV E _) (isCoLat_ratV E _) (colEquiv γ⁻¹ hri) hmem _ hper
  change avg _ _ = avg _ _
  rw [← key]
  congr 1
  funext x
  have hx : colAct (ratGL E a γ).val (colEquiv γ⁻¹ hri x) = x :=
    colAct_colAct (ratGL_rows _ hr) (ratGL_rows _ hri)
      (by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]) x
  have hd : dot (fun t => ∑ s : UnipotentBlockColumnIndex a (m + 1) (m + 1), ξ s * γ.val s.1.1 t.1.1) (colEquiv γ⁻¹ hri x) = dot ξ x := by
    rw [← dot_colAct, hx]
  have hu : blkU x * (ratGL E a γ * g) = ratGL E a γ * (blkU (colEquiv γ⁻¹ hri x) * g) := by
    rw [← mul_assoc, blkU_mul (ratGL E a γ) (ratGL_rows _ hr), mul_assoc, ← map_inv]
    rfl
  beta_reduce
  rw [hd, hu, hl γ hγ]
end GlobalTheory.CuspGeneric
