-- Prove2me | solution 1 for GlobalTheory.ColFilt.isColumns_total
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:08.046935+00:00
-- url     : https://prove2.me/submissions/e62d7f48-c83a-4f56-891e-b5201eaff0e7

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
variable {ι}
variable (ι) {J : Type*} (Ij : J → CochainComplex C ℤ) (e : J → ℤ)
variable {ι}
namespace GlobalTheory.ColFilt
theorem _root_.solution (D : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [D.HasTotal (ComplexShape.up ℤ)] (hD : ∀ p k, 0 < p ∨ 0 < k → IsZero ((D.X p).X k)) :
    IsColumns (D.total (ComplexShape.up ℤ)) D.X (fun p k t h => D.ιTotal (ComplexShape.up ℤ) p k t h) where
  ext t Y f hf := HomologicalComplex₂.total.hom_ext _ fun p k h => by rw [comp_zero]; exact hf p k h
  desc p k t h Y g := by
    refine ⟨D.totalDesc fun c l h' => if hc : c = p then
      eqToHom (by
        obtain rfl : l = k := by
          have : c + l = t := h'
          omega
        rw [hc]) ≫ g else 0, ?_, fun c l h' hc => ?_⟩
    · rw [HomologicalComplex₂.ι_totalDesc]; simp
    · rw [HomologicalComplex₂.ι_totalDesc, dif_neg hc]
  diff p k t k' t' h h' hk Y f hf := by
    rw [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add, HomologicalComplex₂.ι_D₁_assoc,
      HomologicalComplex₂.ι_D₂_assoc,
      D.d₁_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) k t' (show p + 1 + k = t' by omega),
      D.d₂_eq _ p (show (ComplexShape.up ℤ).Rel k k' from hk) t' h', Linear.units_smul_comp, Linear.units_smul_comp,
      Category.assoc, Category.assoc, hf (p + 1) k _ (by omega), comp_zero, smul_zero, zero_add]
    rfl
  isZero := hD
end GlobalTheory.ColFilt
