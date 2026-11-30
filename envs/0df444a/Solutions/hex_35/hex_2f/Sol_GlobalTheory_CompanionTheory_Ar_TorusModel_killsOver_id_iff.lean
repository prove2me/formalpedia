-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TorusModel.killsOver_id_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:46:14.413354+00:00
-- url     : https://prove2.me/submissions/3c10f0e8-edd0-423c-9329-8c5e85809015

import Mathlib
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusModel
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]
namespace GlobalTheory.CompanionTheory.Ar.TorusModel
theorem _root_.solution (Y : AddSubgroup X) {B : Type} [CommRing B] [Nontrivial B] (b : Sp B ⟶ S) :
    KillsOver (𝟙 (splitTorus S X)) Y b ↔ Y = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro χ _
    obtain ⟨t, ht⟩ := exists_charVal (X := X) (spMap (algebraMap B (AddMonoidAlgebra B (X ⧸ Y))) ≫ b)
      (MonoidHom.toHomUnits ((AddMonoidAlgebra.of B (X ⧸ Y)).comp
        (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' Y))))
    have ht' : ∀ χ, charVal t χ = AddMonoidAlgebra.single (QuotientAddGroup.mk χ : X ⧸ Y) 1 := ht
    have h1 := h _ _ t fun y hy => by
      rw [ht', (QuotientAddGroup.eq_zero_iff y).2 hy]; rfl
    rw [Category.comp_id] at h1
    have h2 := ht' χ
    rw [h1, charVal_one, AddMonoidAlgebra.one_def] at h2
    exact (QuotientAddGroup.eq_zero_iff χ).1 (AddMonoidAlgebra.single_left_injective one_ne_zero h2).symm
  · rintro rfl A _ g t ht
    rw [Category.comp_id]
    exact charVal_ext fun χ => (ht χ trivial).trans (charVal_one χ).symm
end GlobalTheory.CompanionTheory.Ar.TorusModel
