-- Prove2me | Definitions.hex_a6.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:33:07.189892+00:00
-- url     : https://prove2.me/theorems/a6084115-c3e8-49d2-a0b7-07e7805f49dd
-- title:
--   From HCB
-- statement:
--   Definitions and structural lemmas for From HCB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCB.lean

import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
section Alg
variable {k : ℕ}
end Alg
section Tau
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma fh_unitary (π : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H))
    (hU : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k)) π) (g : KG (fun _ : Fin k => true)) :
    π (toMK g) ∈ unitary (H →L[ℂ] H) := by
  have hmem : toMK g ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k) := g.1.2
  have hiso := hU.2.1 _ hmem
  have hmul : ∀ a b : KG (fun _ : Fin k => true), π (toMK (a * b)) = π (toMK a) * π (toMK b) :=
    fun a b => hU.1.2 _ a.1.2 _ b.1.2
  have hone : π (toMK (1 : KG (fun _ : Fin k => true))) = 1 := hU.1.1
  have hTR : π (toMK g) * π (toMK g⁻¹) = 1 := by rw [← hmul, mul_inv_cancel, hone]
  have h1 : star (π (toMK g)) * π (toMK g) = 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp hiso
  have hstar : star (π (toMK g)) = π (toMK g⁻¹) := by
    calc star (π (toMK g)) = star (π (toMK g)) * (π (toMK g) * π (toMK g⁻¹)) := by rw [hTR, mul_one]
      _ = π (toMK g⁻¹) := by rw [← mul_assoc, h1, one_mul]
  exact Unitary.mem_iff.mpr ⟨h1, by rw [hstar, hTR]⟩
def fhTau (π : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H))
    (hU : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k)) π) :
    KG (fun _ : Fin k => true) →* unitary (H →L[ℂ] H) where
  toFun g := ⟨π (toMK g), fh_unitary π hU g⟩
  map_one' := Subtype.ext hU.1.1
  map_mul' a b := Subtype.ext (hU.1.2 _ (a : UJ (fun _ : Fin k => true)).2 _ (b : UJ (fun _ : Fin k => true)).2)
end Tau
section Der
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : KG (fun _ : Fin k => true) →* unitary (H →L[ℂ] H))
  (dτ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (H →L[ℂ] H))
  (hder : ∀ X, inK (fun _ : Fin k => true) X → ∀ γ : ℝ → KG (fun _ : Fin k => true),
    (∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) →
      HasDerivAt (fun t => ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) (dτ X) 0)
  (σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H))
  (hσ : ∀ g : KG (fun _ : Fin k => true), σ (toMK g) = ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
end Der
end ReciprocityTheory.ChartRestriction.DS.HW


