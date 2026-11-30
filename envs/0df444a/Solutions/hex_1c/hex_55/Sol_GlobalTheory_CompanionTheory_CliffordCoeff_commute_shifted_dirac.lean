-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CliffordCoeff.commute_shifted_dirac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:04:49.71971+00:00
-- url     : https://prove2.me/submissions/af8695c9-dd6f-484b-b231-f71ae52f963b

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
import Theorems.hex_f6.hex_ac.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_ad_d
import Theorems.hex_d1.hex_4d.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_ad_c
import Theorems.hex_bf.hex_b6.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_ad_triple
import Theorems.hex_b3.hex_48.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_ad_first
import Theorems.hex_8a.hex_a4.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_ad_L_first

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CliffordCoeff
namespace GlobalTheory.CompanionTheory.CliffordCoeff
theorem _root_.solution : ∀ (n : ℕ) (R : Type) [Ring R] (τ : Fin n → Fin n → Prop) [DecidableRel τ] (c d L : Fin n → Fin n → R) (p q : Fin n),
    (∀ a b a' b', c a b * c a' b' + c a' b' * c a b = 0) →
    (∀ a b a' b', d a b * d a' b' + d a' b' * d a b = 0) →
    (∀ a b a' b', c a b * d a' b' + d a' b' * c a b = if a = a' ∧ b = b' ∧ τ a b then 1 else 0) →
    (∀ a b, ¬τ a b → c a b = 0) → (∀ a b, ¬τ a b → d a b = 0) →
    (∀ b, τ p b ↔ τ q b) → (∀ a, τ a p ↔ τ a q) →
    (∀ a b a' b', Commute (L a b) (c a' b')) → (∀ a b a' b', Commute (L a b) (d a' b')) →
    (∀ a b, L p q * L a b - L a b * L p q = (if q = a then L p b else 0) - (if b = p then L a q else 0)) →
    Commute (L p q + (∑ r, d p r * c q r - ∑ r, d r q * c r p))
      ((∑ a, ∑ b, L a b * c a b) + ∑ a, ∑ b, ∑ e, d a e * c b e * c a b) := by
  intro n R _ τ _ c d L p q hc hd hcd hcτ hdτ h1 h2 hLc hLd hLL
  have hAd := ad_d (p := p) (q := q) (c := c) hd hcd hdτ h1 h2
  have hAc := ad_c (p := p) (q := q) (d := d) hc hcd hcτ h1 h2
  have hAL : ∀ a b, (∑ r, d p r * c q r - ∑ r, d r q * c r p) * L a b
      = L a b * (∑ r, d p r * c q r - ∑ r, d r q * c r p) := by
    intro a b
    have : Commute (∑ r, d p r * c q r - ∑ r, d r q * c r p) (L a b) :=
      Commute.sub_left
        (Commute.sum_left _ _ _ fun r _ => ((hLd a b p r).symm).mul_left (hLc a b q r).symm)
        (Commute.sum_left _ _ _ fun r _ => ((hLd a b r q).symm).mul_left (hLc a b r p).symm)
    exact this.eq
  have hB1 := ad_first (L := L) (p := p) (q := q) (c := c) _ hAL hAc
  have hB2 := ad_L_first (L := L) (p := p) (q := q) (c := c) hLc hLL
  have hQ1 := ad_triple (p := p) (q := q) (c := c) (d := d) _ hAd hAc
  have hQ2 : Commute (L p q) (∑ a, ∑ b, ∑ e, d a e * c b e * c a b) :=
    Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
      Commute.sum_right _ _ _ fun e _ =>
        ((hLd p q a e).mul_right (hLc p q b e)).mul_right (hLc p q a b)
  generalize (∑ r, d p r * c q r - ∑ r, d r q * c r p) = A at *
  generalize (∑ a, ∑ b, ∑ e, d a e * c b e * c a b) = Q at *
  generalize (∑ a, ∑ b, L a b * c a b) = B at *
  have key : (L p q + A) * (B + Q) - (B + Q) * (L p q + A)
      = (L p q * B - B * L p q) + (A * B - B * A) + (L p q * Q - Q * L p q) + (A * Q - Q * A) := by
    noncomm_ring
  have hQ2' : L p q * Q - Q * L p q = 0 := sub_eq_zero.2 hQ2.eq
  rw [hB1, hB2, hQ1, hQ2'] at key
  refine sub_eq_zero.1 ?_
  rw [key]
  abel
end GlobalTheory.CompanionTheory.CliffordCoeff
