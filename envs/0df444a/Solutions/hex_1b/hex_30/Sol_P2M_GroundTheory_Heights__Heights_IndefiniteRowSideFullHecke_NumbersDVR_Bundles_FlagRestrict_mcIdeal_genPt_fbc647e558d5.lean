-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_mcIdeal_genPt_fbc647e558d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:37:57.210595+00:00
-- url     : https://prove2.me/submissions/c2db1959-13e6-40eb-be15-fbc86e5de250

import Mathlib
import Definitions.hex_72.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsLocFrac
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {F : Type*} [Field F] (Q : Ideal (MRingOver F ι)) [Q.IsPrime]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (hQ : IsMultiHomogIdeal Q) : mcIdeal F (genPt F Q) = Q := by
  apply le_antisymm
  · intro H hH
    rw [← aeval_genPt_eq_zero_iff]
    have h : (MvPolynomial.eval (fun _ : K => (1 : FractionRing (MRingOver F ι ⧸ Q)))).comp
        (mcMap F (genPt F Q)).toRingHom = (aeval (genPt F Q)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun p => ?_
      · simp [mcMap]
      · simp [mcMap]
    have h2 := congrArg (fun φ => φ H) h
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
    rw [← h2]
    change MvPolynomial.eval _ (mcMap F (genPt F Q) H) = 0
    rw [show mcMap F (genPt F Q) H = 0 from hH, map_zero]
  · obtain ⟨S, hS, rfl⟩ := hQ
    rw [Ideal.span_le]
    intro g hg
    obtain ⟨a, ha⟩ := hS g hg
    exact (mem_mcIdeal_iff _ ha).2 ((aeval_genPt_eq_zero_iff _ g).2 (Ideal.subset_span hg))
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
