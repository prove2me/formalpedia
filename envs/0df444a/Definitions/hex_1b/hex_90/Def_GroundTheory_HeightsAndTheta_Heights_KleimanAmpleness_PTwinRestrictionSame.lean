-- Prove2me | Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:34:28.777142+00:00
-- url     : https://prove2.me/theorems/1b90b8ae-69a7-4cfd-a20e-0a060a93299f
-- title:
--   PTwin Restriction Same
-- statement:
--   Definitions and structural lemmas for PTwin Restriction Same, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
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
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage ResField)
section Transport
variable {S : Type*} [CommRing S] {L L' : Type*} [Field L] [Field L'] [Algebra S L] [Algebra S L']
theorem chartRingOver_comp {K : Type} {ι : K → Type} (φ : L ≃ₐ[S] L') (v : (Σ k, ι k) → L) (c : ∀ k, ι k) :
    chartRingOver S (fun q => φ (v q)) c = (chartRingOver S v c).map (φ : L →ₐ[S] L') := by
  unfold chartRingOver
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  congr 1
  ext u
  simp [map_div₀]
noncomputable def chartEquiv {K : Type} {ι : K → Type} (φ : L ≃ₐ[S] L') (v : (Σ k, ι k) → L) (c : ∀ k, ι k) :
    chartRingOver S v c ≃ₐ[S] chartRingOver S (fun q => φ (v q)) c :=
  (φ.subalgebraMap (chartRingOver S v c)).trans (Subalgebra.equivOfEq _ _ (chartRingOver_comp φ v c).symm)
end Transport
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


