-- Prove2me | solution 1 for SheetDecomposition.BBase.exists_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:40:35.280677+00:00
-- url     : https://prove2.me/submissions/49b8a232-5b0b-4a8a-94e1-6c77f214aac4

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_61.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec
import Theorems.hex_fe.hex_34.Thm_SheetDecomposition_BBase_genMap_germ
import Theorems.hex_91.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_RegAtRing_genMap_germ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.BBase
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace SheetDecomposition.BBase
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (q : Cpt ξ) (hq : q.1 ∈ U)
    (hg : genPt ξ ∈ U) {a : Ω} (ha : a ∈ regAt ξ q) :
    ∃ s t : Γ(X, U), t ∉ (hU.primeIdealOf ⟨q.1, hq⟩).asIdeal ∧ ev ξ U hg t * a = ev ξ U hg s := by
  obtain ⟨g, rfl⟩ := ha
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (U := U) ⟨q.1, hq⟩
  have := hU.isLocalization_stalk ⟨q.1, hq⟩
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (hU.primeIdealOf ⟨q.1, hq⟩).asIdeal.primeCompl
    (S := X.presheaf.stalk q.1) g
  refine ⟨r, s.1, s.2, ?_⟩
  rw [← genMap_germ q U hq hg, ← genMap_germ q U hq hg, ← map_mul, mul_comm]
  exact congrArg _ hrs
end SheetDecomposition.BBase
