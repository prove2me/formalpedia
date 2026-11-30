-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LineGen.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:38:10.43882+00:00
-- url     : https://prove2.me/submissions/6b9d9a37-1324-4ac7-b94f-63fd819e72a7

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Definitions.hex_36.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGlobalGenerators
import Theorems.hex_6f.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_exists_basic
import Theorems.hex_48.hex_e8.Thm_GlobalTheory_T_piece_localization_at_element


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineGen
open GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LineGen
theorem _root_.solution (hg : IsCptGen ξ) {U : X.Opens} {R : Subring Ω} (hP : IsPiece ξ U R) {Λ : Lat ξ Ω}
    (hΛ : Λ.IsVB 1 ⊤) :
    ∃ t : Finset (Ω × Ω), (∀ a ∈ t, a.1 ∈ R ∧ a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ U → unitAt ξ q a.1 →
        Λ q = Submodule.span (regAt ξ q) {a.2}) ∧
      ∀ q : Cpt ξ, q.1 ∈ U → ∃ a ∈ t, unitAt ξ q a.1 := by
  classical
  have key : ∀ z : X, z ∈ U → ∃ (a : Ω × Ω) (W : X.Opens), z ∈ W ∧
      (a.1 ∈ R ∧ a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ U → unitAt ξ q a.1 →
        Λ q = Submodule.span (regAt ξ q) {a.2}) ∧ ∀ q : Cpt ξ, q.1 ∈ W → unitAt ξ q a.1 := by
    intro z hz
    let p : Cpt ξ := ⟨z, hP.spec z hz⟩
    obtain ⟨V, hpV, b, -, hfr⟩ := hΛ p trivial
    obtain ⟨g, hgR, hg0, hpu, hgV⟩ := exists_basic hg hP p hz V hpV
    obtain ⟨U', -, hm⟩ := GlobalTheory.T.piece_localization_at_element X Ω ξ U R g hg hP hgR hg0
    refine ⟨(g, b 0), U', (hm p).2 ⟨hz, hpu⟩, ⟨hgR, hg0, (hfr p trivial hpV).1.ne_zero 0, fun q hq hu => ?_⟩,
      fun q hq => ((hm q).1 hq).2⟩
    have := (hfr q trivial (hgV q hq hu)).2
    rw [this, Set.range_unique]
    rfl
  choose! a W hzW ha hW using key
  obtain ⟨T, hTU, hcov⟩ := hP.affine.isCompact.elim_nhds_subcover (fun z => (W z : Set X))
    (fun z hz => (W z).isOpen.mem_nhds (hzW z hz))
  refine ⟨T.image a, fun y hy => ?_, fun q hq => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact ha z (hTU z hz)
  · obtain ⟨z, hz, hqz⟩ := Set.mem_iUnion₂.1 (hcov hq)
    exact ⟨a z, Finset.mem_image_of_mem a hz, hW z (hTU z hz) q hqz⟩
end GlobalTheory.CompanionTheory.Ar.LineGen
