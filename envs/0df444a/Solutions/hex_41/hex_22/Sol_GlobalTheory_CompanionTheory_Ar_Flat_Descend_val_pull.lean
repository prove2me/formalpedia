-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Descend.val_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:32.2731+00:00
-- url     : https://prove2.me/submissions/0539056f-a6a1-44d8-a693-dd910fd8e5a8

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
import Theorems.hex_d4.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_appLE_top_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Descend
theorem _root_.solution {X' : Scheme.{0}} {Ω' : Type} [Field Ω'] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {f : X' ⟶ X} {i : Ω →+* Ω'} (hD : Dominates ξ' ξ f i)
    (W : X.Opens) (W' : X'.Opens) (hle : W' ≤ f ⁻¹ᵁ W) (hne : genPt ξ ∈ W) (hne' : genPt ξ' ∈ W') (b : Γ(X, W)) :
    val ξ' W' hne' ((f.appLE W W' hle).hom b) = i (val ξ W hne b) := by
  have key : ∀ (g : Spec (CommRingCat.of Ω') ⟶ X) (_ : g = Spec.map (CommRingCat.ofHom i) ≫ ξ) (e),
      g.appLE W ⊤ e ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω')).hom =
        ξ.appLE W ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem ξ hne).ge ≫
          (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom ≫ CommRingCat.ofHom i := by
    intro g hg e
    subst hg
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom i)) ξ W ⊤ ⊤
      (Scheme.preimage_eq_top_of_closedPoint_mem ξ hne).ge le_top, Category.assoc, appLE_top_spec]
  have e2 : f.appLE W W' hle ≫ ξ'.appLE W' ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem ξ' hne').ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of Ω')).hom =
        ξ.appLE W ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem ξ hne).ge ≫
          (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom ≫ CommRingCat.ofHom i := by
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE]
    exact key _ hD _
  exact congrArg (fun φ => φ.hom b) e2
end GlobalTheory.CompanionTheory.Ar.Flat.Descend
