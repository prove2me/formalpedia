-- Prove2me | Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:14:28.201055+00:00
-- url     : https://prove2.me/theorems/101d2285-2f7b-5899-a356-7b77b325ba4e
-- title:
--   Ga Is HTForm Over
-- statement:
--   Definitions and structural lemmas for Ga Is HTForm Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GaIsHTFormOver.lean

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HtLatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
def triv (R : Type) [CommRing R] [IsDomain R] : BT.QFGroup R Unit where
  G := 𝟙_ _
  flat := inferInstanceAs (Flat (𝟙 _))
  quasiFinite := inferInstanceAs (LocallyQuasiFinite (𝟙 _))
  separated := inferInstanceAs (IsSeparated (𝟙 _))
  quasiCompact := inferInstanceAs (QuasiCompact (𝟙 _))
  finPres := inferInstanceAs (LocallyOfFinitePresentation (𝟙 _))
  pt := 1
  pt_inj _ _ _ _ _ := rfl
  pt_onto g hg := by
    refine ⟨(), IsLocalRing.closedPoint (FractionRing R), ?_⟩
    have h : ((1 : Unit →* (BT.genPt R ⟶ 𝟙_ (Over (Spec (CommRingCat.of R))))) ()).left = (BT.genPt R).hom := by
      have := Over.w ((1 : Unit →* (BT.genPt R ⟶ 𝟙_ (Over (Spec (CommRingCat.of R))))) ())
      simpa using this
    rw [h]
    apply PrimeSpectrum.ext
    refine Eq.trans ?_ (show g.asIdeal = ⊥ from hg).symm
    change Ideal.comap (algebraMap R (FractionRing R)) (IsLocalRing.maximalIdeal (FractionRing R)) = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ (IsFractionRing.injective R _)]
  gen_reduced := by
    have : IsIso (𝟙_ (Over (Spec (CommRingCat.of R)))).hom := inferInstanceAs (IsIso (𝟙 _))
    have : IsReduced (BT.genPt R).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of (FractionRing R))))
    exact isReduced_of_isOpenImmersion (pullback.snd _ (BT.genPt R).hom)
end GlobalTheory.CompanionTheory.Ar.HtLatModel


