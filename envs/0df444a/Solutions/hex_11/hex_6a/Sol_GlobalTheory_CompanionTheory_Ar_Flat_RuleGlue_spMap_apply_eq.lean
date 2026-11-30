-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue.spMap_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:27:33.675165+00:00
-- url     : https://prove2.me/submissions/110bea81-68f2-4fd9-a291-4ac75d6dc900

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_6d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectorsStatement
import Definitions.hex_82.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameBorelChangeVectorsStatement
import Definitions.hex_3f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatModelTorusRingStatement
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLineIdempotentSections
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
theorem _root_.solution {R F : Type} [CommRing R] [Field F] (ψ : R →+* F) (t : Sp F) :
    (show PrimeSpectrum R from (spMap ψ) t) = kerPt ψ := by
  have ht : (show PrimeSpectrum F from t).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  apply PrimeSpectrum.ext
  show Ideal.comap ψ (show PrimeSpectrum F from t).asIdeal = RingHom.ker ψ
  rw [ht]
  rfl
end GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
