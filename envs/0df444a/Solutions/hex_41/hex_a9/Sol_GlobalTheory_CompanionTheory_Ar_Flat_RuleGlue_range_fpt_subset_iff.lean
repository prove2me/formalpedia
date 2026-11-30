-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue.range_fpt_subset_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:40:42.061084+00:00
-- url     : https://prove2.me/submissions/bd942f64-e83a-4a61-bedc-4dd907648463

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_6d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectorsStatement
import Definitions.hex_82.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameBorelChangeVectorsStatement
import Definitions.hex_3f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatModelTorusRingStatement
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLineIdempotentSections
import Theorems.hex_11.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_spMap_apply_eq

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
theorem _root_.solution {S : Type} [CommRing S] [Algebra c.F S] (z : Formalism.L2.Pj.FrPt Xo c S) {F : Type} [Field F]
    (ψ : S →+* F) (U : Set (Xo.XF c)) :
    Set.range (fpt z ψ) ⊆ U ↔ (frPtF z) (show Sp S from kerPt ψ) ∈ U := by
  have key : ∀ t : Sp F, (fpt z ψ) t = (frPtF z) (show Sp S from kerPt ψ) := fun t => by
    rw [fpt, Scheme.Hom.comp_apply]
    exact congrArg (frPtF z) (spMap_apply_eq ψ t)
  constructor
  · intro h
    obtain ⟨t⟩ : Nonempty (Sp F) := ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum F)⟩
    rw [← key t]
    exact h ⟨t, rfl⟩
  · rintro h _ ⟨t, rfl⟩
    rw [key t]
    exact h
end GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
