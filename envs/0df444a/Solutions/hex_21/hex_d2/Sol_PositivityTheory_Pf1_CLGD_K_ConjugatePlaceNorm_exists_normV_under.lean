-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm.exists_normV_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:04:59.030038+00:00
-- url     : https://prove2.me/submissions/d01efde3-faeb-4896-9100-d150c1f1478b

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_67.hex_84.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdIff
import Definitions.hex_92.hex_a7.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ThetaTwPf
import Definitions.hex_d5.hex_bc.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_94.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_ConjugatePlaceNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
namespace PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
theorem _root_.solution {E M : Type} [Field E] [NumberField E] [Field M] [NumberField M] [Algebra E M]
    (w : HeightOneSpectrum (𝓞 M)) : ∃ f : ℕ, normV w = normV (w.under (𝓞 E)) ^ f := by
  classical
  have hcomap : (w.under (𝓞 E)).asIdeal = w.asIdeal.comap (algebraMap (𝓞 E) (𝓞 M)) := rfl
  have := (w.under (𝓞 E)).isMaximal
  have := w.isMaximal
  let _ := Ideal.Quotient.field (w.under (𝓞 E)).asIdeal
  let _ := Ideal.Quotient.field w.asIdeal
  have : Finite (𝓞 E ⧸ (w.under (𝓞 E)).asIdeal) :=
    (w.under (𝓞 E)).asIdeal.finiteQuotientOfFreeOfNeBot (w.under (𝓞 E)).ne_bot
  have : Finite (𝓞 M ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  let _ := Fintype.ofFinite (𝓞 E ⧸ (w.under (𝓞 E)).asIdeal)
  let _ := Fintype.ofFinite (𝓞 M ⧸ w.asIdeal)
  let _ : Algebra (𝓞 E ⧸ (w.under (𝓞 E)).asIdeal) (𝓞 M ⧸ w.asIdeal) :=
    (Ideal.quotientMap w.asIdeal (algebraMap (𝓞 E) (𝓞 M)) hcomap.le).toAlgebra
  refine ⟨Module.finrank (𝓞 E ⧸ (w.under (𝓞 E)).asIdeal) (𝓞 M ⧸ w.asIdeal), ?_⟩
  rw [normV, normV, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank
end PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
