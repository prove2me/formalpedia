-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting.selmerMatrixAuxiliaryPrimes_of_selMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:52:07.695956+00:00
-- url     : https://prove2.me/submissions/2c793172-13c7-4fc5-a0e6-953995bd9c7b

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_ad.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTameInertiaElementAtTwistPrime
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ResidualLatticeSetting_setting_of_auxiliaryPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} (bkP : BKPh X)
namespace GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
theorem _root_.solution (h : SelMatrix bkP) : SelmerMatrixChosenPrimes bkP := by
  unfold SelmerMatrixChosenPrimes
  intro i s hG M hM A ι _ P d Q haux hQ
  unfold GalHyp at hG
  obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := hG
  have hT : TripleHyp bkP i s := by
    unfold TripleHyp
    exact ⟨h1, h2, h3, h4, h6, by omega⟩
  exact h i s hT M ι P Q d (setting_of_auxiliaryPrimes X i M hM A P d Q haux hQ)
end GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
