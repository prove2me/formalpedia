-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems.TwGoodAt.goodTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:47:29.301701+00:00
-- url     : https://prove2.me/submissions/ed622a30-176d-4383-9995-7e44edd62ea6

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems
variable (D : D7)
variable {D}
namespace GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems
namespace TwGoodAt
theorem _root_.solution {c : NChoice D} {xd : ThData D} {N0 : D.ntw.Tw → ℕ} (h : TwGoodAt c xd N0)
    {w : D.what₂.places.Pl} (hw : Twisted D w) :
    ∃ S, IntegralHeckeForms.GoodTw D.nexp (BlochKatoReduction.bk0 D) (expDat xd) N0 (c.twI w) (((D.ntw.l (c.twI w) : ℝ) ^ 2)⁻¹) S ∅
      (c.Q w) (c.k' w) (BlochKatoReduction.Gen.psiAt (c.sd w) (c.psi' w)) := by
  obtain ⟨-, -, -, -, S, -, hS⟩ := h.1.2.1 w hw
  have := hS 1 isCoprime_one_left
  rw [zpow_one] at this
  exact ⟨S, this⟩
end TwGoodAt
end GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems
