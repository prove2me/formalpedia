-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.star_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:41:32.585315+00:00
-- url     : https://prove2.me/submissions/52a81c09-3f07-4f19-9ae4-58a0ef2a9bc1

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_76.hex_cd.Thm_GlobalTheory_HatNF_Den_star_prod
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_7f.hex_5a.Thm_Formalism_FourierDecayAlt_P_RuleGD_fns_Drb
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cb
import Theorems.hex_98.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__b_202003117e66


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution (hs : IsStarLevel L) (hc : ∀ l, star (L.c l) = L.cb l) : star L.D = L.Db := by
  have hs' : star L.ζ = L.ζb ∧ star L.nab = L.nabs ∧ star L.TT = L.TT := hs
  have hDr : star L.Dr = L.Drb := star_prod L.c L.cb hc (fun i j => Formalism.FourierDecayAlt.P.RuleGD.fc L (m_cb L i) (m_cb L j))
  show star (L.Dr * L.ζ) = L.Drb * L.ζb
  rw [star_mul, hs'.1, hDr]
  exact Formalism.FourierDecayAlt.P.RuleGD.fns_Drb L (m_ζb L)
end GlobalTheory.HatNF.Den
