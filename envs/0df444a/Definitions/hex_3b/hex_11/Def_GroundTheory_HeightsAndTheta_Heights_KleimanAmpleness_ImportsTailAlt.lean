-- Prove2me | Definitions.hex_3b.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailAlt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailAlt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:40:16.483549+00:00
-- url     : https://prove2.me/theorems/3b11782e-36a7-56ff-8ab5-196a5d89b72a
-- title:
--   Imports Tail Alt
-- statement:
--   Definitions and structural lemmas for Imports Tail Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsTailAlt.lean

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Theorems.hex_aa.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_hyps_1535cfabfd3d
import Theorems.hex_cd.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiProjPrime_bot_dfd17cf75014

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime intNum)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
def SegreLiftIntNum.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (W : Ideal (MRing ι F)), IsMultiProjPrime W → ∀ β : K → ℤ,
      intNum F (segreLift ι F W) ![IndefiniteRowSideFullHecke.Kleiman2.pullDeg β] = intNum F W ![β]
theorem SegreLiftIntNum.hyps : IsMultiProjPrime (⊥ : Ideal (MRing (fun _ : Unit => Fin 2) ℚ)) :=
  NumbersDVR.isMultiProjPrime_bot
example (h : SegreLiftIntNum.Statement) := h ℚ Unit (fun _ => Fin 2) ⊥ SegreLiftIntNum.hyps 1
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


