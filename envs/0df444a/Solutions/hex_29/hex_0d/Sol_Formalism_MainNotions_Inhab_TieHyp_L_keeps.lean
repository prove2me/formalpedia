-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.TieHyp.L_keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:37:45.643042+00:00
-- url     : https://prove2.me/submissions/f81e2ddd-f8b0-4999-8547-e5596c39a253

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.MainNotions.Inhab.TieHyp
variable {D : D7} {gatT : GatTies D} {L0 : SizeData₂ D} {kapI : KapI} {ep : ℕ → ℕ} (H : TieHyp gatT L0 kapI ep)
  (K : G.Consts) (Cr : ℝ) (Λ : LatIn D)
namespace Formalism.MainNotions.Inhab.TieHyp
theorem _root_.solution : (H.L K Cr Λ).sc = L0.sc ∧ (H.L K Cr Λ).aT = L0.aT ∧ (H.L K Cr Λ).bT = L0.bT ∧ (H.L K Cr Λ).etaSz = L0.etaSz ∧
    (H.L K Cr Λ).Sc = L0.Sc ∧ (H.L K Cr Λ).Cc = L0.Cc ∧ (H.L K Cr Λ).Ct = L0.Ct ∧ (H.L K Cr Λ).CGam = L0.CGam ∧
    (H.L K Cr Λ).de2 = L0.de2 ∧ (H.L K Cr Λ).j0 = L0.j0 ∧ (H.L K Cr Λ).E = L0.E ∧ (H.L K Cr Λ).NuLat = L0.NuLat ∧
    (H.L K Cr Λ).LaG = G.La K L0.sc ∧ (H.L K Cr Λ).lenMN = Λ.len ∧ (H.L K Cr Λ).F = Fval L0 ∧
    (H.Gx K Cr Λ).bs = bsA ∧ (H.Gx K Cr Λ).off = offW L0 ∧ (H.Gx K Cr Λ).kapI = kapI ∧
    (H.Gx K Cr Λ).ep = ep :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Formalism.MainNotions.Inhab.TieHyp
