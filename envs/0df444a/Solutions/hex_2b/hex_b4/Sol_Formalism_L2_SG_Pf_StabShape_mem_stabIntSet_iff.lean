-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabShape.mem_stabIntSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:22:14.842107+00:00
-- url     : https://prove2.me/submissions/91dd9c0b-c59a-4df0-8dbc-170b8a6b0861

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Theorems.hex_0e.hex_81.Thm_Formalism_L2_SG_Pf_StabShape_move
import Theorems.hex_cb.hex_4c.Thm_Formalism_L2_SG_Pf_StabShape_uniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Formalism.L2.SG.PairVal Formalism.L2.SG.CntLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
variable (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.StabShape
theorem _root_.solution (hA : ∀ p, Agree δ M p) (w : Formalism.MainNotions.S.Point D.host.E (D.R.rS + 1)) (a : GLR D) :
    a ∈ stabIntSet D u u' δ M w ↔ IsLoUni (a : MatR D) ∧ ∃ b : MatR D, IsUpUni b ∧
      (a : MatR D) * ptMat w * b = ptMat w ∧
      ∀ p, Formalism.MainNotions.S.TieN.IntLow (M p) (lOf δ M p a b) ∧ Formalism.MainNotions.S.TieN.IntUp (M p) (ρOf δ M p a b) := by
  constructor
  · rintro ⟨ha, b, hb, hW, hp⟩
    refine ⟨ha, b, hb, hW, fun p => ?_⟩
    obtain ⟨l, ρ, hl, hρ, hZ⟩ := hp p
    obtain ⟨e1, e2⟩ := uniq δ M u u' (hA p) a b ha hb l ρ (fun i => hl.1 i) (fun i => hρ.1 i) hZ
    rw [← e1, ← e2]
    exact ⟨hl, hρ⟩
  · rintro ⟨ha, b, hb, hW, hp⟩
    exact ⟨ha, b, hb, hW, fun p => ⟨_, _, (hp p).1, (hp p).2, move δ M u u' (hA p) a b ha hb⟩⟩
end Formalism.L2.SG.Pf.StabShape
