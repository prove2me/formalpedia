-- Prove2me | solution 1 for Formalism.L2.SG.TermTieOf.ex_rep_iff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:18:06.684841+00:00
-- url     : https://prove2.me/submissions/fe5d5611-c64e-4cc9-99da-e137a34f8142

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (W : WittDat X) (Y : Formalism.L2.SG.Full.Full X)
namespace Formalism.L2.SG.TermTieOf
theorem _root_.solution {u' : D.what₂.Word} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hrow : TermDef.EqIff Λ (lf D F0) (TermDef.PD D Λ (lf D F0) u'))
    (c : TermDef.TermQ Λ (lf D F0) (TermDef.PD D Λ (lf D F0) u')) (x : TermDef.Carrier (TermDef.PD D Λ (lf D F0) u'))
    (hx : TermDef.mk _ _ _ x = c) (Q : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E) → Prop)
    (hQ : ∀ x y : TermDef.Carrier (TermDef.PD D Λ (lf D F0) u'),
      TermDef.Rel Λ (lf D F0) (TermDef.PD D Λ (lf D F0) u') x y → (Q x.1 ↔ Q y.1)) :
    (∃ F', TermDef.Rep Λ (lf D F0) (TermDef.PD D Λ (lf D F0) u') c F' ∧ Q F') ↔ Q x.1 := by
  constructor
  · rintro ⟨F', ⟨h, hm⟩, hF'⟩
    have hr := (hrow ⟨F', h⟩ x).1 (hm.trans hx.symm)
    exact (hQ ⟨F', h⟩ x hr).1 hF'
  · intro hq
    exact ⟨x.1, Exists.intro x.2 hx, hq⟩
end Formalism.L2.SG.TermTieOf
