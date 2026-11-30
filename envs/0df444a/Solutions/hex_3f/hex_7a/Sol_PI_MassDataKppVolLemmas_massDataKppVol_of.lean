-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.massDataKppVol_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:21.620483+00:00
-- url     : https://prove2.me/submissions/d49679b7-f2b6-4cba-94a6-7bfa1b2fa892

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Theorems.hex_ae.hex_da.Thm_P2M_PI_MassDataKppVolLemmas_Steps_bOf__Kpp_f0d6ceca3f67
import Theorems.hex_39.hex_62.Thm_PI_MassDataKppVolLemmas_Steps_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped ENNReal
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (h1 : GlobIdxAll) (h2 : LocIdxAll) (h3 : LocPosAll) (h4 : IdxProdAll) :
    ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
      (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : LocIn (TypX X))
      (A : AnIn), KppVolAt X hb hK FdN FdN' u u' X0 L A := by
  intro D X hb hK FdN FdN' u u' X0 L A hyp
  rw [Steps_bOf_μKpp X hb hK FdN FdN' u u' X0 L A]
  exact Steps_main X hb (h1 X hb hK hyp.1 hyp.2.1) (h2 X hb hK hyp.1 hyp.2.1)
    (h3 X hb hK hyp.1 hyp.2.1) (h4 X hb hK hyp.1 hyp.2.1)
end PI.MassDataKppVolLemmas
