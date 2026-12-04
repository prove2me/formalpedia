-- Prove2me | Definitions.hex_20.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsFinalS
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsFinalS
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:57:04.461599+00:00
-- url     : https://prove2.me/theorems/201b416f-a16e-5f03-94e1-9bb4f2a2d72a
-- title:
--   Loops Final S
-- statement:
--   Definitions and structural lemmas for Loops Final S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LoopsFinalS.lean

import Mathlib
import Definitions.hex_94.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopEvaluationThresholdZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9a.hex_df.Thm_Formalism_L2_SG_LeadingMinorsNonvanishing_atSomeAll_holds
import Theorems.hex_81.hex_76.Thm_Formalism_L2_SG_Pf_FibreCounting_AmpFibreConst_holds
import Theorems.hex_d0.hex_8f.Thm_Formalism_L2_SG_Pf_FibreCounting_FibreCount_holds
import Theorems.hex_37.hex_d4.Thm_Formalism_L2_SG_Pf_KernelOfEmbedding_pvalForm_holds
import Theorems.hex_68.hex_9b.Thm_Formalism_L2_SG_Pf_WittFlags_LatIso_holds
import Theorems.hex_50.hex_06.Thm_Formalism_L2_SG_Pf_WittFlags_RowRepsIso_holds
import Theorems.hex_45.hex_86.Thm_Formalism_L2_SG_Pf_WittFlags_WRowPin_holds
import Theorems.hex_7b.hex_f2.Thm_Formalism_L2_SG_Pf_WittFlags_WittExists_holds
import Theorems.hex_59.hex_b8.Thm_Formalism_L2_SG_Pf_autFin_of
import Theorems.hex_0b.hex_b1.Thm_Formalism_L2_SG_Pf_dimTie
import Theorems.hex_83.hex_b7.Thm_Formalism_L2_SG_Pf_pairTiesAll_holds
import Theorems.hex_3d.hex_1f.Thm_Formalism_L2_SG_TermTieOf_identityCell_vanishes
import Theorems.hex_7d.hex_55.Thm_Formalism_MainNotions_BridgeLemma_tie_Tu_pos
import Theorems.hex_a6.hex_cb.Thm_automorphism_lattice_finite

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf Formalism.L2.SG.LoopsCut
  Formalism.L2.SG.LoopsFinal Formalism.L2.SG.LoopsEv Formalism.FourierDecayAlt
namespace Formalism.L2.SG.LoopsTies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section ThrS
end ThrS
section Point
variable {D : D7} (X : HidaSetting D) (Y : Full X) (hF : FinX Y) (hI : SIso D.s (sOf hF)) (hCT : ConcTie X Y)
def wOf : WittDat X := Classical.choice (Formalism.L2.SG.Pf.WittFlags.WittExists_holds D X)
theorem hOf : TieHyp (wOf X) hI :=
  { lat := Formalism.L2.SG.Pf.WittFlags.LatIso_holds D
    idG := fun u u' => identityCell_vanishes u u'
    atSome := fun u u' => Formalism.L2.SG.LeadingMinorsNonvanishing.atSomeAll_holds _ _ Y u u'
    autFin := fun u => Formalism.L2.SG.Pf.autFin_of (automorphism_lattice_finite D) (D.sp.Y_sig 0)
      (Formalism.MainNotions.BridgeLemma.tie_Tu_pos D u)
      (Formalism.L2.SG.Pf.WittFlags.RowRepsIso_holds D ((wOf X).δ u) ((wOf X).isom u) (X.Fu u) (Y.what₂ u) (Y.rowsOK u))
    dim := fun u => Formalism.L2.SG.Pf.dimTie X u
    pairs := Formalism.L2.SG.Pf.pairTiesAll_holds _ _ Y hF (wOf X) hI }
def aOf : AmpDat X := Classical.choose (Formalism.L2.SG.Pf.KernelOfEmbedding.pvalForm_holds (wOf X) hI hCT.2.2.2.2.1)
theorem hvOf : PvalForm (wOf X) hI (aOf X Y hF hI hCT) :=
  Classical.choose_spec (Formalism.L2.SG.Pf.KernelOfEmbedding.pvalForm_holds (wOf X) hI hCT.2.2.2.2.1)
def atOf : TermTie D := termTieOf (wOf X) hI (hOf X Y hF hI) (aOf X Y hF hI hCT) (hvOf X Y hF hI hCT)
def ccOf : ConcAt0 D (atOf X Y hF hI hCT) :=
  ⟨X, Y, hF, hI,
    jtPin_of (wOf X) hI (hOf X Y hF hI) (aOf X Y hF hI hCT) (hvOf X Y hF hI hCT) (Formalism.L2.SG.Pf.FibreCounting.AmpFibreConst_holds Y),
    Formalism.L2.SG.Pf.WittFlags.WRowPin_holds hF hI (wOf X) (hOf X Y hF hI) (aOf X Y hF hI hCT) (hvOf X Y hF hI hCT),
    Formalism.L2.SG.Pf.FibreCounting.FibreCount_holds Y⟩
end Point
section PointW
variable {D : D7} (X : HidaSetting D) (Y : Full X) (hF : FinX Y) (hI : SIso D.s (sOf hF))
  (hWD : Formalism.L2.SG.WuDecay.WuDecay X)
def aOfW : AmpDat X := Classical.choose (Formalism.L2.SG.Pf.KernelOfEmbedding.pvalForm_holds (wOf X) hI hWD)
theorem hvOfW : PvalForm (wOf X) hI (aOfW X Y hF hI hWD) :=
  Classical.choose_spec (Formalism.L2.SG.Pf.KernelOfEmbedding.pvalForm_holds (wOf X) hI hWD)
def atOfW : TermTie D := termTieOf (wOf X) hI (hOf X Y hF hI) (aOfW X Y hF hI hWD) (hvOfW X Y hF hI hWD)
def ccOfW : ConcAt0 D (atOfW X Y hF hI hWD) :=
  ⟨X, Y, hF, hI,
    jtPin_of (wOf X) hI (hOf X Y hF hI) (aOfW X Y hF hI hWD) (hvOfW X Y hF hI hWD)
      (Formalism.L2.SG.Pf.FibreCounting.AmpFibreConst_holds Y),
    Formalism.L2.SG.Pf.WittFlags.WRowPin_holds hF hI (wOf X) (hOf X Y hF hI) (aOfW X Y hF hI hWD) (hvOfW X Y hF hI hWD),
    Formalism.L2.SG.Pf.FibreCounting.FibreCount_holds Y⟩
end PointW
end Formalism.L2.SG.LoopsTies


