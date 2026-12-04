-- Prove2me | Definitions.hex_b4.hex_75.Def_Formalism_LocalToGlobal_GlobalTheory_SmallShareWeightExists
-- name    : Formalism_LocalToGlobal_GlobalTheory_SmallShareWeightExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:48:01.594865+00:00
-- url     : https://prove2.me/theorems/b475698d-917b-5d3b-ba00-0efb1800e0bb
-- title:
--   Small Share Weight Exists
-- statement:
--   Definitions and structural lemmas for Small Share Weight Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/SmallShareWeightExists.lean

import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GlobalSchurBounds_LossesSmallShares
import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_d1.hex_76.Def_Formalism_SizeWindowBrackets_PrimeClassLossHypothesesSatisfiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Loss7
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.SmallOrderPrimeLosses Formalism.L2.GlobalTheoryTheory.Loss
def LossSettingFamily : Prop :=
  ∀ (D : D7) (L : SizeData₂ D) (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ) (P : Par),
    PtH X K Cr → LinkG_at X K C bo → ParTie P L K C bo Cr → 0 ≤ bo → 0 ≤ L.LaG → L.sc.p0 D.R.k ≤ L.sc.X' →
    D.host.TT.Nonempty → ChBadp_at X → ChW_at X K →
    PrimeClassLossHypotheses P (PsAt L) (sAt L K) (largeOrderResiduePrimes L) (SizeData₂.lifts D) (TTv D) (badAt X)
      (fun p => G.Sig X K (G.aL L) (G.bL L) p) (fun (_ : Unit) p => G.ioP X K (G.aL L) (G.bL L) p)
      (fun _ => ldAt X K C bo)
def ThickDensitySizeWindowsForAllFamilies : Prop :=
  ∀ (eps : ℝ) (Fm : FamP eps), ChosenTT Fm → ChosenBadp Fm → LinkG Fm → Lnk.LossesSmallShares Fm
def StLoss7W : Prop :=
  ∀ (eps : ℝ) (Fm : FamP eps), ChosenTT Fm → ChosenBadp Fm → ChosenW Fm → LinkG Fm → Lnk.LossF Fm 0
def SmallShareWeightExists : Prop :=
  ∀ (eps : ℝ) (Fm : FamP eps), LinkG Fm → ChosenW Fm
def StOld7 : Prop :=
  ∀ (eps : ℝ) (Fm : FamP eps) (C0 CH : ℝ), ChosenE Fm C0 CH → LinkG Fm → Fm.CoverAll → WeightVectorSmallSharesSeven Fm C0 CH
end Formalism.L2.GlobalTheoryTheory.Loss7
end


