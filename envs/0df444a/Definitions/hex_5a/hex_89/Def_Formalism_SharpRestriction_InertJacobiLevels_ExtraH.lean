-- Prove2me | Definitions.hex_5a.hex_89.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraH
-- name    : Formalism_SharpRestriction_InertJacobiLevels_ExtraH
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:59:00.775337+00:00
-- url     : https://prove2.me/theorems/5a89ea2a-bfe0-431f-b1d0-5ab5aa0bf667
-- title:
--   Extra H
-- statement:
--   Definitions and structural lemmas for Extra H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraH.lean

import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.DV NumberField
def logOmV (D : D7) (dl : ℝ) : ℝ := Real.eulerMascheroniConstant + Real.log (Real.pi / D.host.v) - dl
def LaV (D : D7) (sc : Scale) : ℝ := Real.log (sc.a * D.host.rdE)
def LprimeV (D : D7) (sc : Scale) : ℝ :=
  Real.log (sc.b * D.host.rdE * ((D.host.g 0 : ℝ) * D.host.g 1) * D.R.nV)
def kerPlaceV (D : D7) (dl : ℝ) (u : D.what₂.Word) (j : ℕ) (τ : D.what₂.Tau) : ℝ :=
  (∑ i ∈ Finset.range (D.R.N (j - 1)), phF (nuRow D u j τ i)) -
    (∑ i ∈ Finset.range (D.R.N (j - 1)), nuRow D u j τ i) * logOmV D dl
def SZbKV (D : D7) (sc : Scale) (dl C : ℝ) (u : D.what₂.Word) (j : ℕ) : ℝ :=
  (∑ ρ : D.what₂.Tau, kerPlaceV D dl u j ρ) +
    C * (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * LaV D sc +
    C * (D.R.f : ℝ) * (D.R.m : ℝ) ^ 3 * (D.R.N D.R.m : ℝ) ^ 2 * sc.L
def InertJacobiLowerValue (D : D7) (sc : Scale) (C : ℝ) (j : ℕ) : ℝ :=
  (∑ ρ : D.what₂.Tau, logHook (D.R.sigW j).1 (aPlus D j ρ)) -
    C * (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * LprimeV D sc
def SZbPV (D : D7) (sc : Scale) (aT : D.host.TT → ℤ) (η Sc C : ℝ) (u : D.what₂.Word) : ℝ :=
  -(∑ t : D.host.TT, (aT t : ℝ) * Real.log ((D.mem u).A.T : ℝ)) +
    C * ((D.host.TT.card : ℝ) * sc.b' * (D.R.N D.R.m : ℝ) +
      (D.R.f : ℝ) * ((D.R.m : ℝ) * η + Sc) * (D.R.N D.R.m : ℝ) +
      (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2) * LaV D sc
def hVal (D : D7) (sc : Scale) (aT : D.host.TT → ℤ) (η Sc dl C : ℝ) (u : D.what₂.Word) : ℝ :=
  SZbPV D sc aT η Sc C u + (∑ j ∈ SizeData₂.lifts D, SZbKV D sc dl C u j) - ∑ j ∈ SizeData₂.lifts D, InertJacobiLowerValue D sc C j
end Formalism.MainNotions.Inhab
end


