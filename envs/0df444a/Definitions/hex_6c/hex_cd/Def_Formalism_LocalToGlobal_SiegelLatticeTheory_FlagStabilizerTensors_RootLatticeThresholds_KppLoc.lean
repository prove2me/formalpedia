-- Prove2me | Definitions.hex_6c.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLoc
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLoc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:13:47.02635+00:00
-- url     : https://prove2.me/theorems/6ccd0343-e027-586c-9efc-40f78a3e61f5
-- title:
--   Kpp Loc
-- statement:
--   Definitions and structural lemmas for Kpp Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppLoc.lean

import Mathlib
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Definitions.hex_5b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx
import Definitions.hex_5d.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRhoX
import Theorems.hex_be.hex_07.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_bwd
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.KppLoc
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.KppFrameW Formalism.L2.SG.Pf.KppIdx
section Gen
variable {I : AutInst} {w : HeightOneSpectrum (𝓞 I.E)} {g : ℕ}
variable {p : ℕ} {r : ℕ}
end Gen
variable {D : D7} (X : HidaSetting D)
theorem hrD (D : D7) : D.R.r = D.R.k + 2 * D.R.rS + 1 := by
  unfold Ranks.r Ranks.rS
  obtain ⟨t, ht⟩ := D.R.m_even
  have := D.R.two_le_m
  omega
def fr (ob : Bool) (j : Fin D.R.r) : VA X.B.I :=
  if h1 : j.1 < D.R.rS then X.e0 ⟨j.1, h1⟩
  else if h2 : j.1 < D.R.rS + D.R.k then
    (if ob then X.bw ⟨j.1 - D.R.rS, by omega⟩ else X.bwd ⟨D.R.k - 1 - (j.1 - D.R.rS), by omega⟩)
  else if j.1 = D.R.rS + D.R.k then X.z0
  else if h4 : j.1 - (D.R.rS + D.R.k + 1) < D.R.rS then X.f0 ⟨D.R.rS - 1 - (j.1 - (D.R.rS + D.R.k + 1)), by omega⟩
  else 0
def frd (ob : Bool) (j : Fin D.R.r) : VA X.B.I :=
  if h1 : j.1 < D.R.rS then X.f0 ⟨j.1, h1⟩
  else if h2 : j.1 < D.R.rS + D.R.k then
    (if ob then X.bwd ⟨j.1 - D.R.rS, by omega⟩ else X.bw ⟨D.R.k - 1 - (j.1 - D.R.rS), by omega⟩)
  else if j.1 = D.R.rS + D.R.k then -X.z0
  else if h4 : j.1 - (D.R.rS + D.R.k + 1) < D.R.rS then X.e0 ⟨D.R.rS - 1 - (j.1 - (D.R.rS + D.R.k + 1)), by omega⟩
  else 0
def rv {n : ℕ} (a : Fin n) : Fin n := ⟨n - 1 - a.1, by omega⟩
end Formalism.L2.SG.Pf.KppLoc


