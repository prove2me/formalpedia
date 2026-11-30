-- Prove2me | Definitions.hex_50.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeBasicOfConjPlaces
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeBasicOfConjPlaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:21:15.197989+00:00
-- url     : https://prove2.me/theorems/5066e324-ba7f-50c6-b6c0-c190d745cfe5
-- title:
--   Size Basic Of Conj Places
-- statement:
--   Definitions and structural lemmas for Size Basic Of Conj Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SizeBasicOfConjPlaces.lean

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
namespace GlobalTheory.CompanionTheory.Size
def s2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := ⨆ p : Fin n × Fin n, ‖A p.1 p.2‖ ^ 2
section Global
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
end Global
section CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end CM
end GlobalTheory.CompanionTheory.Size
end


