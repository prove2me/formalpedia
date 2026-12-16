-- Prove2me | Definitions.hex_a3.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraSpannedByCompactAndFrame
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraSpannedByCompactAndFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:10:06.329188+00:00
-- url     : https://prove2.me/theorems/a3af8af6-8d06-5d63-89a7-94ab1e42176d
-- title:
--   Lie Algebra Spanned By Compact And Frame
-- statement:
--   Definitions and structural lemmas for Lie Algebra Spanned By Compact And Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieAlgebraSpannedByCompactAndFrame.lean

import Mathlib
import Definitions.hex_4d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IoInjective
import Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
import Definitions.hex_d5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticGelfandInvariantEqNegSumSqDefinite
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.HCCusp.QuadGelf
open GlobalTheory.UnitaryLieComplexification
section Frame
variable {n : ℕ}
def sg (e : Fin n → Bool) (a b : Fin n) : ℂ := if e a = e b then 1 else -1
def gv (e : Fin n → Bool) (p : Fin n × Fin n × Bool) : Matrix (Fin n) (Fin n) ℂ :=
  if p.2.2 then (1 / 2 : ℂ) • (single p.1 p.2.1 1 - sg e p.1 p.2.1 • single p.2.1 p.1 1)
  else (1 / (2 * Complex.I) : ℂ) • (single p.1 p.2.1 1 + sg e p.1 p.2.1 • single p.2.1 p.1 1)
def xv (e : Fin n → Bool) (p : Fin n × Fin n × Bool) : Matrix (Fin n) (Fin n) ℂ :=
  if e p.1 = e p.2.1 then 0 else gv e p
def yv (e : Fin n → Bool) (p : Fin n × Fin n × Bool) : Matrix (Fin n) (Fin n) ℂ :=
  if e p.1 = e p.2.1 then gv e p else 0
end Frame
end GlobalTheory.CompanionTheory.HCCusp.QuadGelf
namespace GlobalTheory.CompanionTheory.HCCusp
open QuadGelf
end GlobalTheory.CompanionTheory.HCCusp


