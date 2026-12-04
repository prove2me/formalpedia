-- Prove2me | Definitions.hex_3d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:59:22.910727+00:00
-- url     : https://prove2.me/theorems/3dad6860-2a6a-5ce3-9109-e1489c4b5b3d
-- title:
--   Holomorphic Type Eq Zero Of Torus Law At One
-- statement:
--   Definitions and structural lemmas for Holomorphic Type Eq Zero Of Torus Law At One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicTypeEqZeroOfTorusLawAtOne.lean

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HolDict.Uniq
open Filter Topology
variable {n : ℕ} {ι : Type} [Fintype ι]
def oneE (ι : Type) (n : ℕ) : ι → Fin n → Fin n → ℂ := fun _ a c => if a = c then 1 else 0
def loP (ζ : ℂ) (z : ι → Fin n → Fin n → ℂ) : ι → Fin n → Fin n → ℂ :=
  fun τ a c => if c < a then ζ ^ ((a : ℕ) - c) * z τ a c else 0
def upperParabolic (z : ι → Fin n → Fin n → ℂ) : ι → Fin n → Fin n → ℂ :=
  fun τ a c => if c < a then 0 else z τ a c
def luMap (z : ι → Fin n → Fin n → ℂ) : ι → Fin n → Fin n → ℂ :=
  fun τ => (Matrix.of ((oneE ι n + loP 1 z) τ) * Matrix.of ((oneE ι n + upperParabolic z) τ) : Mt n)
end GlobalTheory.HolDict.Uniq


