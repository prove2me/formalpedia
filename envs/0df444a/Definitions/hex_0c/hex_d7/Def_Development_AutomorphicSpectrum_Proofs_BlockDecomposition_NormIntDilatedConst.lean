-- Prove2me | Definitions.hex_0c.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormIntDilatedConst
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormIntDilatedConst
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:19.295164+00:00
-- url     : https://prove2.me/theorems/0cd72ae7-3934-5375-99b1-3ad53583e879
-- title:
--   Norm Int Dilated Const
-- statement:
--   Definitions and structural lemmas for Norm Int Dilated Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormIntDilatedConst.lean

import Mathlib
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_8a.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetIntegralInvMulVec
import Definitions.hex_83.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientContinuous
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
namespace GlobalTheory.CompanionTheory.MirStable
section Det
variable {k : Type} [Field k]
end Det
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def zM (m : ℕ) (u : kˣ) : Mir k m := levi k m (Matrix.GeneralLinearGroup.scalar (Fin m) u)
section Rep
variable {n : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
def normInt [MeasurableSpace k] (ν : Measure k) (T : Representation ℂ (Mir k n) V) (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ)
    (L : Set (Fin n → k)) (v : V) (v' : V') : ℂ :=
  (((piHaar ν n).real L : ℝ) : ℂ)⁻¹ * ∫ x in L, coef T B v v' x ∂(piHaar ν n)
section Int
variable [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure]
end Int
section Int
variable [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure]
end Int
end Rep
end GlobalTheory.CompanionTheory.MirStable
end


