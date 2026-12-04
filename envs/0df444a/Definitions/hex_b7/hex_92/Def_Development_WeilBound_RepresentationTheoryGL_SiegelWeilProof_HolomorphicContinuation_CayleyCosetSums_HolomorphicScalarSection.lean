-- Prove2me | Definitions.hex_b7.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicScalarSection
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicScalarSection
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:05:27.221751+00:00
-- url     : https://prove2.me/theorems/b792c6e5-4335-58c6-b218-8b03735a3d91
-- title:
--   Holomorphic Scalar Section
-- statement:
--   Definitions and structural lemmas for Holomorphic Scalar Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/HolomorphicScalarSection.lean

import Definitions.hex_82.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ConjImaginaryPartFixed
import Definitions.hex_cc.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyG
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def holomorphicScalarSection (m : ℕ) (e : ℤ) (x : M2 n) : ℂ := x.det ^ e * (u1 x).det ^ (-(m : ℤ))
def WM (x : M2 n) : Matrix (Fin n) (Fin n) ℂ :=
  (-(Complex.I • x.toBlocks₁₁) + x.toBlocks₁₂) - zOfE x * u2 x
def CauchyRiemannFacts : Prop :=
  (∀ (n m : ℕ) (e : ℤ) (y : GR n), F0 m 0 e y = holomorphicScalarSection m e (mR y)) ∧
  ∀ (n : ℕ) (x : M2 n), x.det ≠ 0 → (u1 x).det ≠ 0 →
    DifferentiableAt ℂ zOfE x ∧ (∀ (m : ℕ) (e : ℤ), DifferentiableAt ℂ (holomorphicScalarSection m e) x) ∧
    (∀ Q, fderiv ℂ zOfE x (x * lowQ Q) = 0 ∧ ∀ (m : ℕ) (e : ℤ), fderiv ℂ (holomorphicScalarSection m e) x (x * lowQ Q) = 0) ∧
    (∀ R, fderiv ℂ zOfE x (x * sig (lowQ R)) = WM x * Rᴴ * (u1 x)⁻¹) ∧
    (InG x → (WM x).det ≠ 0)
end PositivityTheory.Rg.Sw.HSt.CR


