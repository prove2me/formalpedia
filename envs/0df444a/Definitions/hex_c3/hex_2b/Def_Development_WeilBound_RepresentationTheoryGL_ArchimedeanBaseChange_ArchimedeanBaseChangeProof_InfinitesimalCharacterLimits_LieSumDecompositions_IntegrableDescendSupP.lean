-- Prove2me | Definitions.hex_c3.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_IntegrableDescendSupP
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_IntegrableDescendSupP
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T08:31:57.517451+00:00
-- url     : https://prove2.me/theorems/c32be229-e829-50e8-ab3e-58836e599377
-- title:
--   Integrable Descend Sup P
-- statement:
--   Definitions and structural lemmas for Integrable Descend Sup P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/IntegrableDescendSupP.lean

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ComplexConjugate Filter Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux
namespace Pair
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
def rmulEquiv (x : GA E N) : Quot (latticeGL E N) ≃ᵐ Quot (latticeGL E N) where
  toFun := rmul (latticeGL E N) x
  invFun := rmul (latticeGL E N) x⁻¹
  left_inv q := by rw [← rmul_mul, mul_inv_cancel, rmul_one]
  right_inv q := by rw [← rmul_mul, inv_mul_cancel, rmul_one]
  measurable_toFun := measurable_rmul x
  measurable_invFun := measurable_rmul x⁻¹
def supP (K : Set (GA E N)) (f g : GA E N → ℂ) (y : GA E N) : ℝ :=
  sSup ((fun k => ‖f (y * k)‖ * ‖g (y * k)‖) '' K)
def cX (X : Lie E N) (t : ℝ) : GA E N := infGL E N (GlobalTheory.ExpDeriv.expGL X t)
end Pair
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux
end


