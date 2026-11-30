-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.SubFrob.exists_basis_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:13:22.824976+00:00
-- url     : https://prove2.me/submissions/32d9d67a-2690-4bfc-8d3f-36b80e3c3027

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_b2.hex_67.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusLatticeDegreeMulPStatement
import Definitions.hex_f0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBasisAdaptedToSubspaceStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Theorems.hex_eb.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SubFrob_linearIndependent_mapVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SubFrob
variable {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.Ar.Crv.SubFrob
theorem _root_.solution (σ : K →+* K) {d n : ℕ} (b : Module.Basis (Fin n) K (Fin d → K)) :
    ∃ b' : Module.Basis (Fin n) K (Fin d → K), ∀ j, b' j = mapVec σ d (b j) :=
  ⟨basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_mapVec σ b b.linearIndependent)
    (Module.finrank_eq_card_basis b).symm, fun j => by simp⟩
end GlobalTheory.CompanionTheory.Ar.Crv.SubFrob
