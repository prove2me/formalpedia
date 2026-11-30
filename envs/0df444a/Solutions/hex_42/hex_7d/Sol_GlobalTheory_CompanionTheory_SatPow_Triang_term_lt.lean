-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatPow.Triang.term_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:13:34.136131+00:00
-- url     : https://prove2.me/submissions/63df90bf-8988-46f7-a8f0-49237648063f

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_9a.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IwahoriEntryBound
import Definitions.hex_3c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreases
import Theorems.hex_a0.hex_01.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_prod_lt_one
import Theorems.hex_3f.hex_dc.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_v_sign_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.Triang
open scoped Pointwise
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SatPow.Triang
theorem _root_.solution {M : Matrix (Fin n) (Fin n) L} (hM : IwEnt M) (f h : ι → Fin n) (s : Equiv.Perm ι)
    {x : ι} (hx : h x < f (s x)) : Valued.v (Equiv.Perm.sign s • ∏ x, M (f (s x)) (h x)) < 1 := by
  rw [v_sign_smul, map_prod]
  exact prod_lt_one _ _ (fun x _ => hM.1 _ _) (Finset.mem_univ x) (hM.2 _ _ hx)
end GlobalTheory.CompanionTheory.SatPow.Triang
