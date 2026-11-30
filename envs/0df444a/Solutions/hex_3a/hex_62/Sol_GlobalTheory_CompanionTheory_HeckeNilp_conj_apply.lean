-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeNilp.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:11:21.088106+00:00
-- url     : https://prove2.me/submissions/3563fcf4-a6e6-407c-ba65-6b012defa5fa

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_90.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorsCommuteOnFixed
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsOpenOhat
import Definitions.hex_a1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenLeft
import Theorems.hex_02.hex_d3.Thm_GlobalTheory_CompanionTheory_HeckeNilp_val_diagPow
import Theorems.hex_66.hex_fc.Thm_GlobalTheory_CompanionTheory_HeckeNilp_diagPow_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeNilp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.HeckeNilp
theorem _root_.solution (N : ℕ) (a : Fin N → ℤ) (x : GL (Fin N) k) (i j : Fin N) :
    ((Zls.diagPow k N a * x * (Zls.diagPow k N a)⁻¹ : GL (Fin N) k) :
        Matrix (Fin N) (Fin N) k) i j =
      ((Zls.unifU k ^ a i : kˣ) : k) * (x : Matrix (Fin N) (Fin N) k) i j *
        ((Zls.unifU k ^ (-a j) : kˣ) : k) := by
  rw [diagPow_inv, Units.val_mul, Units.val_mul, val_diagPow, val_diagPow, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rfl
end GlobalTheory.CompanionTheory.HeckeNilp
