-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.TorusAdj.rm_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T01:46:30.137081+00:00
-- url     : https://prove2.me/submissions/6bb926a2-d149-46f6-a1e0-3ad4a1255da6

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Definitions.hex_6c.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugatePlacesFacts
import Definitions.hex_ad.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LambdaInvolutionNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusAdj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution : rm (1 : Matrix (Fin n) (Fin n) E) = 1 := by 
  ext i j
  by_cases h : i = j <;> simp [rm, Matrix.one_apply, h]
