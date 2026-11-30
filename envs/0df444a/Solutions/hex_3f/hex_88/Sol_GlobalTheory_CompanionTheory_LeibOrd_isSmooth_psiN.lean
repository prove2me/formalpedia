-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.isSmooth_psiN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:07:13.943641+00:00
-- url     : https://prove2.me/submissions/fc478cc8-22af-483e-b764-e09597816c59

import Mathlib
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_d9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExactStatement
import Definitions.hex_f4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExactStatement
import Definitions.hex_51.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinusStatement
import Definitions.hex_29.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinusStatement
import Definitions.hex_db.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_89.hex_dc.Thm_GlobalTheory_T_smooth_psi_minus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibOrd
theorem _root_.solution {n : ℕ} {A : MRep k n} (hA : IsSmooth A.ρ) : IsSmooth (psiN A).ρ :=
  isSmooth_twist (GlobalTheory.T.smooth_psi_minus k n _ A.ρ hA) (IsSmoothChar.detChar (GlobalTheory.LocGL.isSmoothChar_absPow _))
end GlobalTheory.CompanionTheory.LeibOrd
