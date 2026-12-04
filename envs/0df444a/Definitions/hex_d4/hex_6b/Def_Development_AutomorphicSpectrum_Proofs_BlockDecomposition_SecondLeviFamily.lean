-- Prove2me | Definitions.hex_d4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondLeviFamily
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondLeviFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:09:07.926825+00:00
-- url     : https://prove2.me/theorems/d46b8331-761b-5691-8183-f1f5329fa5a1
-- title:
--   Second Levi Family
-- statement:
--   Definitions and structural lemmas for Second Levi Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondLeviFamily.lean

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_39.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSum
import Definitions.hex_55.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifference
import Definitions.hex_ed.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteLeviBoundaryAndLift
import Definitions.hex_ca.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarOnWeightSpace
import Definitions.hex_4e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActionUnipotentRadicalRealStatement
import Definitions.hex_de.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SuccAboveCastSuccCastSucc
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.CapClsProof
open Formalism.REAL (GlRel qdet qminor)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.RgCOBlock (fa fb sz)
open GlobalTheory.SmGL (stdBlocks)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
variable {n : ℕ}
def inj (s : Bool) : FreeAlgebra ℂ (Fin n × Fin n) →ₐ[ℂ] FreeAlgebra ℂ (Bool × Fin n × Fin n) :=
  FreeAlgebra.lift ℂ fun p => (1 / 2 : ℂ) •
    (if s then FreeAlgebra.ι ℂ (false, p) + FreeAlgebra.ι ℂ (true, p)
      else FreeAlgebra.ι ℂ (false, p) - FreeAlgebra.ι ℂ (true, p))
section Eval
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def wL (s : Bool) (w : Pos n → V) (l : Lt n) : V :=
  (1 / 2 : ℂ) • (if l.1 && !s then -w l.2 else w l.2)
end Eval
def sg (lev : Fin n → ℕ) (j : ℕ) : ℂ :=
  (((univ.filter fun b => j < lev b).card : ℂ) - ((univ.filter fun b => lev b < j).card : ℂ)) / 2
end GlobalTheory.CompanionTheory.CapClsProof


