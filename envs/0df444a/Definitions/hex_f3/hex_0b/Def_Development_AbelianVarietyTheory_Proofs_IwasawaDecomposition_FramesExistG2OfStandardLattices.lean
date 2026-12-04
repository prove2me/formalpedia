-- Prove2me | Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T12:53:25.009062+00:00
-- url     : https://prove2.me/theorems/f30b6f67-f3f8-5d23-8558-b4a6f4e04dcd
-- title:
--   Frames Exist G2 Of Standard Lattices
-- statement:
--   Definitions and structural lemmas for Frames Exist G2 Of Standard Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FramesExistG2OfStandardLattices.lean

import Mathlib
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAuxiliaryHyperbolicVectors
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Theorems.hex_7e.hex_f1.Thm_GlobalTheory_StandardGramVectors_exists_auxiliaryHyperbolicVectors
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_StdFrames_exists_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.NormalFramesLevels
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.StdFrames Formalism.IndefR.Mi
variable {D : D7}
def normalFrameVectorSequences (D : D7) : ∀ j : ℕ, (ℕ → (D.sp.Y j).V) × (ℕ → (D.sp.Y j).V) × (D.sp.Y j).V
  | 0 => (fun i => if h : i < D.R.rS then D.sp.hypE ⟨i, h⟩ else 0,
      fun i => if h : i < D.R.rS then D.sp.hypF ⟨i, h⟩ else 0, D.sp.zm)
  | j + 1 => if h : j + 1 < D.R.m then
      (Classical.choose (GlobalTheory.StandardGramVectors.exists_auxiliaryHyperbolicVectors D (j + 1) h),
        Classical.choose (Classical.choose_spec (GlobalTheory.StandardGramVectors.exists_auxiliaryHyperbolicVectors D (j + 1) h)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (GlobalTheory.StandardGramVectors.exists_auxiliaryHyperbolicVectors D (j + 1) h))))
    else (0, 0, 0)
def gam (D : D7) (j : ℕ) : GL (Fin (D.sp.X j).rank) (Ef D) := Classical.choose (exists_base (D.sp.X j))
end GlobalTheory.NormalFramesLevels
namespace GlobalTheory.NormalFramesLevels
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.StdFrames Formalism.IndefR.Mi
variable {D : D7}
def bI (D : D7) (j : ℕ) : ℕ := (D.R.m - 1 - j) / 2 + (D.R.m - 1 - j) % 2
def sgT (D : D7) (j : ℕ) : D.host.E := if Even j then -(D.sp.T : D.host.E) else (D.sp.T : D.host.E)
def kap (D : D7) (j i : ℕ) : D.host.E := if i + 1 = bI D j then sgT D j else 1
end GlobalTheory.NormalFramesLevels
namespace GlobalTheory.NormalFramesLevels
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.StdFrames Formalism.IndefR.Mi
variable {D : D7}
section Gen
variable {R : Type} [CommRing R]
end Gen
end GlobalTheory.NormalFramesLevels
namespace GlobalTheory.NormalFramesLevels
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.StdFrames Formalism.IndefR.Mi
variable {D : D7}
def eC (D : D7) (j i : ℕ) : Fin (D.sp.Y j).rank → D.host.E := ⇑((D.sp.Y j).frame.repr ((normalFrameVectorSequences D j).1 i))
def evC (D : D7) (j i : ℕ) : Fin (D.sp.Y j).rank → D.host.E := ⇑((D.sp.Y j).frame.repr ((normalFrameVectorSequences D j).2.1 i))
def zC (D : D7) (j : ℕ) : Fin (D.sp.Y j).rank → D.host.E := ⇑((D.sp.Y j).frame.repr (normalFrameVectorSequences D j).2.2)
end GlobalTheory.NormalFramesLevels
namespace GlobalTheory.NormalFramesLevels
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.StdFrames Formalism.IndefR.Mi
variable {D : D7}
end GlobalTheory.NormalFramesLevels
namespace GlobalTheory.NormalFramesLevels
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.StdFrames Formalism.IndefR.Mi
end GlobalTheory.NormalFramesLevels
end


