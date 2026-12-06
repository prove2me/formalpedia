-- Prove2me | Definitions.hex_e8.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeilRepresentationGenerators_MulCoordMem
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeilRepresentationGenerators_MulCoordMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:42:17.600176+00:00
-- url     : https://prove2.me/theorems/e88d55e7-0e3e-5650-91b6-7cd9738c0cd2
-- title:
--   Mul Coord Mem
-- statement:
--   Definitions and structural lemmas for Mul Coord Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WeilRepresentationGenerators/MulCoordMem.lean

import Definitions.hex_3f.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_JnArcFin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.KFP.OswGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
def lin (a : Fin d.m) (j : Fin d.n) (b : Bool) : PX d.m d.n :=
  if b then MvPolynomial.C (1 / 2) * (MvPolynomial.X (a, j, false) + MvPolynomial.X (a, j, true))
  else MvPolynomial.C (-Complex.I / 2) * (MvPolynomial.X (a, j, false) - MvPolynomial.X (a, j, true))
end PositivityTheory.SiegelWeilFormula.KFP.OswGen
end


