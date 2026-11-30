-- Prove2me | Definitions.hex_8e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValInt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValInt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:26:12.675943+00:00
-- url     : https://prove2.me/theorems/8e488923-3be6-52e3-9cd8-ae19abd2ffc3
-- title:
--   Finite Eigen Filtration Pieces Add Val Int
-- statement:
--   Definitions and structural lemmas for Finite Eigen Filtration Pieces Add Val Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEigenFiltrationPiecesAddValInt.lean

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
namespace GlobalTheory.HerbFin
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S]
  [DecidableEq S]
theorem monic_prod (a : S → Int0 v) : (∏ s, (X - Polynomial.C (a s)) : (Int0 v)[X]).Monic :=
  monic_prod_of_monic _ _ fun s _ => monic_X_sub_C (a s)
def powBasis (a : S → Int0 v) : PowerBasis (Int0 v) (RS a) := AdjoinRoot.powerBasis' (monic_prod a)
instance finite_RS (a : S → Int0 v) : Module.Finite (Int0 v) (RS a) := (powBasis a).finite
end GlobalTheory.HerbFin


