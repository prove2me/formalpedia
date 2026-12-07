-- Prove2me | solution 2 for UpperTheory.V.Z.Sym.Loc.algebraMap_etau
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:20:04.025571+00:00
-- url     : https://prove2.me/submissions/964e01de-6593-4697-b08a-ae59c756a665

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
theorem solution (a : O) :
    algebraMap O (Etau K τ) a = algebraMap K (Etau K τ) (algebraMap O K a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
