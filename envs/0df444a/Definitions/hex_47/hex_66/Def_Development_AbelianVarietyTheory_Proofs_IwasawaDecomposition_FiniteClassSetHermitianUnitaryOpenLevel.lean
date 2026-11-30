-- Prove2me | Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:35:24.526871+00:00
-- url     : https://prove2.me/theorems/47661339-d918-517e-b21e-72b3d4b0968f
-- title:
--   Finite Class Set Hermitian Unitary Open Level
-- statement:
--   Definitions and structural lemmas for Finite Class Set Hermitian Unitary Open Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteClassSetHermitianUnitaryOpenLevel.lean

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_74.hex_48.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ExistsFiniteUnitaryClassesOfDualEqSmul_87ddafdad67ddc06
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicHermitianFormGaloisMemOfMemCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
open GlobalTheory.AdLat
namespace GlobalTheory.Mem.ClassFinite
section Unitary
end Unitary
section Lattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
def intLat (E : Type) [Field E] (n : ℕ) : Submodule (𝓞 E) (Fin n → E) :=
  Submodule.pi Set.univ fun _ => (1 : Submodule (𝓞 E) E)
def intSet (E : Type) [Field E] : Set E := {x | IsIntegral ℤ x}
end Lattice
section Classes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Classes
end GlobalTheory.Mem.ClassFinite


