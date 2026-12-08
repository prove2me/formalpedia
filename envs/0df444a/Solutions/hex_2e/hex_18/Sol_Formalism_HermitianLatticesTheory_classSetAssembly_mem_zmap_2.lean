-- Prove2me | solution 2 for Formalism.HermitianLatticesTheory.classSetAssembly_mem_zmap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:44:46.173867+00:00
-- url     : https://prove2.me/submissions/ae9d017b-6467-42a0-8bcf-92b4b30fb515

import Mathlib
import Definitions.hex_11.hex_a8.Def_Formalism_HermitianLattices_GenusCovolBound
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_d0.hex_0e.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ClassSetAssembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Matrix
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (NumberField.RingOfIntegers K) V] [IsScalarTower (NumberField.RingOfIntegers K) K V]
theorem solution {n : ℕ} (ι : V →+ EuclideanSpace ℝ (Fin n))
    (M : Submodule (NumberField.RingOfIntegers K) V) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ zmap ι M ↔ ∃ x ∈ M, ι x = v := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
