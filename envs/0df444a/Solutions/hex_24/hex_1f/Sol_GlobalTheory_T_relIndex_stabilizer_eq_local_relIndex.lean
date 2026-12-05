-- Prove2me | solution 1 for GlobalTheory.T.relIndex_stabilizer_eq_local_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:35:57.263246+00:00
-- url     : https://prove2.me/submissions/2832f84b-6c16-49b7-90ac-acf93f496a98

import Mathlib
import Definitions.hex_c7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexStabilizerEqLocalRelIndex
import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_69.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexStabilizerEqLocalRelIndexStatement
import Theorems.hex_72.hex_5d.Thm_GlobalTheory_LocRelIndex_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.L2
open Formalism.AUTREP (GAf)
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (s : SplitPlace L) (J : Subgroup (GAf L n)) (H : Subgroup (GL (Fin n) (s.v.adicCompletion (maximalRealSubfield L)))), (∀ κ, TrivOutside {s.v} κ → (κ ∈ J ↔ s.loc n κ ∈ H)) → J.relIndex (GlobalTheory.HeckeScalarSph.locK n s.v) = H.relIndex (Formalism.UG.GLint (Fin n) (s.v.adicCompletionIntegers (maximalRealSubfield L)).toSubring) := by
  first | exact @GlobalTheory.LocRelIndex.main | exact GlobalTheory.LocRelIndex.main | (intros; apply GlobalTheory.LocRelIndex.main <;> assumption)
