-- Prove2me | solution 1 for GlobalTheory.h1f_generators_of_record
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:28:14.304632+00:00
-- url     : https://prove2.me/submissions/a1bee39c-524b-4910-a7b7-929c77e757e0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_c1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fGeneratedLatticeStatement
import Definitions.hex_11.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fGeneratorsAll
import Theorems.hex_6c.hex_a4.Thm_GlobalTheory_T_h1f_generated_lattice
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory
theorem solution : ∀ D : D7, Formalism.MainNotions.RamifiedCoefficientChains.adm13 D := by
  intro D l _ K LL _ T _
  exact GlobalTheory.T.h1f_generated_lattice l (D.loc l) (D.locA l) (D.locT l) K LL T
