-- Prove2me | Definitions.hex_c9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEtaleBasisModPow
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEtaleBasisModPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:21:56.620121+00:00
-- url     : https://prove2.me/theorems/c9c4334c-ba71-57ec-ad02-cdeda0adf3d8
-- title:
--   Exists Etale Basis Mod Pow
-- statement:
--   Definitions and structural lemmas for Exists Etale Basis Mod Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEtaleBasisModPow.lean

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKernelLatticeEquivariantModPowStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEtaleOEBasisOfIsogenousLatticeStatement
import Definitions.hex_05.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmithFactorizationEtaleOEModPrimePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
namespace GlobalTheory.BKLim.EtBasis
end GlobalTheory.BKLim.EtBasis


