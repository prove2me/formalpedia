-- Prove2me | Definitions.hex_32.hex_d7.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_AdelicLatticeLinkFamily
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL1_AdelicLatticeLinkFamily
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:01:32.544539+00:00
-- url     : https://prove2.me/theorems/32d7d485-4e4e-4798-a5b6-f5086d209914
-- title:
--   Adelic Lattice Link Family
-- statement:
--   Definitions and structural lemmas for Adelic Lattice Link Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL1/AdelicLatticeLinkFamily.lean

import Mathlib
import Definitions.hex_37.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_Statement
import Definitions.hex_75.hex_33.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_SingleMemLam
import Definitions.hex_8a.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_SingleMemOrb
import Definitions.hex_9a.hex_ee.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferenceStableUnderAction
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain TensorProduct NumberField Topology
namespace Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion
namespace Tdis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Tdis
end Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion


