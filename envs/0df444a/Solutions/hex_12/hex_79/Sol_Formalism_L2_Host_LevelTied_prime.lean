-- Prove2me | solution 1 for Formalism.L2.Host.LevelTied.prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:59:57.959489+00:00
-- url     : https://prove2.me/submissions/c08a8c16-572e-4e41-8267-a0938a791434

import Definitions.hex_df.hex_b1.Def_Formalism_LocalToGlobal_UnitaryNorms_ArtGCut
import Definitions.hex_f8.hex_f1.Def_Formalism_LocalToGlobal_UnitaryNorms_JointCut
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Theorems.hex_4f.hex_a4.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_auxiliary_prime_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions
variable (D : D7)
variable {D}
namespace Formalism.L2.Host
namespace LevelTied
theorem _root_.solution (h : LevelTied D) : ∀ p ∈ D.host.levelPrimes, p.Prime := by
  intro p hp
  rcases (h.eq p).mp hp with ⟨i, rfl⟩ | rfl | rfl | ⟨u, rfl⟩ | rfl
  · exact D.host.g_prime i
  · exact D.host.pde_prime
  · exact D.host.pde'_prime
  · exact (D.mem u).A.T_prime
  · exact (AbsolutelyIrreducibleSpan.auxiliary_prime_mem (D := D)).1
end LevelTied
end Formalism.L2.Host
