-- Prove2me | solution 1 for Formalism.L2.Col.hostFields_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:28.456775+00:00
-- url     : https://prove2.me/submissions/f9fd37eb-938e-4e86-a7fa-28db260ac10f

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_f7.hex_6c.Thm_Formalism_L2_Col_hostFields_ok
import Theorems.hex_85.hex_ba.Thm_Formalism_L2_Col_Fields_Ok_unram_of_inertia
import Theorems.hex_54.hex_03.Thm_Formalism_L2_Col_hostFields_inertia
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
namespace Formalism.L2.Col
theorem _root_.solution {R : Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL]
    (hE : H.EQ ≤ LL) (P : HeightOneSpectrum (𝓞 (hostFields H.toHostRaw ι LL hE).E)) :
    ¬ (P.asIdeal.comap (algebraMap (𝓞 (hostFields H.toHostRaw ι LL hE).F) (𝓞 (hostFields H.toHostRaw ι LL hE).E))).map
      (algebraMap (𝓞 (hostFields H.toHostRaw ι LL hE).F) (𝓞 (hostFields H.toHostRaw ι LL hE).E)) ≤ P.asIdeal ^ 2 :=
  (hostFields_ok H ι LL hE).unram_of_inertia (hostFields_inertia H ι LL hE) P
end Formalism.L2.Col
