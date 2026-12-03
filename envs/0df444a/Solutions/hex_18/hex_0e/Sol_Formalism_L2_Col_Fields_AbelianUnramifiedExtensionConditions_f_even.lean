-- Prove2me | solution 1 for Formalism.L2.Col.Fields.AbelianUnramifiedExtensionConditions.f_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:23:54.285682+00:00
-- url     : https://prove2.me/submissions/80b9e25e-e8dd-471b-b915-33f7e4017f76

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_d2.hex_38.Def_Formalism_LocalToGlobal_UnitaryNorms_RealCyclotomicTwoPower
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_fa.hex_ad.Def_Formalism_LocalToGlobal_Divisibility_ConjugationAtDistinguishedPlace
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions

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
attribute [instance] Fields.fieldF Fields.nfF Fields.fieldE Fields.nfE Fields.fieldK Fields.nfK Fields.algFE
  Fields.starE Fields.starK Fields.ftTau Fields.deTau
open Formalism.L2.Col.Fields
variable (X : Fields)
variable {X}
namespace Formalism.L2.Col.Fields
namespace AbelianUnramifiedExtensionConditions
theorem _root_.solution (h : X.AbelianUnramifiedExtensionConditions) : Even X.f := (even_iff_two_dvd).2 (dvd_trans (by norm_num) h.eight_dvd)
end AbelianUnramifiedExtensionConditions
end Formalism.L2.Col.Fields
