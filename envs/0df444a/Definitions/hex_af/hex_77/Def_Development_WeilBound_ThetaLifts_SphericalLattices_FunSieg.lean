-- Prove2me | Definitions.hex_af.hex_77.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunSieg
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_FunSieg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:32:09.513694+00:00
-- url     : https://prove2.me/theorems/af775a5a-d1d5-5c98-aa32-2c52359d77fe
-- title:
--   Fun Sieg
-- statement:
--   Definitions and structural lemmas for Fun Sieg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunSieg.lean

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Definitions.hex_11.hex_e8.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SiegelTransport
import Definitions.hex_ea.hex_9e.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locpair
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_b6.hex_f5.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_injective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
  PositivityTheory.ThK.PT
namespace FunSieg
attribute [local instance] GlobalTheory.LocalData.complRel
local instance locField {F : Type} [Field F] [NumberField F] (v : Pl F) : IsNonarchimedeanLocalField (Fv F v) :=
  GlobalTheory.LocalData.isLocalField v
local instance charZeroFv {F : Type} [Field F] [NumberField F] (v : Pl F) : CharZero (Fv F v) :=
  charZero_of_injective_algebraMap (algebraMap F (Fv F v)).injective
local instance invTwoFv {F : Type} [Field F] [NumberField F] (v : Pl F) : Invertible (2 : Fv F v) :=
  invertibleOfNonzero two_ne_zero
local instance modTopEv {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) :
    IsModuleTopology (Fv F v) (Ev E v) := ⟨rfl⟩
end FunSieg
end PositivityTheory.Sph
end


