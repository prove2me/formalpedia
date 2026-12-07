-- Prove2me | Definitions.hex_f3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartConfigBFirst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartConfigBFirst
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T22:22:26.653484+00:00
-- url     : https://prove2.me/theorems/f38efb77-e620-5de8-96ac-428449f3f746
-- title:
--   Stabilizer Local Part Config BFirst
-- statement:
--   Definitions and structural lemmas for Stabilizer Local Part Config BFirst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerLocalPartConfigBFirst.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactZeroInf
import Definitions.hex_78.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEval
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeminormWeylAlg
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine GlobalTheory.ThK.RealB
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ConeArchBCont
open GlobalTheory.ConeArchB GlobalTheory.ArchUniq GlobalTheory.RealWeil
open scoped Classical
end GlobalTheory.ConeArchBCont
namespace GlobalTheory.ConeArchBCont
open GlobalTheory.ConeArchB GlobalTheory.ArchUniq GlobalTheory.RealWeil
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ConeArchBCont
namespace GlobalTheory.ThK.RealB
open GlobalTheory.ConeArchB GlobalTheory.ConeArchBCont GlobalTheory.ConeSoB GlobalTheory.XTermDecay GlobalTheory.HeisSchA GlobalTheory.DiffDecay GlobalTheory.EvZeroInf GlobalTheory.Published.Metaplectic
open scoped Classical
end GlobalTheory.ThK.RealB


