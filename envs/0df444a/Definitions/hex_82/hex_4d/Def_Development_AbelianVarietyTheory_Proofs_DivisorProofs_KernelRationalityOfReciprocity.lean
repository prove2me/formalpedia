-- Prove2me | Definitions.hex_82.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelRationalityOfReciprocity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelRationalityOfReciprocity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:16:54.12581+00:00
-- url     : https://prove2.me/theorems/824dbb9c-a376-5872-8d33-122d801a1928
-- title:
--   Kernel Rationality Of Reciprocity
-- statement:
--   Definitions and structural lemmas for Kernel Rationality Of Reciprocity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelRationalityOfReciprocity.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroRestrictionNonzeroContinuous
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
namespace GlobalTheory.ThK.PlaneCo.GlueEv
section Gen
variable {R : Type} {κ κ' κ₁ : Type}
end Gen
end GlobalTheory.ThK.PlaneCo.GlueEv
namespace GlobalTheory.ThK.PlaneCo.GlueEv
section Adelic
variable {F : Type} [Field F] [NumberField F] {κ κ' κ₁ : Type} [Fintype κ] [Fintype κ'] [Fintype κ₁]
end Adelic
end GlobalTheory.ThK.PlaneCo.GlueEv
namespace GlobalTheory.ThK.PlaneCo.GlueEv
end GlobalTheory.ThK.PlaneCo.GlueEv


