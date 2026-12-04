-- Prove2me | Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalGridTensorSizeLeOneOfUnimodular
-- name    : Development_AutomorphicArithmetic_DivisorFrames_LocalGridTensorSizeLeOneOfUnimodular
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T17:22:43.906572+00:00
-- url     : https://prove2.me/theorems/6aec9643-0086-5831-b14f-09ae8a9c6d30
-- title:
--   Local Grid Tensor Size Le One Of Unimodular
-- statement:
--   Definitions and structural lemmas for Local Grid Tensor Size Le One Of Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalGridTensorSizeLeOneOfUnimodular.lean

import Mathlib
import Definitions.hex_c6.hex_4a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchSz
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridGivenPathTensorMemSubfield
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.ConjSize
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
namespace UpperTheory.IteratedPhiSize
open GlobalTheory.StepData ValuativeRel Formalism.L2.Host GlobalTheory.RowTest Formalism.IndefR.WeilFull GlobalTheory.RowClaim MeasureTheory
section Local
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {K : Type} [Field K] (ι τ : K →+* ℂ)
end Local
section Global
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {K : Type} [Field K] (ι τ : K →+* ℂ)
  (w : Pl D.host.E)
variable {t : T} (hmu : ∀ j x, Un ι τ ((L.C.mu0 j).loc w x : ℂ)) (hxi : ∀ x, Un ι τ ((L.xiH t).loc w x : ℂ))
include hmu hxi
end Global
end UpperTheory.IteratedPhiSize


