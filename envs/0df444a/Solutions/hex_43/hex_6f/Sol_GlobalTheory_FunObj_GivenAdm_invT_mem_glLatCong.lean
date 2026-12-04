-- Prove2me | solution 1 for GlobalTheory.FunObj.GivenAdm.invT_mem_glLatCong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:18.171611+00:00
-- url     : https://prove2.me/submissions/16472aef-db9a-4578-9cdb-e4ac604f2857

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_d1.hex_69.Thm_GlobalTheory_FunObj_GivenAdm_mem_glLatCong
import Theorems.hex_72.hex_7d.Thm_GlobalTheory_SplitFlip_invT_mem_KO
import Theorems.hex_59.hex_7e.Thm_GlobalTheory_SplitFlip_invT_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
namespace GlobalTheory.FunObj.GivenAdm
theorem _root_.solution {c : kˣ} {g : GL a k} (h : g ∈ glLatCong c (SplitFlip.stdLat k a)) :
    invT g ∈ glLatCong c (SplitFlip.stdLat k a) := by
  have h' := mem_glLatCong.1 (inv_mem h)
  refine mem_glLatCong.2 ⟨invT_mem_KO (mem_glLatCong.1 h).1, fun i j => ?_⟩
  have := h'.2 j i
  rwa [invT_val, ← transpose_one, ← transpose_sub]
end GlobalTheory.FunObj.GivenAdm
