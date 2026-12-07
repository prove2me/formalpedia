-- Prove2me | solution 1 for GlobalTheory.T.smoothPureTensors_separate_tensorProduct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:04:05.187267+00:00
-- url     : https://prove2.me/submissions/322630af-afb5-428c-9762-7cdbc10e7ab4

import Mathlib
import Definitions.hex_7e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPureTensorsSeparateTensorProduct
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
import Definitions.hex_76.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPureTensorsSeparateTensorProductStatement
import Theorems.hex_7b.hex_46.Thm_GlobalTheory_Mem_PureSep_exists_ellT_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (x : SmT M), x ≠ 0 → ∃ w : M.Vec, ellT M (fun τ => (w τ : M.H τ)) (inclT M x) ≠ 0 := by
  first | exact @GlobalTheory.Mem.PureSep.exists_ellT_ne_zero | exact GlobalTheory.Mem.PureSep.exists_ellT_ne_zero | (intros; apply GlobalTheory.Mem.PureSep.exists_ellT_ne_zero <;> assumption)
end _root_.GlobalTheory.T
