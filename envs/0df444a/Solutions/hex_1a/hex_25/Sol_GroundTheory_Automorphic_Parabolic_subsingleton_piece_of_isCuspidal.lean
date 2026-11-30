-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.subsingleton_piece_of_isCuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:33:01.533254+00:00
-- url     : https://prove2.me/submissions/fcd0e415-6678-4dbb-a91b-0e68c9841149

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Theorems.hex_23.hex_59.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_innerJacquetSpace_of_isCuspidal
import Theorems.hex_5e.hex_9b.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_indSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {σ : Representation ℂ (levi F n β) W}
    (hc : IsCuspidal σ) {w : Equiv.Perm (Fin n)}
    (h : ¬ ∀ a b, β (w a) = β (w b) → δ a = δ b) :
    Subsingleton (indSpace (cellLeviSub F β δ w) (normInducing σ δ w)) :=
  haveI := subsingleton_innerJacquetSpace_of_isCuspidal hc h
  subsingleton_indSpace _ _
end GroundTheory.Automorphic.Parabolic
