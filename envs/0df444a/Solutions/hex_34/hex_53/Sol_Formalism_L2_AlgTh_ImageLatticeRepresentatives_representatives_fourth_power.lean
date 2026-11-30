-- Prove2me | solution 1 for Formalism.L2.AlgTh.ImageLatticeRepresentatives.representatives_fourth_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:47:00.488075+00:00
-- url     : https://prove2.me/submissions/2298a62a-7beb-43ca-8062-48637c66ee08

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.ImageLatticeRepresentatives
variable {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.AlgTh.ImageLatticeRepresentatives
theorem _root_.solution {Λ₁ Λ₂ : AddSubgroup (n → ℂ)} {S : Finset (n → ℂ)} (hS : IsReps Λ₁ Λ₂ S) :
    IsReps (pow4 Λ₁) (pow4 Λ₂) ((Fintype.piFinset fun _ : Fin 4 => S).image asm) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz a
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    rw [Fintype.mem_piFinset] at hx
    exact hS.1 _ (hx a)
  · intro z hz z' hz' hzz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hz'
    rw [Fintype.mem_piFinset] at hx hx'
    congr 1
    funext a
    exact hS.2.1 _ (hx a) _ (hx' a) (hzz a)
  · intro y hy
    choose s hs hys using fun a => hS.2.2 (slice a y) (hy a)
    exact ⟨asm s, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 hs), fun a => hys a⟩
end Formalism.L2.AlgTh.ImageLatticeRepresentatives
