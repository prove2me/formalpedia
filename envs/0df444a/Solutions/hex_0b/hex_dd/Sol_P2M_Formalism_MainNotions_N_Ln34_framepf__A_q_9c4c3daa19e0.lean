-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_framepf__A_q_9c4c3daa19e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:51:08.825742+00:00
-- url     : https://prove2.me/submissions/51738d22-b317-4659-8120-618d3946fdb8

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
import Theorems.hex_8f.hex_c5.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__A_inv_6cbb3d1d6a1b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (g : W.Gam) : ∃ t : LetA O n, W.γA g W.q = W.q * t := by
  have hπ : ∀ g : W.Gam, ∃ a : LetA O n, W.γA g letπ = letπ * a := fun g => by
    obtain ⟨t, ht⟩ := Formalism.MainNotions.LiftingTheory.wmap_γAX W g 0
    exact ⟨_, ht⟩
  have hc : ∀ x y : LetA O n, letπ * x = letπ * y → x = y := fun x y h => by
    apply W.EE_inj
    apply W.EE_π.mul_left_cancel
    rw [← map_mul, ← map_mul, h]
  obtain ⟨a, ha⟩ := hπ g
  obtain ⟨a', ha'⟩ := hπ g⁻¹
  have h1 : a * W.γA g a' = 1 := by
    apply hc
    rw [← mul_assoc, ← ha, ← map_mul, ← ha', framepf_γA_inv, mul_one]
  have h2 : a * W.γA g W.q = W.q * W.φA a := by
    apply hc
    rw [← mul_assoc, ← ha, ← map_mul, ← W.φA_π, ← W.φA_γA, ha, map_mul, W.φA_π, mul_assoc]
  refine ⟨W.φA a * W.γA g a', ?_⟩
  rw [← mul_assoc, ← h2, mul_right_comm, h1, one_mul]
end Formalism.MainNotions.N.Ln34
