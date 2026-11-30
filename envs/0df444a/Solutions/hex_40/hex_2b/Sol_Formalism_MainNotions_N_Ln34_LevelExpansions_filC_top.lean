-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.filC_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:35:44.270995+00:00
-- url     : https://prove2.me/submissions/7c43dd94-454c-4cfa-89e9-d607e4135fee

import Definitions.hex_b2.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevelValueSmul
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_c1.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PiNSOfPi
import Theorems.hex_6f.hex_14.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_fildR_gap
import Theorems.hex_bd.hex_cf.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_filVB_anti
import Theorems.hex_da.hex_58.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_filV_sep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution (T : LocLat G Qp LL O) (τ : K →ₐ[Qp] LL) (a : ℤ)
    (hj : ∀ i, a ≤ i → ¬ IsJumpV PD T.ρ τ i) {z : T.V ⊗[Qp] BdR}
    (hz : z ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ a) : z ∈ rest (PD := PD) T τ := by
  have h0 : FildR PD T.ρ τ a = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw => CrystallineExponents.filV_sep PD (LL := LL) w fun b => ?_
    rcases le_total a b with h | h
    · rw [← fildR_gap T τ a b h fun i h1 _ => hj i h1] at hw
      exact (Submodule.mem_inf.1 hw).2
    · exact CrystallineExponents.filVB_anti PD h (Submodule.mem_inf.1 hw).2
  unfold Formalism.MainNotions.DeltaInvariantLattices.FilC at hz
  rwa [h0, bot_sup_eq] at hz
end Formalism.MainNotions.N.Ln34.LevelExpansions
