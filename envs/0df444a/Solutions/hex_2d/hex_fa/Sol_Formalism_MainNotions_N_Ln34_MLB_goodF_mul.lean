-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.MLB.goodF_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:24:46.622764+00:00
-- url     : https://prove2.me/submissions/c26948a5-c8c0-42e2-bc83-1614a266a01d

import Definitions.hex_08.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfA
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_6b.hex_ba.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfB
import Theorems.hex_73.hex_ba.Thm_Formalism_MainNotions_N_Ln34_MLB_expS_mul
import Theorems.hex_2a.hex_a2.Thm_Formalism_MainNotions_N_Ln34_u3upPf_FilC_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Ln34.MLB
theorem _root_.solution (c : ZMod n) (ζ : LL) (τ : K →ₐ[Qp] LL) (h' : ℕ) (f : LetA O n) {m : ℕ}
    (a : Fin m → LetA O n) (y : Fin m → W.DD T) (hg : GoodF (PD := PD) T τ h' (expS W T c ζ a y)) :
    GoodF (PD := PD) T τ h' (expS W T c ζ (fun j => f * a j) y) := by
  intro i
  rw [expS_mul]
  refine Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ ?_)
  exact u3upPf_FilC_anti (PD := PD) T τ (by omega) (hg (i - k))
end Formalism.MainNotions.N.Ln34.MLB
