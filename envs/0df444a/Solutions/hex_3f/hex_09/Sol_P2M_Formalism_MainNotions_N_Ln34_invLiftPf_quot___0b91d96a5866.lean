-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_invLiftPf_quot___0b91d96a5866
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:57:57.785416+00:00
-- url     : https://prove2.me/submissions/b052b087-5117-4ccd-94fc-8c7f43bddd76

import Definitions.hex_82.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfA
import Definitions.hex_ab.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_InvLiftPfA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (π' : LetA O n) (hu : IsUnit (algebraMap (LetA O n) W.EE π'))
    (hπΔ : ∀ δ ∈ W.DelF, W.γA δ π' = π') (k : ℕ) (r₀ : W.DD T) (hr₀N : r₀ ∈ W.N T)
    (hΔ : ∀ δ ∈ W.DelF, W.γD T δ (π' ^ k • r₀) = π' ^ k • r₀) : r₀ ∈ W.NΔ T := by
  show r₀ ∈ W.N T ∧ ∀ δ ∈ W.DelF, W.γD T δ r₀ = r₀
  refine ⟨hr₀N, fun δ hδ => ?_⟩
  have h1 := hΔ δ hδ
  rw [← algebraMap_smul W.EE (π' ^ k) r₀, W.γD_smul, W.γE_ext] at h1
  have e : Formalism.BasicNotions.letγ (W.γ₀ δ) (π' ^ k) = π' ^ k := by
    change W.γA δ (π' ^ k) = π' ^ k
    rw [map_pow, hπΔ δ hδ]
  rw [e] at h1
  have hu' : IsUnit (algebraMap (LetA O n) W.EE (π' ^ k)) := by
    rw [map_pow]; exact hu.pow k
  exact hu'.smul_left_cancel.mp h1
end Formalism.MainNotions.N.Ln34
