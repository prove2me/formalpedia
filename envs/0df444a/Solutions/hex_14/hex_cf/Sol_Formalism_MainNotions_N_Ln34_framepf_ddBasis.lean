-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.framepf_ddBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:23:13.23924+00:00
-- url     : https://prove2.me/submissions/7af24366-bc4f-4b7e-a970-acd7ec4a93e6

import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
import Theorems.hex_44.hex_62.Thm_Formalism_MainNotions_N_Ln34_framepf_nBasis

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
    {W : LocWach PD LL O v n} {T : LocLat G Qp LL O} (Bs : FramepfBas W T)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (hT : IsCrys PD T.ρ) :
    ∃ β : Module.Basis (Fin Bs.r) W.EE (W.DD T), ∀ k, β k = Bs.b k := by
  obtain ⟨β, hβ⟩ := framepf_nBasis Bs
  refine ⟨(Algebra.TensorProduct.basis W.EE β).map (W.N_base T hT).equiv, fun k => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, IsBaseChange.equiv_tmul, one_smul,
    Submodule.subtype_apply, hβ]
end Formalism.MainNotions.N.Ln34
