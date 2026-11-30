-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.RankLink.rank_link_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:40:51.422245+00:00
-- url     : https://prove2.me/submissions/49d19024-75ff-47e4-98aa-50a6634f01a4

import Definitions.hex_88.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondRankCount
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankLinkProof
import Theorems.hex_ed.hex_a5.Thm_Formalism_MainNotions_N_Ln34_RankLink_iota_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankLink
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34.RankLink
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] (T : LocLat G Qp LL O)
    (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)
    (hQ : ModelQ W T Pt π' Eπ h' c) (hR : SecondRankCount W T Pt π' Eπ h' c) : SecondPropositionFree W T Pt π' Eπ h' c := by
  intro S
  obtain ⟨hfin, htf⟩ := hQ
  have hinj := iota_inj W T Pt π' Eπ h' c S
  haveI : Module.Finite O (Formalism.MainNotions.N.Ln34.QL W T Pt π' Eπ h' c) := hfin
  haveI : IsNoetherian O (Formalism.MainNotions.N.Ln34.QL W T Pt π' Eπ h' c) :=
    isNoetherian_of_isNoetherianRing_of_finite O _
  haveI hfinI : Module.Finite O (IIrest W T Pt π' Eπ h' c S) :=
    Module.Finite.of_injective (iota W T Pt π' Eπ h' c S) hinj
  haveI : NoZeroSMulDivisors O (Formalism.MainNotions.N.Ln34.QL W T Pt π' Eπ h' c) := by
    refine ⟨fun {a q} h => ?_⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr (htf a q ha h)
  haveI : NoZeroSMulDivisors O (IIrest W T Pt π' Eπ h' c S) :=
    Function.Injective.noZeroSMulDivisors _ hinj (map_zero _) (fun a x => map_smul _ a x)
  exact ⟨hfinI, Module.free_of_finite_type_torsion_free', hR S⟩
end Formalism.MainNotions.N.Ln34.RankLink
