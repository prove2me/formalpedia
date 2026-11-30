-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map_Z1D__56d36f3fd733
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:18.84214+00:00
-- url     : https://prove2.me/submissions/08e9f05a-675b-4797-9a22-33d4614e7bb5

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Theorems.hex_21.hex_e4.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_cocycle
import Theorems.hex_18.hex_8f.Thm_P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_cocycle__64052245106a
import Theorems.hex_be.hex_20.Thm_P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_mem_Z1D__c6b1516cfe39
import Theorems.hex_05.hex_a0.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map_DelS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
namespace Formalism.MainNotions.N.Ln34.UnivLinkPf
theorem _root_.solution {y z : W.DD T₁} (h : (y, z) ∈ W.wachCocyclesDelta T₁) :
    (W.map F y, W.map F z) ∈ W.wachCocyclesDelta T₂ := by
  have hc := univLinkPf_cocycle W h
  have hd := univLinkPf_cocycleΔ W h
  apply univLinkPf_mem_Z1DΔ W
  · exact univLinkPf_map_DelS W F (fun δ hδ => (hd δ hδ).1)
  · exact univLinkPf_map_DelS W F (fun δ hδ => (hd δ hδ).2)
  · rw [← W.map_γ, ← W.map_φ, ← map_sub, ← map_sub, hc]
end Formalism.MainNotions.N.Ln34.UnivLinkPf
