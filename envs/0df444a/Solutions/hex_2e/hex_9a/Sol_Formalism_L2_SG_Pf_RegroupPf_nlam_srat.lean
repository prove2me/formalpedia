-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.nlam_srat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:15:38.561028+00:00
-- url     : https://prove2.me/submissions/06f9bce3-08e9-4de3-847b-c9940777bb11

import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
import Theorems.hex_7f.hex_55.Thm_Formalism_L2_SG_Pf_nLamNfin_holds
import Theorems.hex_eb.hex_b4.Thm_Formalism_L2_SG_Pf_nLamNinf_holds
import Theorems.hex_ab.hex_26.Thm_Formalism_L2_SG_TermOp_ratLink_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (w : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V) {x : X.B.I.GA}
    {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hx : RatLink X x n) (hn : n ∈ NLam Λ (lf D (X.Fu w))) :
    x ∈ Srat X w := by
  refine ⟨Formalism.L2.SG.TermOp.ratLink_mem X hx, Subgroup.subset_closure ⟨?_, ?_⟩⟩
  · have h1 := Formalism.L2.SG.Pf.nLamNinf_holds D X w Λ x n hx hn
    exact fun v => (h1 v).1
  · have h2 := Formalism.L2.SG.Pf.nLamNfin_holds D X w Λ x n hx hn
    exact ⟨h2.1, h2.2.1⟩
end Formalism.L2.SG.Pf.RegroupPf
