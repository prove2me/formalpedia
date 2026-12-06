-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.runSplit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:49:21.484391+00:00
-- url     : https://prove2.me/submissions/aabca69e-7188-44a1-b3c5-ce658ad4ae83

import Mathlib
import Definitions.hex_df.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_BaseChangeIsobaricOf
import Definitions.hex_a4.hex_fc.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_Clause3Asc
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_a8.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_GalStepOfHyp
import Theorems.hex_dc.hex_40.Thm_PositivityTheory_Rg_BcB_F_csd_of
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution (hW : WeightEx) (h0 : RegPart) (h1 : Strings) (h2 : CuspCsd) (h3 : StringCsd) (h : PreSplit) : RunSplit := by
  intro E _ _ _ hE n hn π hπ S hS1
  obtain ⟨D, hD, hS, hI⟩ := h E hE n hn π hπ S hS1
  have hc := csd_of h0 h1 h2 h3 D (fun τ => (hW E n π hπ τ).imp fun lam h => hD.1 τ lam h) hD.2.2
  exact ⟨D.toDatum hc, ⟨hD.1, hD.2.1⟩, hS, fun w a b => by
    obtain ⟨_, b', hb, _⟩ := hI w a b
    exact ⟨b', hb⟩⟩
end PositivityTheory.Rg.BcB.F
