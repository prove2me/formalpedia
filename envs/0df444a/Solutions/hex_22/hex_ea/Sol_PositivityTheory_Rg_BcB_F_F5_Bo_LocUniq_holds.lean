-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F5.Bo.LocUniq_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:36:10.06599+00:00
-- url     : https://prove2.me/submissions/29ee42fe-7a39-49ba-88b3-91f68708ddac

import Definitions.hex_32.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinDiscNOf
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_be.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_LocUniq
import Theorems.hex_8b.hex_de.Thm_PositivityTheory_Rg_BcB_F_F5_Bo_LocalUniqueness_equiv_of_isLocCompGL
import Theorems.hex_88.hex_03.Thm_GlobalTheory_LocGL_IrrGL_of_eq_of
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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.DiscLocEx
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.F5.Bo
namespace PositivityTheory.Rg.BcB.F.F5.Bo
theorem _root_.solution : LocUniq := by
  intro E _ _ _ N V hV w σ σ' h h'
  obtain ⟨e⟩ := LocalUniqueness.equiv_of_isLocCompGL hV w σ σ' h h'
  exact GlobalTheory.LocGL.IrrGL.of_eq_of.2 ⟨e⟩
end PositivityTheory.Rg.BcB.F.F5.Bo
