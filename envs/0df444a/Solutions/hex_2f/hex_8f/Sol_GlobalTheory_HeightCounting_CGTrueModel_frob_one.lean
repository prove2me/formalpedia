-- Prove2me | solution 1 for GlobalTheory.HeightCounting.CGTrueModel.frob_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:04:47.561486+00:00
-- url     : https://prove2.me/submissions/d3f18392-daef-4d45-9ac9-de9a51aa0207

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_6f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExists
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotNonemptyZero
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_46.hex_ff.Thm_GlobalTheory_CuspRep_CGu_ofChar_equivChar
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
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.CGTrueModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.CuspRep NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} {T : GlobalTheory.RowTie.WDTie D.nd D.naut}
namespace GlobalTheory.HeightCounting.CGTrueModel
theorem _root_.solution (C : CGTrue hL D T) (π : D.naut.CG 1) (w)
    (hu : haveI := host_isCMField D.host; (CGu.equivChar _ (C.e 1 π)).1.UnrAt w) :
    haveI := host_isCMField D.host
    D.naut.unr (D.naut.locG π w) ∧
      D.naut.frobEig (D.naut.locG π w) = {((((CGu.equivChar _ (C.e 1 π)).1.val w)⁻¹ : ℂˣ) : ℂ)} := by
  have := host_isCMField D.host
  have h1 := locPar_unr hL _ (D.nd.plOm.2 w) hu
  rw [CGu.ofChar_equivChar] at h1
  have h2 : D.naut.unr (D.naut.locG π w) := by rw [T.unr, C.loc]; exact h1.1
  exact ⟨h2, by rw [T.frobEig _ _ h2, C.loc]; exact h1.2⟩
end GlobalTheory.HeightCounting.CGTrueModel
