-- Prove2me | solution 1 for GlobalTheory.KStabBridge.mem_latHat_iff_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:30:10.917479+00:00
-- url     : https://prove2.me/submissions/d61eba3a-f4ba-4d10-9651-0aecd7f5598b

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Theorems.hex_27.hex_f8.Thm_GlobalTheory_KStabBridge_fin_mem_latHat
import Theorems.hex_0c.hex_6f.Thm_GlobalTheory_KStabBridge_exists_lift_latV
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_4c.hex_bd.Thm_GlobalTheory_VacInert_parts_ext
import Theorems.hex_11.hex_94.Thm_GlobalTheory_VacStabFixed_parts_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KStabBridge
open scoped Matrix
variable {D : D7}
namespace GlobalTheory.KStabBridge
theorem _root_.solution (S : HSp D) (L : Lat S) (v : Pl D) (z : Fin S.rank → Af D.host.F ⊗[D.host.F] D.host.E)
    (hz : (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) • z = z) (y : Fin S.rank → AE D)
    (h1 : ∀ i, infPart D (y i) = 0) (h2 : ∀ i, finPart D (y i) = z i) :
    z ∈ latHat D.host.F D.host.E (L : Set (Fin S.rank → D.host.E)) ↔ y ∈ latV S L (· = v) := by
  constructor
  · intro hzL
    obtain ⟨y', hy', h1', h2'⟩ := exists_lift_latV S L v hzL
    have : y' = y := funext fun i => GlobalTheory.VacStabFixed.parts_ext (by rw [h1', h1])
      (by rw [h2', h2]; exact congrFun hz i)
    rwa [← this]
  · intro hy
    have := fin_mem_latHat S L _ hy
    convert this using 1
    funext i; exact (h2 i).symm
end GlobalTheory.KStabBridge
