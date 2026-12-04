-- Prove2me | solution 1 for GlobalTheory.BesselChar.besChar_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:21:30.900664+00:00
-- url     : https://prove2.me/submissions/844d19d1-e683-44b9-b0bb-41d1de21f058

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_59.hex_dd.Thm_GlobalTheory_BesselChar_exists_leftInv
import Theorems.hex_99.hex_98.Thm_GlobalTheory_BesselChar_coordSum_map
import Theorems.hex_fb.hex_3e.Thm_GlobalTheory_BesselChar_besChar_formula
import Theorems.hex_15.hex_19.Thm_GlobalTheory_BesselChar_trace_incA
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {D : D7}
local infixl:70 " *ₘ " => HMul.hMul
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.BesselChar
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsCharAF D.host.F ψ) (d : BesDat A B ι) (g : GA D B)
    (hg : g ∈ NFlag B d.e) (hq : g ∈ GQ B) : besChar ψ d g = 1 := by
  obtain ⟨L, hL⟩ := exists_leftInv d.e d.e_iso.1
  obtain ⟨γ, -, hγ⟩ := hq
  have hm : Formalism.L2.Theta.mt B g = (γ : Matrix (Fin B.rank) (Fin B.rank) D.host.E).map (incA D) :=
    (congrArg Units.val hγ).symm
  rw [besChar_formula ψ d L hL g hg, hm]
  unfold ratV
  rw [coordSum_map, trace_incA]
  exact hψ.2.2.1 _
end GlobalTheory.BesselChar
