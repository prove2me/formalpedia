-- Prove2me | solution 1 for GlobalTheory.BesselChar.besChar_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:17.471485+00:00
-- url     : https://prove2.me/submissions/8331202a-9eca-4c74-a849-a8bd9460a62b

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_59.hex_dd.Thm_GlobalTheory_BesselChar_exists_leftInv
import Theorems.hex_d4.hex_7a.Thm_GlobalTheory_BesselChar_continuous_coordSum
import Theorems.hex_fb.hex_3e.Thm_GlobalTheory_BesselChar_besChar_formula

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
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsCharAF D.host.F ψ) (d : BesDat A B ι) :
    Continuous fun n : NFlag B d.e => besChar ψ d (n : GA D B) := by
  obtain ⟨L, hL⟩ := exists_leftInv d.e d.e_iso.1
  have : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
  have ht : Continuous (Algebra.trace (AF D.host.F) (AE D)) := IsModuleTopology.continuous_of_linearMap _
  have hm0 : Continuous (fun k : GA D B => Formalism.L2.Theta.mt B k) := Units.continuous_val.comp continuous_subtype_val
  have := hψ.1.comp (ht.comp ((continuous_coordSum (fun i => incA D (d.c i))
    (L.map (incA D)) (d.e.map (incA D)) (ratV d.z)).comp (hm0.comp (continuous_subtype_val (p := (· ∈ NFlag B d.e))))))
  exact this.congr fun n => (besChar_formula ψ d L hL n n.2).symm
end GlobalTheory.BesselChar
