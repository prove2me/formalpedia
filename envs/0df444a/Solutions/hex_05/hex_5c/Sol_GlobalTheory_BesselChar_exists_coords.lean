-- Prove2me | solution 1 for GlobalTheory.BesselChar.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:50:18.785042+00:00
-- url     : https://prove2.me/submissions/1db353e6-8326-43b4-89e1-84f0ce682cae

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_33.hex_ff.Thm_GlobalTheory_BesselChar_mem_NFlag_iff
import Theorems.hex_a9.hex_56.Thm_GlobalTheory_BesselChar_flagOrthogonalComplementEquations_mulVec_bessel_eq_zero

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
theorem _root_.solution (d : BesDat A B ι) (g : GA D B) (hg : g ∈ NFlag B d.e) :
    ∃ (T : Matrix (Fin d.ρ) (Fin d.ρ) (AE D)) (b : Fin d.ρ → AE D), StrictUp T ∧
      Formalism.L2.Theta.mt B g *ₘ d.e.map (incA D) = d.e.map (incA D) + d.e.map (incA D) *ₘ T ∧
      Formalism.L2.Theta.mt B g *ᵥ ratV d.z = ratV d.z + d.e.map (incA D) *ᵥ b := by
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := (mem_NFlag_iff B d.e d.e_iso.1 g).1 hg
  obtain ⟨b, hb⟩ := h2 _ (flagOrthogonalComplementEquations_mulVec_bessel_eq_zero d)
  exact ⟨T, b, hT, h1, hb⟩
end GlobalTheory.BesselChar
