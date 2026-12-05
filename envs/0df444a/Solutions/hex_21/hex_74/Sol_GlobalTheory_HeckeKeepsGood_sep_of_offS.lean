-- Prove2me | solution 1 for GlobalTheory.HeckeKeepsGood.sep_of_offS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:09.756177+00:00
-- url     : https://prove2.me/submissions/2a068f4f-e202-4bf8-98e4-55498ba1a3e1

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_65.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalOperatorCommuteLevelFiniteGroup
import Theorems.hex_ed.hex_69.Thm_GlobalTheory_HeckeKeepsGood_not_mem_of_offS
import Theorems.hex_49.hex_c3.Thm_GlobalTheory_HeckeKeepsGood_mem_of_typePlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeKeepsGood
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.GoodReductionModelReading
variable {D : D7}
namespace GlobalTheory.HeckeKeepsGood
theorem _root_.solution {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))} (hSb : IsBadSet D Sb)
    {P : HeightOneSpectrum (𝓞 D.host.E)} (hP : OffS D Sb P)
    {pb : Fin 2 → 𝓞 D.host.E} {Pg : Finset (Formalism.L2.DIV.Pl D.host.E)}
    (h : IsTypePlaces D.host.g pb Pg) {PP : Formalism.L2.DIV.Pl D.host.E} (hPP : PP ∈ Pg) :
    PP ≠ P ∧ ¬ IsConjPl PP P := by
  have h1 := not_mem_of_offS hSb hP
  have h2 := mem_of_typePlace h hPP
  refine ⟨fun e => h1 (e ▸ h2), fun hc => ?_⟩
  obtain ⟨c, hc, e⟩ := hc _ h2
  have : c = ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) := by
    apply RingOfIntegers.coe_injective
    rw [map_natCast]
    refine e.trans ?_
    rw [show (((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) : D.host.E) = ((D.host.g 0 * D.host.g 1 : ℕ) : D.host.E) from
      map_natCast (algebraMap (𝓞 D.host.E) D.host.E) _, star_natCast]
  exact h1 (this ▸ hc)
end GlobalTheory.HeckeKeepsGood
