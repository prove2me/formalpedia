-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Deg.integral_congA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:02:46.244614+00:00
-- url     : https://prove2.me/submissions/5fd7f14b-3005-40de-a043-3f33fbb8bf5a

import Mathlib
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_31.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_DetLift
import Definitions.hex_b3.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCoefficientCongruencePullback
import Theorems.hex_7b.hex_c1.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Deg_integral_comp_of_covol
import Theorems.hex_77.hex_2f.Thm_Formalism_IndefR_Eqv_ae_facts
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_MixModel_continuous_adj
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_5d.hex_be.Thm_GlobalTheory_MixModel_rat_conjTranspose
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_TowerRestrict_lattice_Mx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Deg
variable {D : D7}
namespace GlobalTheory.CompanionTheory.WeilSiegel.Deg
theorem _root_.solution {r : ℕ} {lam : Measure (hermA D r)} {𝓖 : Set (hermA D r)}
    (hl : IsCovolOneH lam 𝓖) (a : Matrix (Fin r) (Fin r) D.host.E) (ha : a.det ≠ 0)
    (g : hermA D r → ℂ) :
    ∫ b, g (congA (rat a) (rat a⁻¹) (rat_mul_inv a ha) (rat_inv_mul a ha) b) ∂lam = ∫ b, g b ∂lam := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.TowerRestrict.lattice_Mx D r r
  haveI : BorelSpace (Mx D r r) := ⟨rfl⟩
  haveI : IsTopologicalRing (AE D) := (Formalism.IndefR.Eqv.ae_facts D).1
  haveI i6 : DiscreteTopology (ratMx D r r) := i5
  haveI i7 : SecondCountableTopology (ratMx D r r) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : Countable (ratMx D r r) := TopologicalSpace.separableSpace_iff_countable.1
    (TopologicalSpace.SecondCountableTopology.to_separableSpace)
  haveI i8 : SecondCountableTopology (hermA D r) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI i9 : BorelSpace (hermA D r) := Subtype.borelSpace _
  have hcl : IsClosed ((hermA D r : AddSubgroup (Mx D r r)) : Set (Mx D r r)) :=
    isClosed_eq continuous_adj continuous_id
  haveI : LocallyCompactSpace (hermA D r) := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : Countable (ratHerm D r) := by
    let f : ratHerm D r → ratMx D r r := fun x => ⟨x.1.1, x.2⟩
    have hf : Function.Injective f := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : ratMx D r r => z.1) h))
    exact hf.countable
  obtain ⟨hH, hF, h1⟩ := hl
  have hcont : ∀ A : Mx D r r, Continuous (fun b : hermA D r => A ⬝ b.1 ⬝ adj A) := fun A =>
    (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const
  have hrat : ∀ (c : Matrix (Fin r) (Fin r) D.host.E) (γ : hermA D r), γ ∈ ratHerm D r →
      rat c ⬝ γ.1 ⬝ adj (rat c) ∈ ratMx D r r := by
    rintro c ⟨_, _⟩ ⟨γ, rfl⟩
    refine ⟨c * γ * cᴴ, ?_⟩
    show rat (c * γ * cᴴ) = _
    rw [rat_mul, rat_mul, rat_conjTranspose]
    rfl
  exact integral_comp_of_covol (ratHerm D r) lam 𝓖 hF h1
    (congA (rat a) (rat a⁻¹) (rat_mul_inv a ha) (rat_inv_mul a ha))
    ((hcont _).subtype_mk _) ((hcont _).subtype_mk _)
    (fun γ hγ => hrat a γ hγ) (fun γ hγ => hrat a⁻¹ γ hγ) g
end GlobalTheory.CompanionTheory.WeilSiegel.Deg
