-- Prove2me | solution 1 for GlobalTheory.SphericalOps.local_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:03:17.350619+00:00
-- url     : https://prove2.me/submissions/19542bd2-107b-467f-83a1-f82704c7d473

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_88.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegrableOnFundamentalDomainMulRight
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_47.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabelStatement
import Definitions.hex_9c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMulStatement
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHyperspecialDoubleCosetOfElementaryDivisorStatement
import Definitions.hex_c3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsInvHeckeElementSplitPlaceStatement
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_6b.hex_28.Thm_GlobalTheory_T_exists_hyperspecial_doubleCoset_of_elementaryDivisors
import Theorems.hex_35.hex_62.Thm_GlobalTheory_T_inert_place_hecke_double_cosets_inverse_reps_label
import Theorems.hex_63.hex_cf.Thm_GlobalTheory_T_involution_spherical_hecke_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphericalOps
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
  {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
open Formalism.IndefR.Bridge
variable {J L : Subgroup (GA D V)} {P : HeightOneSpectrum (𝓞 D.host.E)} {e f : Formalism.L2.Theta.AE D}
namespace GlobalTheory.SphericalOps
theorem _root_.solution (hu : RealUnif P) (h : IsPrimeIdem P e f) (hL : ∀ g, g ∈ L ↔ SuppF V f g)
    (hJ : ∀ g, SuppF V f g → (g ∈ (J : Set (GA D V)) ↔ g ∈ KsphC V ∅)) :
    (∃ ι : GA D V → GA D V, (∀ g ∈ L, ι g ∈ L) ∧ (∀ x ∈ L, ∀ y ∈ L, ι (x * y) = ι y * ι x) ∧
      (∀ x ∈ L, ι (ι x) = x) ∧ (∀ k ∈ (J ⊓ L) ⊓ L, ι k ∈ J ⊓ L) ∧
      ∀ g ∈ L, ∃ a ∈ (J ⊓ L) ⊓ L, ∃ b ∈ (J ⊓ L) ⊓ L, ι g = a * g * b) ∧
    (∀ g, SuppF V f g → ∃ R : Finset (GA D V), (∀ γ ∈ R, SuppF V f γ) ∧
      IsCosetRep V {k | k ∈ (J : Set (GA D V)) ∧ SuppF V f k} g R) ∧
    ∀ (ϖ ϖ' : 𝓞 D.host.E) (d : List ℤ) (g g' : GA D V), ϖ ∈ P.asIdeal → ϖ ∉ P.asIdeal ^ 2 → ϖ' ∈ P.asIdeal →
      ϖ' ∉ P.asIdeal ^ 2 → d.Pairwise (fun a b => b ≤ a) → SuppF V f g → SuppF V f g' →
      DivAt V e (ϖ : D.host.E) d g → DivAt V e (ϖ' : D.host.E) d g' →
      ∃ k₁ k₂ : (J ⊓ L : Subgroup (GA D V)), g' = (k₁ : GA D V) * g * k₂ := by
  have hK : {k | k ∈ (J : Set (GA D V)) ∧ SuppF V f k} = {k | k ∈ KsphC V ∅ ∧ SuppF V f k} :=
    Set.ext fun k => and_congr_left fun hk => hJ k hk
  have m1 : ∀ {a}, a ∈ KsphC V ∅ → SuppF V f a → a ∈ J ⊓ L := fun h1 h2 => ⟨(hJ _ h2).2 h1, (hL _).2 h2⟩
  have m2 : ∀ {a}, a ∈ KsphC V ∅ → SuppF V f a → a ∈ (J ⊓ L) ⊓ L := fun h1 h2 => ⟨m1 h1 h2, (hL _).2 h2⟩
  rw [hK]
  rcases id h with ⟨hs, rfl⟩ | ⟨rfl, -⟩
  · obtain ⟨⟨ι, i1, i2, i3, i4, i5⟩, hR, -⟩ := GlobalTheory.T.involution_spherical_hecke_anti V P e hs
    refine ⟨⟨ι, fun g hg => (hL _).2 (i1 g ((hL _).1 hg)), fun x hx y hy => i2 x y ((hL _).1 hx) ((hL _).1 hy),
      fun x hx => i3 x ((hL _).1 hx), fun k hk => ?_, fun g hg => ?_⟩, hR, ?_⟩
    · have := (hL _).1 hk.2
      exact m1 (i4 k ⟨(hJ k this).1 hk.1.1, this⟩) (i1 k this)
    · obtain ⟨a, ha, b, hb, e⟩ := i5 g ((hL _).1 hg)
      exact ⟨a, m2 ha.1 ha.2, b, m2 hb.1 hb.2, e⟩
    · intro ϖ ϖ' d g g' h1 h2 h3 h4 _ h5 h6 h7 h8
      obtain ⟨a, ha, b, hb, e⟩ := GlobalTheory.T.exists_hyperspecial_doubleCoset_of_elementaryDivisors V P e ϖ ϖ' d g g' hs h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨⟨a, m1 ha.1 ha.2⟩, ⟨b, m1 hb.1 hb.2⟩, e⟩
  · have key := GlobalTheory.T.inert_place_hecke_double_cosets_inverse_reps_label V P f h hu
    refine ⟨⟨fun g => g⁻¹, fun g hg => inv_mem hg, fun x _ y _ => mul_inv_rev x y, fun x _ => inv_inv x,
      fun k hk => inv_mem hk.1, fun g hg => ?_⟩, fun g hg => (key g hg).2.1, ?_⟩
    · obtain ⟨a, b, ha, ha', hb, hb', e⟩ := (key g ((hL _).1 hg)).1
      exact ⟨a, m2 ha ha', b, m2 hb hb', e⟩
    · intro ϖ ϖ' d g g' h1 h2 h3 h4 h5 h6 h7 h8 h9
      obtain ⟨a, b, ha, ha', hb, hb', e⟩ := (key g h6).2.2 ϖ ϖ' d g' h1 h2 h3 h4 h5 h7 h8 h9
      exact ⟨⟨a, m1 ha ha'⟩, ⟨b, m1 hb hb'⟩, e⟩
end GlobalTheory.SphericalOps
