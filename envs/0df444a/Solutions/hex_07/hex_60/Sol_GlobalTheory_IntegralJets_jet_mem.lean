-- Prove2me | solution 1 for GlobalTheory.IntegralJets.jet_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:07:43.539598+00:00
-- url     : https://prove2.me/submissions/59de7480-b196-43f1-87bf-b1e526c36b8d

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_12.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_AlgChart
import Definitions.hex_80.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LocalResidues
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Theorems.hex_81.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Chart_aug_surj
import Theorems.hex_d4.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_elt_nil
import Theorems.hex_f2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_nil
import Theorems.hex_68.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_jetAug_alt
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.H1.SquareUnits
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IntegralJets
open Chart
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {g : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin g) m) ⟶ G}
namespace GlobalTheory.IntegralJets
theorem _root_.solution [IsLocalRing R] (hx : IsUnivChart G g x) (n : ℕ) (O : G.left.Opens)
    (hO : (η[G]).left (closedPoint R) ∈ O) (p : (sp (R₀ := R) (JetR R (Fin g) n)).left) : (x n).left p ∈ O := by
  let q := jetAug R (Fin g) n
  have hq : Function.Surjective q := aug_surj q
  have hker : RingHom.ker q.toRingHom ≤ p.asIdeal := fun a ha => by
    obtain ⟨m, hm⟩ := elt_nil _ (ker_jetAug_nil (R := R) (Fin g) n) a ha
    exact p.isPrime.mem_of_pow_mem m (by rw [hm]; exact zero_mem _)
  have := p.isPrime
  have hprime : (p.asIdeal.map q.toRingHom).IsPrime := Ideal.map_isPrime_of_surjective hq hker
  let p₀ : ↥(Spec (CommRingCat.of R)) := (⟨p.asIdeal.map q.toRingHom, hprime⟩ : PrimeSpectrum R)
  have hp : (Spec.map (CommRingCat.ofHom q.toRingHom)).base p₀ = p := by
    apply PrimeSpectrum.ext
    change Ideal.comap q.toRingHom (Ideal.map q.toRingHom p.asIdeal) = p.asIdeal
    rw [Ideal.comap_map_of_surjective' q.toRingHom hq, sup_eq_left.mpr hker]
  have h0 : spMap q ≫ x n = toUnit _ ≫ η[G] := spMap_jetAug_alt hx n
  have e := congrArg (fun y : sp R ⟶ G => y.left.base p₀) h0
  simp only [Over.comp_left, spMap_left, Scheme.Hom.comp_apply] at e
  rw [← hp]
  refine (congrArg (· ∈ O) e).mpr ?_
  exact ((IsLocalRing.specializes_closedPoint (R := R) ((toUnit (sp (R₀ := R) R)).left p₀)).map
    (η[G]).left.continuous).mem_open O.isOpen hO
end GlobalTheory.IntegralJets
