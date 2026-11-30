-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatChart.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:21:03.872618+00:00
-- url     : https://prove2.me/submissions/b8e9f1f1-8cb9-4b69-8854-da8b626814bb

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_52.hex_27.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembershipStatement
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOne
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatChart
open GlobalTheory.CompanionTheory.Ar.ChartTie (unitAt_of_mul smul_mem_lat coord_mem exists_coords frame_mem)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {R : Subring Ω} {T : Set (Cpt ξ)}
namespace GlobalTheory.CompanionTheory.Ar.Num.LatChart
theorem _root_.solution
    (hprime : ∀ P : Ideal R, P.IsPrime → ∃ q ∈ T, ∀ s : R, s ∉ P ↔ unitAt ξ q (s : Ω))
    (hbasic : ∀ q ∈ T, ∀ V : X.Opens, q.1 ∈ V →
      ∃ f ∈ R, unitAt ξ q f ∧ ∀ q' ∈ T, unitAt ξ q' f → q'.1 ∈ V)
    (Q : X.Opens → Prop) (hQ : ∀ q ∈ T, ∃ V : X.Opens, q.1 ∈ V ∧ Q V) :
    ∃ (k : ℕ) (f g : Fin k → Ω), (∀ l, f l ∈ R) ∧ (∀ l, g l ∈ R) ∧ ∑ l, g l * f l = 1 ∧
      ∀ l, ∃ V : X.Opens, Q V ∧ ∀ q ∈ T, unitAt ξ q (f l) → q.1 ∈ V := by
  classical
  let S : Set R := {f | ∃ V : X.Opens, Q V ∧ ∀ q ∈ T, unitAt ξ q (f : Ω) → q.1 ∈ V}
  have htop : Ideal.span S = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨q, hq, hu⟩ := hprime m hm.isPrime
    obtain ⟨V, hqV, hQV⟩ := hQ q hq
    obtain ⟨f, hf, hfu, hfV⟩ := hbasic q hq V hqV
    exact (hu ⟨f, hf⟩).2 hfu (hle (Ideal.subset_span ⟨V, hQV, hfV⟩))
  obtain ⟨s, hsT, hs⟩ := (Ideal.span_eq_top_iff_finite S).1 htop
  let e := s.equivFin
  have h1 : (1 : R) ∈ Ideal.span (Set.range fun l : Fin s.card => ((e.symm l : s) : R)) := by
    have hr : (Set.range fun l : Fin s.card => ((e.symm l : s) : R)) = (s : Set R) := by
      ext y
      constructor
      · rintro ⟨l, rfl⟩
        exact (e.symm l).2
      · intro hy
        exact ⟨e ⟨y, hy⟩, by simp⟩
    rw [hr, hs]
    trivial
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
  refine ⟨s.card, fun l => (((e.symm l : s) : R) : Ω), fun l => (g l : Ω), fun l => ((e.symm l : s) : R).2,
    fun l => (g l).2, ?_, fun l => hsT (e.symm l).2⟩
  have h2 := congrArg (Subtype.val) hg
  simpa using h2
end GlobalTheory.CompanionTheory.Ar.Num.LatChart
