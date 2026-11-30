-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.pullback_free_of_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:35:43.002218+00:00
-- url     : https://prove2.me/submissions/f8d78e68-05f4-4550-9d79-303537fd8d05

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Theorems.hex_9d.hex_d3.Thm_Formalism_MainNotions_WachCoordinates_Br_linIndep_of_mutual
import Theorems.hex_c4.hex_38.Thm_Formalism_MainNotions_WachCoordinates_Br_Pp_ne_zero
import Theorems.hex_9b.hex_80.Thm_Formalism_MainNotions_WachCoordinates_Br_pull_mutual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}
variable {O' : Type} [CommRing O'] {B' : Formalism.ExponentWindows.E.Base O'} {n' : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O') V]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution [IsDomain O'] (L : Formalism.ExponentWindows.E.Lat B' n' V) (hp : ∀ s, B'.p s ≠ 0) {r : ℕ}
    (hfree : ∀ i, ∃ e : Fin r → V, LinearIndependent (PowerSeries O') e ∧
      Submodule.span (PowerSeries O') (Set.range e) = L.N i)
    (m h : ZMod n' → ℕ) (hM : ∀ i, L.P5M i (m i)) (hh : ∀ i, L.FrobeniusCobounded i (h i)) (c : ZMod n') (k : ℕ) :
    L.PullFree c k := by
  obtain ⟨e, -, he⟩ := hfree c
  obtain ⟨e', hli, he'⟩ := hfree (c + ((k : ℕ) : ZMod n'))
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := pull_mutual L m h hM hh c e he k
  refine ⟨r, e, he, linIndep_of_mutual e' _ hli (Pp_ne_zero hp hα) (Pp_ne_zero hp hβ)
    (fun a => by rw [he']; exact h1 a)
    (fun l => h2 _ (by rw [← he']; exact Submodule.subset_span ⟨l, rfl⟩))⟩
end Formalism.MainNotions.WachCoordinates.Br
