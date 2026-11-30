-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.complete_OL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:23:47.783422+00:00
-- url     : https://prove2.me/submissions/f53d12de-3371-4022-b016-7a7bced658ba

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Theorems.hex_64.hex_86.Thm_Formalism_MainNotions_WachCoordinates_Br_precomplete_pi
import Theorems.hex_2b.hex_62.Thm_Formalism_MainNotions_WachCoordinates_Br_precomplete_of_surj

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
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (LL : FinExt l) :
    IsAdicComplete (Ideal.span {((l : ℕ) : ↥(OL LL))}) ↥(OL LL) := by
  have hfd : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hfin : Module.Finite ℤ_[l] ↥(OL LL) :=
    IsIntegralClosure.finite ℤ_[l] ℚ_[l] ↥LL.1 ↥(integralClosure ℤ_[l] ↥LL.1)
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' ℤ_[l] ↥(OL LL)
  have h1 : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[l]) (Fin k → ℤ_[l]) := precomplete_pi _ k
  have h2 : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[l]) ↥(OL LL) := precomplete_of_surj _ f hf
  have h3 : IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[l]) ↥(OL LL) := { }
  have h4 := (IsAdicComplete.map_algebraMap_iff (S := ↥(OL LL)) (IsLocalRing.maximalIdeal ℤ_[l]) ↥(OL LL)).2 h3
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast] at h4
  exact h4
end Formalism.MainNotions.WachCoordinates.Br
