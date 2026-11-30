-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.Tools.grInj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:51.275473+00:00
-- url     : https://prove2.me/submissions/27c3fd4b-8d33-4f54-a6e0-a1566c35f950

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Theorems.hex_b3.hex_ad.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_inPN_one_of_gamma_sub
import Theorems.hex_8c.hex_fc.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_inPN_mono
import Theorems.hex_75.hex_6a.Thm_Formalism_MainNotions_WachCoordinates_Br_finrank_one_of_bij
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
open Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.CrystallineLiftingInputs.Tools
theorem _root_.solution [IsDomain O] (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hp : Nat.Prime PD.p)
    (hχ : Formalism.MainNotions.LiftingTheory.CaseA W → ∀ N : ℕ, 0 < N → (((W.χΓ W.gam) ^ N : Oˣ) : O) ≠ 1) : GrInj W := by
  intro hA T hT K h hh1 hγ
  refine ⟨0, ?_⟩
  rw [pow_zero, one_smul]
  obtain ⟨hR, hmod⟩ := (h9 T hT hA.2.1 hA.2.2).2.2 (finrank_one_of_bij hA.1)
  have key : ∀ k, 1 ≤ k → k ≤ K → InPN W T k h := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base => intro _; exact hh1
    | succ k hk ih =>
      intro hkK
      obtain ⟨x, hx, hxΔ, hxe⟩ := ih (by omega)
      have hk' : InPN W T (k + 1) (W.γ T (W.π₀ ^ k • x) - W.π₀ ^ k • x) := by
        rw [← hxe]; exact inPN_mono hR hγ hkK
      obtain ⟨x₁, hx₁, hx₁Δ, hx₁e⟩ := inPN_one_of_gamma_sub hR hmod hp hA.2.2 (hχ hA) k hk x ⟨hx, hxΔ⟩ hk'
      exact ⟨x₁, hx₁, hx₁Δ, by rw [hxe, hx₁e, smul_smul, ← pow_add]⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact inPN_mono hR hh1 (Nat.zero_le 1)
  · exact key K hK le_rfl
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
