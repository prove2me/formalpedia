-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.rI_le_rF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:55.756868+00:00
-- url     : https://prove2.me/submissions/f86ed8c2-0a0e-48a4-bb6e-d9000db9f468

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_0e.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankEqOneOfBijective
import Theorems.hex_ff.hex_0e.Thm_Formalism_MainNotions_WachCoordinates_Br_hmax_eq
import Theorems.hex_c8.hex_a6.Thm_Formalism_MainNotions_WachCoordinates_Br_cH_eq
import Theorems.hex_66.hex_c5.Thm_Formalism_MainNotions_WachCoordinates_Br_le_floor_add
import Theorems.hex_02.hex_70.Thm_Formalism_MainNotions_WachCoordinates_Br_sI_le_Hmax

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
    {I : BaseId W} {T₁ T₂ : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution {Cc : ℝ} (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hR : Formalism.MainNotions.LiftingTheory.coreWR W Cc)
    (hS : Formalism.MainNotions.LiftingTheory.coreWX W) (F : LatHom T₁.L T₂.L) (Mi hi : ZMod n → ℕ)
    (hF : Formalism.MainNotions.LiftingTheory.Sur W F) (hJ : Formalism.MainNotions.LiftingTheory.JumpsLet W T₁ Mi hi) (i : ZMod n) :
    Formalism.MainNotions.LiftingTheory.rI W F i ≤ rF PD.p n (Mi + hi) i := by
  obtain ⟨h1, -, h3, -⟩ := hR hA T₁ T₂ F Mi hi hF hJ i
  have h4 := sI_le_Hmax hA.2.1 hS F Mi hi hF hJ i
  rw [cH_eq] at h1 h3
  rw [hmax_eq] at h4
  unfold rF
  refine le_floor_add PD.p _ (Formalism.MainNotions.LiftingTheory.sI W F i) _ _ _ h3 h4 ?_
  refine le_of_le_of_eq h1 ?_
  unfold sBd
  refine tsum_congr fun a => ?_
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  rfl
end Formalism.MainNotions.WachCoordinates.Br
