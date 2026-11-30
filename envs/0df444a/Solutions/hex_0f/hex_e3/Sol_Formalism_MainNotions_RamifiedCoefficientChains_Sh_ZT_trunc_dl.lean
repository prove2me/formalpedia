-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.trunc_dl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:51:15.302871+00:00
-- url     : https://prove2.me/submissions/752c16f4-6db0-4136-92d9-a345113feadf

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
import Theorems.hex_a5.hex_2b.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl__pow_aa4cda1a37c4
import Theorems.hex_8d.hex_08.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_sub
import Theorems.hex_a4.hex_24.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_smulA
import Theorems.hex_87.hex_47.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_smulO
import Theorems.hex_3d.hex_13.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_sum
import Theorems.hex_8a.hex_97.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_mem_A__of_p_pow_667f548a2de6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin TTool2 THor)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W} {T : LocLat G Qp LL O} (hR9 : R9 W T)
include hR9
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
theorem _root_.solution (hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0) {i : ZMod n} {j X σ : ℕ} {w z : W.DD T}
    (hw : InI W T i w) (ht : IsTrunc W T i j 1 X σ w z) : DL W T (i + (j : ZMod n)) z := by
  obtain ⟨c, r', s, hser, hrs, rfl⟩ := ht
  have hr : ∀ y, r' y ∈ W.AΔ := by
    intro y
    obtain ⟨⟨a, ha⟩, -⟩ := (hrs y).1
    rw [ha]
    exact Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ hR9.πΔ _)
  have hs : ∀ y, s y ∈ W.AΔ := by
    intro y
    refine Formalism.MainNotions.UnusedSlot80.SatW.mem_AΔ_of_p_pow W hO (eY PD.p y) ?_
    rw [(hrs y).2]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.natCast_mem _ _) _) (hr y)
  exact dl_sub W (dl_smulO W _ (dl_φpow W hw.1 j))
    (dl_sum W _ _ fun y _ => dl_smulA W (hs y) (dl_φpow W (hser.2.1 y).1 j))
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
