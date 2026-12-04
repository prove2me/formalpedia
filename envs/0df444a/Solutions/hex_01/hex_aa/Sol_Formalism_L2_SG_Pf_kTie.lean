-- Prove2me | solution 1 for Formalism.L2.SG.Pf.kTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:24:11.939663+00:00
-- url     : https://prove2.me/submissions/b7cd9576-40b9-46de-b412-b7fdf09cb8fa

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_61.hex_ff.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeWeylDS
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_74.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CdHaarScale
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Theorems.hex_ca.hex_78.Thm_Formalism_L2_SG_Pf_continuous_trAdd
import Theorems.hex_42.hex_3e.Thm_Formalism_L2_SG_Pf_kmat_eq
import Theorems.hex_8d.hex_80.Thm_Formalism_L2_SG_Pf_summable_op_fib
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {Y : Full X} (hF : FinX Y)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (u u' : D.what₂.Word) : KTie hF u u' := by
  intro hd hd' hE hA
  obtain ⟨K, hsum, hK⟩ := hE
  have hKm := kmat_eq hF hd hd' K hK
  have h1 : HasSum (fun s : TT Y u u' => aT hF u u' s) (tr (hF.shBij u) (hF.shBij u') K) :=
    hsum.map (trAdd (hF.shBij u) (hF.shBij u')) (continuous_trAdd _ _)
  let e := Equiv.sigmaFiberEquiv (fun s : TT Y u u' => s.toTerm)
  refine ⟨?_, ?_⟩
  · change HasSum (fun t => aR hF u u' t) (Kmat (sOf hF) u u')
    rw [hKm]
    have h2 := (e.hasSum_iff (f := fun s : TT Y u u' => aT hF u u' s)).2 h1
    refine h2.sigma fun t => ?_
    letI : Fintype {x : TT Y u u' // x.toTerm = t} := hF.fibFT t
    unfold aR
    exact hasSum_fintype _
  · change Summable fun t => ‖aR hF u u' t‖
    have hs := (e.summable_iff (f := fun s : TT Y u u' => ‖aT hF u u' s‖)).2 (summable_op_fib hF hA)
    have hs2 := (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).1 hs
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_) hs2.2
    letI : Fintype {x : TT Y u u' // x.toTerm = t} := hF.fibFT t
    rw [tsum_fintype]
    unfold aR
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rfl
end Formalism.L2.SG.Pf
