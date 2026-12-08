-- Prove2me | solution 1 for GlobalTheory.FlatUnip.grpAt_of_suppAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:02:30.299636+00:00
-- url     : https://prove2.me/submissions/e7bb1430-2119-42d9-ba8d-f09336d79be2

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_07.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFlatMapLocalUnipotentTranslationLaw
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
noncomputable section
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatUnip
variable {D : D7}
namespace GlobalTheory.FlatUnip
theorem _root_.solution {e : AE D} (he : IsSplitIdem D e) {S : HSp D} {g : GA D S} (hg : SuppAt e S g) :
    g ∈ GlobalTheory.FinPl.grpAt S (fun _ => True) := by
  obtain ⟨-, -, v, ε, ⟨α, rfl, -⟩, hε⟩ := he
  rw [GlobalTheory.FinPl.grpAt, GlobalTheory.FinPl.congGrp, MonoidHom.mem_ker]
  ext i j
  change Ideal.Quotient.mk _ (mt S g i j) = (1 : Matrix (Fin S.rank) (Fin S.rank) _) i j
  rw [← Matrix.map_one (Ideal.Quotient.mk (GlobalTheory.FinPl.idAt D fun _ => True)) (map_zero _) (map_one _), Matrix.map_apply,
    Ideal.Quotient.eq]
  refine ⟨?_, Ideal.mem_iInf.2 fun w => (w.2 trivial).elim⟩
  change infPart D ((mt S g - 1) i j) = 0
  rw [← hg i j, map_mul, hε]
  have : infPart D (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 α)) = 0 := TensorProduct.zero_tmul _ _
  rw [this, zero_mul]
end GlobalTheory.FlatUnip
