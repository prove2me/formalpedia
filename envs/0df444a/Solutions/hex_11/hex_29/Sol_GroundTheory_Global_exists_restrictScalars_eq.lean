-- Prove2me | solution 1 for GroundTheory.Global.exists_restrictScalars_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:35:18.719848+00:00
-- url     : https://prove2.me/submissions/9787f642-d997-40d8-beb5-72ef518b3743

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_f1.hex_da.Def_GroundTheory_GlobalFields_Artin_GammaInduction
import Definitions.hex_88.hex_af.Def_GroundTheory_GlobalFields_Artin_Places
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Theorems.hex_15.hex_b4.Thm_GroundTheory_Global_localToGlobal_restrictScalars
import Theorems.hex_2f.hex_99.Thm_GroundTheory_Global_localToGlobal_injective
import Theorems.hex_50.hex_4e.Thm_GroundTheory_Global_Artin_fixedFieldMulEquiv_smul_ideal
import Theorems.hex_dd.hex_bd.Thm_GroundTheory_Global_localToGlobal_decompositionMulEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module IntermediateField
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
  (u : HeightOneSpectrum (𝓞 (fixedField H))) (w : HeightOneSpectrum (𝓞 L))
variable [u.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver u.asIdeal] [w.asIdeal.LiesOver v.asIdeal]
attribute [local instance] isScalarTower_adicCompletion
namespace GroundTheory.Global
theorem _root_.solution {T : Gal(w.adicCompletion L/v.adicCompletion K)}
    (hT : localToGlobal v w T ∈ H) :
    ∃ S : Gal(w.adicCompletion L/u.adicCompletion (fixedField H)),
      S.restrictScalars (v.adicCompletion K) = T := by
  set g : H := ⟨localToGlobal v w T, hT⟩
  have hg : fixedFieldMulEquiv H g ∈ MulAction.stabilizer Gal(L/fixedField H) w.asIdeal := by
    rw [MulAction.mem_stabilizer_iff, fixedFieldMulEquiv_smul_ideal]
    exact ((decompositionMulEquiv v w).symm T).2
  refine ⟨decompositionMulEquiv u w ⟨_, hg⟩, localToGlobal_injective v w ?_⟩
  rw [localToGlobal_restrictScalars H v u w, localToGlobal_decompositionMulEquiv]
  exact AlgEquiv.ext fun _ ↦ rfl
end GroundTheory.Global
