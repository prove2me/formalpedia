-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.ker_localChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:59.653147+00:00
-- url     : https://prove2.me/submissions/bf29d709-d782-49f3-ad2b-4b246ccd27ea

import Mathlib
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory WithZero
  GroundTheory.LocalField IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar continuous_localChar)
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution :
    (localChar χ v).ker = (χ.localComponent v : (v.adicCompletion K)ˣ →* Circle).ker := by
  ext a
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← Units.val_eq_one, coe_localChar]
  exact Circle.coe_eq_one
end GroundTheory.Global.HeckeCharacter
