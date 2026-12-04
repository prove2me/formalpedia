-- Prove2me | Definitions.hex_e4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineOneParameterHomomorphism
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineOneParameterHomomorphism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:29:11.006264+00:00
-- url     : https://prove2.me/theorems/e493eb38-eebb-5d70-8742-382f3b3eabe8
-- title:
--   Real Line One Parameter Homomorphism
-- statement:
--   Definitions and structural lemmas for Real Line One Parameter Homomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineOneParameterHomomorphism.lean

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormallyUnramifiedRingOfIntegersIffDifferentIdea
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.UnrEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def ideleAtF (v : HeightOneSpectrum (𝓞 F)) : (Fv F v)ˣ →* (AF F)ˣ :=
  Units.map
    { toFun := fun y => 1 - GlobalTheory.Doubling.inFin v 1 + GlobalTheory.Doubling.inFin v y
      map_one' := sub_add_cancel _ _
      map_mul' := fun a b => by
        have h1 := GlobalTheory.Doubling.inFin_mul v 1 1
        have h2 := GlobalTheory.Doubling.inFin_mul v a 1
        have h3 := GlobalTheory.Doubling.inFin_mul v 1 b
        rw [mul_one] at h1 h2
        rw [one_mul] at h3
        rw [GlobalTheory.Doubling.inFin_mul]
        linear_combination h1 - h2 - h3 }
end GlobalTheory.UnrEuler


