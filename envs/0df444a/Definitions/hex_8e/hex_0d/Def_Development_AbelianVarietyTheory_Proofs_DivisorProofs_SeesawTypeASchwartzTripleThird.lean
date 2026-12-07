-- Prove2me | Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleThird
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleThird
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:34:50.350478+00:00
-- url     : https://prove2.me/theorems/8e0d0f45-3476-5c6f-8ca5-f2a15ec5d66e
-- title:
--   Seesaw Type ASchwartz Triple Third
-- statement:
--   Definitions and structural lemmas for Seesaw Type ASchwartz Triple Third, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleThird.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_12.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwine
import Definitions.hex_ed.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
import Definitions.hex_6c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExists
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EvTame_pureA_add
import Theorems.hex_b1.hex_a9.Thm_GlobalTheory_XTermDecay_pureA_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
namespace GlobalTheory.ConeArchDecay
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.DiffDecay GlobalTheory.XTermDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def evAt {Y : Type} (e : ((κ → AF F) → ℂ) →ₗ[ℂ] (Y → ℂ)) (g : (κ → Af F) → ℂ) (y : Y) : SInf F κ →ₗ[ℂ] ℂ where
  toFun h := e (pureA F h g) y
  map_add' h h' := by
    have : pureA F (h + h' : SInf F κ) g = pureA F h g + pureA F h' g := GlobalTheory.XTermDecay.pureA_add _ _ _
    rw [this, map_add, Pi.add_apply]
  map_smul' c h := by
    have : pureA F (c • h : SInf F κ) g = c • pureA F h g := funext fun _ => mul_assoc _ _ _
    rw [this, map_smul, Pi.smul_apply, RingHom.id_apply]
end GlobalTheory.ConeArchDecay
end


