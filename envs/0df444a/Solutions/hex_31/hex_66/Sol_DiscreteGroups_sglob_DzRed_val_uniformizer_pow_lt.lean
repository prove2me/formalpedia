-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.val_uniformizer_pow_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:32:50.07815+00:00
-- url     : https://prove2.me/submissions/55c503f2-4de2-4a58-bfdd-94dd7710a337

import Mathlib
import Definitions.hex_15.hex_a3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedSupp
import Definitions.hex_75.hex_0e.Def_Development_DiscreteGroups_GlobalIrreducibility_ValUniformizerPowLt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (k : ℕ) {y : K} (hy : valuation K y ≤ 1) :
    valuation K ((GLnLocal.uniformizer K : K) ^ (k + 1) * y) < 1 := by
  have hlt := GLnLocal.valuation_uniformizer_lt_one K
  rw [map_mul, map_pow]
  calc valuation K (GLnLocal.uniformizer K : K) ^ (k + 1) * valuation K y
      ≤ valuation K (GLnLocal.uniformizer K : K) ^ (k + 1) := mul_le_of_le_one_right' hy
    _ = valuation K (GLnLocal.uniformizer K : K) ^ k * valuation K (GLnLocal.uniformizer K : K) := pow_succ _ _
    _ ≤ valuation K (GLnLocal.uniformizer K : K) := mul_le_of_le_one_left' (pow_le_one' hlt.le k)
    _ < 1 := hlt
end DiscreteGroups.sglob.DzRed
