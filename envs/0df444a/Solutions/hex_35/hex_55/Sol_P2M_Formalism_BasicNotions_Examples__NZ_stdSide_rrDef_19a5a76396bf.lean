-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_stdSide_rrDef_19a5a76396bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:04.569231+00:00
-- url     : https://prove2.me/submissions/7c4a7002-08f6-4661-aab3-bee3838beec2

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
import Theorems.hex_78.hex_74.Thm_P2M_Formalism_BasicNotions_Examples__NZ_RRset_eq_831e03f9ee8f
import Theorems.hex_5a.hex_88.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rrDef_of_244669549706
import Theorems.hex_c2.hex_1e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stdSide_iota_172cc907bcaa
import Theorems.hex_4d.hex_09.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_mem_oB_7d0bd36c3d97

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable (D : D7) (c : CentralCharacterOne D) (hO : OFull D) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ EE)
include hO
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : (stdSide D c b).RRDef := by
  refine rrDef_of _ (_root_.Formalism.BasicNotions.Examples₂.NZ.stdH D.what₂.LL n).L (fun w y => ?_) rfl
  rw [RRset_eq _ rfl (by rw [stdSide_iota]; exact Function.injective_id), stdSide_iota]
  have e : (⇑(LinearMap.id : EE →ₗ[ℂ] EE)) '' ((stdSide D c b).Mtilde (D.what₂.muAt w)).carrier =
      (oB b (D.what₂.embLL.comp D.what₂.OtoLL)).carrier := Set.image_id _
  exact (iff_of_eq (congrArg (fun s => jB D.what₂.embLL b y ∈ s) e)).trans
    (jB_mem_oB D.what₂.embLL b D.what₂.OtoLL hO y)
end Formalism.BasicNotions.Examples₂.NZ
