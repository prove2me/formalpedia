-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_htupW_int_48b65c1f6133
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:07:37.834227+00:00
-- url     : https://prove2.me/submissions/720854c8-9b78-4af8-a078-79e9474fe857

import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
import Definitions.hex_ac.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevA
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ae.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsLat
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Theorems.hex_c1.hex_93.Thm_P2M_Formalism_BasicNotions_Examples__NZ_intP_smul_51b839ac937c
import Theorems.hex_67.hex_4a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_htenW_int_a637bc70d967
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (f : P.Xsp) (hf : f ∈ P.HtupW (L0 P)) : f ∈ intP P := by
  unfold Places.HtupW Places.tenV at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, hF, rfl⟩ := hx
    exact Subring.prod_mem _ fun v _ => htenW_int P v (F v) (hF v)
  | zero => exact Subring.zero_mem _
  | add a b _ _ ha hb => exact Subring.add_mem _ ha hb
  | smul o a _ ha => exact intP_smul P o ha
end Formalism.BasicNotions.Examples₂.NZ
