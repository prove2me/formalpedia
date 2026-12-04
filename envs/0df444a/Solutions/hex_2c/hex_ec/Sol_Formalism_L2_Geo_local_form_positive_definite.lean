-- Prove2me | solution 1 for Formalism.L2.Geo.local_form_positive_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:47:17.153153+00:00
-- url     : https://prove2.me/submissions/09e1f909-73a3-41ab-8d03-0bd81f535d2d

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_d4.hex_53.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsB
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Theorems.hex_9e.hex_d9.Thm_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_beK_int
import Theorems.hex_c0.hex_7a.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_be_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
open Formalism Formalism.L2 Formalism.L2.Geo
variable (D : D7)
namespace Formalism.L2.Geo
theorem _root_.solution (r j p : ℕ) {Z : (loc2 D r j p).Mdl} (y : (loc2 D r j p).Pt Z) (n : ℕ)
    (b : Module.Basis (Fin n) ℤ ((loc2 D r j p).Ylat y)) (x : Fin n → ℝ) :
    x ≠ 0 → 0 < ∑ i, ∑ k, x i * x k * (loc2 D r j p).be y (b i) (b k) :=
  fun hx => pd_of_int ((loc2 D r j p).be y) ((loc2 D r j p).be_symm y)
    (fun a a' => beK_int D (rkB (rho2 r) y) a a') ((loc2 D r j p).be_pos y) b x hx
end Formalism.L2.Geo
