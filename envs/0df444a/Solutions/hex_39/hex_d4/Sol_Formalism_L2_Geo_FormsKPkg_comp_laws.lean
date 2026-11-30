-- Prove2me | solution 1 for Formalism.L2.Geo.FormsKPkg.comp_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:37:15.675531+00:00
-- url     : https://prove2.me/submissions/344a7edb-c158-477a-979e-47453d4a68d4

import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_c1.hex_4e.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_FormData
import Definitions.hex_9e.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_FormsK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
attribute [instance] FormsKPkg.grpHb FormsKPkg.act FormsKPkg.cmpKFin
open Formalism.L2.Geo.FormsKPkg
variable {F : ShimFam D G Lev} (P : FormsKPkg F)
namespace Formalism.L2.Geo.FormsKPkg
theorem _root_.solution (j : ℕ) :
    (∀ x : P.fs.cuspF j, ∑ c, P.prC j c x = x) ∧
    (∀ c d (x : P.fs.cuspF j), c ≠ d → P.prC j c (P.prC j d x) = 0) ∧
    (∀ la (y : P.fs.Pt j la) (x : P.fs.cuspF j),
      (P.toFormData j).sn la y (P.prC j (P.cmpPt j la y) x : P.fs.Forms j) = (P.toFormData j).sn la y x) ∧
    (∀ la (y : P.fs.Pt j la) c (x : P.fs.cuspF j), c ≠ P.cmpPt j la y →
      (P.toFormData j).sn la y (P.prC j c x : P.fs.Forms j) = 0) ∧
    (∀ v c d (f g : P.fs.cuspF j), c ≠ d →
      (P.toFormData j).ip v (P.prC j c f : P.fs.Forms j) (P.prC j d g : P.fs.Forms j) = 0) := by
  refine ⟨P.prC_sum j, P.prC_orth j, fun la y x => ?_, fun la y c x hc => ?_, fun v c d f g h => P.ip_prC j _ c d f g h⟩
  · show expV _ _ = expV _ _
    rw [P.vAt_prC_self]
  · show expV _ _ = 0
    rw [P.vAt_prC_ne j la y c x hc, expV_top]
end Formalism.L2.Geo.FormsKPkg
