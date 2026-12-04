-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.DetTie.Pinned.eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:44:47.28519+00:00
-- url     : https://prove2.me/submissions/7e77ac0c-2284-47f0-b658-3c59f6f94a4d

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_91.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_TwPinned

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {i : ℕ} {hi : i ≤ D.R.m} {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
  {S : StepLevel D.host.F D.host.E (sigD D) (gramN D i hi) T D.R.f bad}
namespace Formalism.MainNotions.G.CmpJ
namespace DetTie.Pinned
theorem _root_.solution {Hh : Formalism.L2.Herm.HermTied D} {Y Y' : DetTie S} (h : Y.Pinned Hh) (h' : Y'.Pinned Hh)
    (x : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (y : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm)
    (hy : Matrix.GeneralLinearGroup.det (y : GL (Fin 1) (D.host.E ⊗[D.host.F] Formalism.L2.Herm.Af D.host.F)) =
      Matrix.GeneralLinearGroup.det (x : GL (Fin (D.R.N i)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F))) :
    Y.dt x = Y'.dt x := (h x y hy).trans (h' x y hy).symm
end DetTie.Pinned
end Formalism.MainNotions.G.CmpJ
