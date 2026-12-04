-- Prove2me | Definitions.hex_91.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_TwPinned
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_TwPinned
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:15:43.999396+00:00
-- url     : https://prove2.me/theorems/91e4b320-9663-5850-bd90-a066f3f1aaf2
-- title:
--   Tw Pinned
-- statement:
--   Definitions and structural lemmas for Tw Pinned, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/TwPinned.lean

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {i : ℕ} {hi : i ≤ D.R.m} {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
  {S : StepLevel D.host.F D.host.E (sigD D) (gramN D i hi) T D.R.f bad}
def DetTie.Pinned (Hh : Formalism.L2.Herm.HermTied D) (Y : DetTie S) : Prop :=
  ∀ (x : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (y : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm),
    Matrix.GeneralLinearGroup.det (y : GL (Fin 1) (D.host.E ⊗[D.host.F] Formalism.L2.Herm.Af D.host.F)) =
      Matrix.GeneralLinearGroup.det (x : GL (Fin (D.R.N i)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) →
    Y.dt x = Hh.dt y
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {G : GAtP p}
def StepIn.TwPinned (Hh : Formalism.L2.Herm.HermTied D) (St : StepIn M i hi G) : Prop :=
  ∀ β, ∃ Y : DetTie (St.K β).lev, Y.Pinned Hh ∧ St.tw β = DetTw.ofChiD Y (cTw D i)
end Formalism.MainNotions.G.CmpJ
end


