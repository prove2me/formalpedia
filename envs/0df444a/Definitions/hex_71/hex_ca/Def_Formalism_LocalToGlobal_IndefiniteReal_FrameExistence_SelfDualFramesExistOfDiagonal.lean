-- Prove2me | Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:30:02.079391+00:00
-- url     : https://prove2.me/theorems/71cab186-97f8-56cf-a4a5-b27e85329ce3
-- title:
--   Self Dual Frames Exist Of Diagonal
-- statement:
--   Definitions and structural lemmas for Self Dual Frames Exist Of Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/SelfDualFramesExistOfDiagonal.lean

import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open scoped TensorProduct
namespace Formalism.IndefR.Seed.FrmP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def coordMap (V : HSp D) : (Fin V.rank → D.host.E) →ₗ[𝓞 D.host.E] V.V :=
  (V.frame.equivFun.symm.toLinearMap).restrictScalars (𝓞 D.host.E)
def coordL (V : HSp D) : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E) := V.L0.comap (coordMap V)
variable (D) in

def SDFramesExist : Prop :=
  ∃ (ΛY : ∀ j, Submodule (𝓞 D.host.E) (Fin (Yc D j).rank → D.host.E))
    (ΛX : Submodule (𝓞 D.host.E) (Fin D.sp.X'.rank → D.host.E))
    (ΛV : ∀ i, Submodule (𝓞 D.host.E) (Fin (Vc D i).rank → D.host.E))
    (ΛW : ∀ i, Submodule (𝓞 D.host.E) (Fin (Wc D i).rank → D.host.E))
    (βY : ∀ j, GL (Fin (Yc D j).rank) (EAf D)) (βX : GL (Fin D.sp.X'.rank) (EAf D))
    (βV : ∀ i, GL (Fin (Vc D i).rank) (EAf D)) (βW : ∀ i, GL (Fin (Wc D i).rank) (EAf D)),
    Seed.Frm.SDFrames ΛY ΛX ΛV ΛW βY βX βV βW
end Formalism.IndefR.Seed.FrmP


