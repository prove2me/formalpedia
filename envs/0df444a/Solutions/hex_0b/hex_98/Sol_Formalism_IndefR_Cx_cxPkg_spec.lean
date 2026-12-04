-- Prove2me | solution 1 for Formalism.IndefR.Cx.cxPkg_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:07:42.197559+00:00
-- url     : https://prove2.me/submissions/0192a04f-e497-42b4-a9a9-59d9fabbf058

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.IndefR.Cx
theorem _root_.solution {Bs : DefBase K} {A : DefAmb Bs} {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (X : CxData A)
    (Y : CxData.CxCol (fc := fc) X) (C CH : ℝ) (hL : X.CxLinks cr Y C CH) (hW : ∀ b, (lv (fc X.zs) b).WF) :
    (cxPkg cr X Y C CH hL hW).Zs = X.zs ∧ (cxPkg cr X Y C CH hL hW).core.base.toIndefData = X.data cr false ∧
      (cxPkg cr X Y C CH hL hW).core.cols.toIndefData = X.data cr true ∧
      (cxPkg cr X Y C CH hL hW).core.cols.col = X.colOf cr Y ∧ (cxPkg cr X Y C CH hL hW).core.base.μ = X.μ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
end Formalism.IndefR.Cx
