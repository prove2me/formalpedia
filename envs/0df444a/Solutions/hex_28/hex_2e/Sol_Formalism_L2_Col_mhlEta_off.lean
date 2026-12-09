-- Prove2me | solution 1 for Formalism.L2.Col.mhlEta_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T17:37:17.584162+00:00
-- url     : https://prove2.me/submissions/16a80745-e3fc-4dec-a14b-e958c9ba3200

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_b0.hex_3e.Thm_Formalism_L2_Col_rll_put_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
namespace Formalism.L2.Col
theorem _root_.solution (w : HeightOneSpectrum (𝓞 F)) (hw : w ≠ v) :
    bc (prV (E := E) w) ((mhlEta hc n v U.hπ0 k : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1 :=
  rll_put_ne n v w hw _
end Formalism.L2.Col
