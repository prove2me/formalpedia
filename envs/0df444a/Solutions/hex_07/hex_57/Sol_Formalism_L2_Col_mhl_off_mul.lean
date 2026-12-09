-- Prove2me | solution 1 for Formalism.L2.Col.mhl_off_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:38:43.585797+00:00
-- url     : https://prove2.me/submissions/d53632c1-d5b7-4001-ba6a-269e2f478dfd

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc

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
theorem _root_.solution {a b : UAd hc n}
    (ha : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → bc (prV (E := E) w) (a : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1)
    (hb : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → bc (prV (E := E) w) (b : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1) :
    ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → bc (prV (E := E) w) ((a * b : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1 :=
  fun w hw => by rw [Subgroup.coe_mul, map_mul, ha w hw, hb w hw, mul_one]
end Formalism.L2.Col
