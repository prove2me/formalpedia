-- Prove2me | Definitions.hex_33.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatCons
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatCons
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:34:44.788907+00:00
-- url     : https://prove2.me/theorems/33f92477-8db9-57e1-be40-4764c0e26bc2
-- title:
--   Dat Cons
-- statement:
--   Definitions and structural lemmas for Dat Cons, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/DatCons.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_47.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceBound
import Definitions.hex_48.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceUmg
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction UpperTheory.V.Cm
namespace UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)} {n r s : ℕ}
namespace Dat
variable (b : Blo S r) (d : Dat S s)
def z0 : Fin (cons b d).len := (0 : Fin (d.len + 1))
def sc (j : Fin d.len) : Fin (cons b d).len := (j.succ : Fin (d.len + 1))
end Dat
def Lnk (b : Blo S r) (X : Module.End ℂ (Sm E (r + s))) (Y : Module.End ℂ (Sm E s)) : Prop :=
  ∀ (t : ℝ) (φ : Sm E (r + s)) (ψ : Sm E s), Umg φ → ψ.1 = slice b.f.1 t φ.1 → Umg (X φ) ∧ (Y ψ).1 = slice b.f.1 t (X φ).1
variable {b : Blo S r}
namespace Lnk
variable {X X' : Module.End ℂ (Sm E (r + s))} {Y Y' : Module.End ℂ (Sm E s)}
end Lnk
end UpperTheory.ConvolutionTheory.BW


