-- Prove2me | Definitions.hex_38.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_KillComp
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_KillComp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T03:11:56.536302+00:00
-- url     : https://prove2.me/theorems/381ed8c9-73bd-59b5-89a2-f2193027ee29
-- title:
--   Kill Comp
-- statement:
--   Definitions and structural lemmas for Kill Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/KillComp.lean

import Definitions.hex_e3.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_HkApply
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_98.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_BandOps
import Definitions.hex_47.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompBound
import Definitions.hex_69.hex_03.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_KillOne
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GroundTheory.Automorphic PositivityTheory.Rg.Fx UpperTheory.V.Cm
namespace UpperTheory.ConvolutionTheory.BW
section Ops
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
def Q (S : Set (Pl E)) (C : ℝ) (ψ : Sm E n) : Prop := Band C ψ ∧ Sph S ψ
def Op (S : Set (Pl E)) (C : ℝ) (k : GA E n) (T : Module.End ℂ (Sm E n)) : Prop :=
  ∀ ψ, Q S C ψ → Q S C (T ψ) ∧ rt E n k (T ψ) = T (rt E n k ψ)
variable {S : Set (Pl E)} {C : ℝ} {k : GA E n}
end Ops
end UpperTheory.ConvolutionTheory.BW


