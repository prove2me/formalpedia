-- Prove2me | solution 1 for GlobalTheory.WeylGL.tor_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:55:33.57929+00:00
-- url     : https://prove2.me/submissions/5e11070a-62e4-4ea5-9f78-278d21a6dbad

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTermStatement
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.WeylGL
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ} {ϖ : P.adicCompletion E}
namespace GlobalTheory.WeylGL
theorem _root_.solution (h0 : ϖ ≠ 0) (a : Fin n → ℤ) :
    (tor h0 a : Matrix (Fin n) (Fin n) (P.adicCompletion E)) = Matrix.diagonal fun i => ϖ ^ a i := rfl
end GlobalTheory.WeylGL
