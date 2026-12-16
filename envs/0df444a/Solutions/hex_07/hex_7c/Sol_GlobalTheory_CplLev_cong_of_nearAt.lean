-- Prove2me | solution 1 for GlobalTheory.CplLev.cong_of_nearAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:27:39.553794+00:00
-- url     : https://prove2.me/submissions/926d1525-6326-48fd-9e45-48003b5dd8ed

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_2e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruentOneMemStepLevelLevelCharEqOne
import Definitions.hex_33.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalApproximationsDifferByCongruentToOneStatement
import Definitions.hex_f1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FieldIsoMatrixCongruenceAutomorphismCongruenceStatement
import Definitions.hex_9e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoupledStepChartLevelAtBadPrimes
import Theorems.hex_54.hex_d0.Thm_GlobalTheory_T_rationalApproximations_differ_by_congruent_to_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.CplLev
namespace GlobalTheory.CplLev
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
    (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (g₁ g₂ : GL (Fin N) E)
    (hn : 0 < n) (h₁ : NearAt P n x g₁) (h₂ : NearAt P n x g₂) (a b : Fin N) :
    IntAt P ((((qOf P : ℕ) : E) ^ n)⁻¹ * (((g₁⁻¹ * g₂ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) - 1) a b) :=
  GlobalTheory.T.rationalApproximations_differ_by_congruent_to_one P n x g₁ g₂ hn h₁ h₂ a b
end GlobalTheory.CplLev
