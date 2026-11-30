-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.twist_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:11.392654+00:00
-- url     : https://prove2.me/submissions/0b999410-81b7-4f1b-8d75-67db347b8170

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_35.hex_21.Thm_Formalism_L2_PairingIndexBounds_Ent_detX_even
import Theorems.hex_26.hex_fe.Thm_Formalism_L2_PairingIndexBounds_Ent_hvE_even
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {R : Type} [CommRing R] {n : ℕ}
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (a b : Fin n) (hab : a ≠ b) (c e : ℕ) (h : Fin c → ℕ) (hh : ∀ k, h k ≤ n) :
    map (rowGen R (n := n) a b).toRingHom
        ((Matrix.of fun a i : Fin n => gX R n a i.val).det ^ e * hvE (gX R n) (gY R n) c h hh) =
      eval₂ ((C : Polynomial (MvPolynomial (Fin n × Fin n) R) →+* MvPolynomial (ℕ × Fin n) _).comp Polynomial.C)
        (fun v => map (Polynomial.mapRingHom (algebraMap R (MvPolynomial (Fin n × Fin n) R))) (psiE R a b v))
        ((Matrix.of fun a i : Fin n => gX R n a i.val).det ^ e * hvE (gX R n) (gY R n) c h hh) := by
  rw [← coe_eval₂Hom, map_mul, map_mul, map_pow, map_pow, detX_even a b hab, hvE_even a b c h hh]
end Formalism.L2.PairingIndexBounds.Ent
