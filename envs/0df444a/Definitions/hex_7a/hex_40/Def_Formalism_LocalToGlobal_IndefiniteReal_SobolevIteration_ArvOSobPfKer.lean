-- Prove2me | Definitions.hex_7a.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKer
-- name    : Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T20:11:46.736591+00:00
-- url     : https://prove2.me/theorems/7a404be6-ca0e-4266-9ddb-ef768a75d48c
-- title:
--   Arv OSob Pf Ker
-- statement:
--   Definitions and structural lemmas for Arv OSob Pf Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfKer.lean

import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix MeasureTheory Topology Filter
namespace Formalism.IndefR.Tow.SobPf
variable {n : ℕ}
def qr (k : Fin n → Fin n → ℂ) : ℝ := ∑ a, ∑ j, ‖k a j - (1 : Matrix (Fin n) (Fin n) ℂ) a j‖ ^ 2
def qP : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ :=
  ∑ a, ∑ j, (MvPolynomial.X (Sum.inr (a, j)) - MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) a j)) *
    (MvPolynomial.X (Sum.inl (a, j)) - MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) a j))
end Formalism.IndefR.Tow.SobPf
end


