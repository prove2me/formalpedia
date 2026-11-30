-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.card_sigmaPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:38:40.271563+00:00
-- url     : https://prove2.me/submissions/5de6bfff-a8ee-4fa8-b82c-b3634e98c218

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (D : D7) : Fintype.card (Σ k : Fin 2, D.nd.PlG k) = 2 * D.R.f := by
  rw [Fintype.card_sigma, Fin.sum_univ_two, D.nd.card_PlG, D.nd.card_PlG]
  ring
end Formalism.MainNotions.PrimeDegreeVariant
