-- Prove2me | solution 2 for GlobalTheory.T.infinitesimal_character_half_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T23:25:36.387789+00:00
-- url     : https://prove2.me/submissions/4522272b-f5ab-426e-a725-3c6592cd05e3

import Mathlib
import Definitions.hex_ec.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfinitesimalCharacterHalfIntegral
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_b9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfinitesimalCharacterHalfIntegralStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_2b.Thm_GlobalTheory_EtaTildeShift_sh_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : SideA D cf jE) (t : D.what₂.Tau) (sh : ℂ),
    D.naut.infG D.naut.etaT (embT D t) = {sh} → ∃ z : ℤ, sh = (z : ℂ) + 1 / 2 := by
  first | exact @GlobalTheory.EtaTildeShift.sh_half | exact GlobalTheory.EtaTildeShift.sh_half | (intros; apply GlobalTheory.EtaTildeShift.sh_half <;> assumption)
end _root_.GlobalTheory.T
