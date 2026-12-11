-- Prove2me | Definitions.hex_2e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumEquivariantRationalUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumEquivariantRationalUnitary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:22:35.66698+00:00
-- url     : https://prove2.me/theorems/2ef6622b-d993-5a79-8eb3-ca684aa30595
-- title:
--   Last Step Datum Equivariant Rational Unitary
-- statement:
--   Definitions and structural lemmas for Last Step Datum Equivariant Rational Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumEquivariantRationalUnitary.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_af.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumTypePrimeInvariantFramesCongruentOn
import Definitions.hex_6c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetsRightTranslateInFramesTypePrime
import Definitions.hex_e2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseCosetRepIntegralAfterScalingAtBadPrimeStatement
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TopRat
section Frames
variable {X : Fields} {Pr : Primes X} {R : Ranks} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) {u : Pr.Word} {j : ℕ}
end Frames
end GlobalTheory.TopRat
end


