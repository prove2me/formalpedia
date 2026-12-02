-- Prove2me | Definitions.hex_08.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOfEtaleOfIsIndEtale
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOfEtaleOfIsIndEtale
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T10:36:02.960234+00:00
-- url     : https://prove2.me/theorems/088674e2-1b6b-504e-8019-19b8b0964670
-- title:
--   Is Ind Etale Of Etale Of Is Ind Etale
-- statement:
--   Definitions and structural lemmas for Is Ind Etale Of Etale Of Is Ind Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIndEtaleOfEtaleOfIsIndEtale.lean

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_fb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndEtaleAlgebraOfStrictlyHenselianEtaleStalkAf
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNoetherianRingOfDirectedPureUnionStatement
import Definitions.hex_a7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOverEtaleOfIsIndEtaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC IsLocalRing
namespace GlobalTheory.StalkNoeth
noncomputable def stageHom {A W O : Type} [CommRing A] [CommRing W] [CommRing O] [IsLocalRing O] [Algebra A W] [Algebra A O]
    (v : W →ₐ[A] O) : Localization.AtPrime ((maximalIdeal O).comap (v : W →+* O)) →+* O :=
  IsLocalization.lift (M := ((maximalIdeal O).comap (v : W →+* O)).primeCompl) (g := (v : W →+* O))
    (fun y => by by_contra hy; exact y.2 hy)
end GlobalTheory.StalkNoeth


