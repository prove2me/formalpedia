-- Prove2me | Definitions.hex_13.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ShaCoc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ShaCoc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:31.579135+00:00
-- url     : https://prove2.me/theorems/133fc1d7-d2bd-5fe5-ab6f-985e6c594b13
-- title:
--   Sha Coc
-- statement:
--   Definitions and structural lemmas for Sha Coc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ShaCoc.lean

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_69.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_QocEquiv
import Definitions.hex_41.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ContTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
section Abs
variable {O W Γ : Type} [CommRing O] [AddCommGroup W] [Module O W] [TopologicalSpace W] [DiscreteTopology W]
  [IsTopologicalAddGroup W] [ContinuousConstSMul O W] [Group Γ] [TopologicalSpace Γ]
end Abs
section Conc
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c)
end Conc


