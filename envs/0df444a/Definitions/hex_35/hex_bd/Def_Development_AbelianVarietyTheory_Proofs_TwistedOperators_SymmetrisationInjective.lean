-- Prove2me | Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationInjective
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationInjective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:45:43.017056+00:00
-- url     : https://prove2.me/theorems/35bd703a-5faf-4be0-9dba-d5f0a93d7375
-- title:
--   Symmetrisation Injective
-- statement:
--   Definitions and structural lemmas for Symmetrisation Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationInjective.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_8f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeSingleAdd
import Definitions.hex_5d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdXEqMonomial
import Definitions.hex_a0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UgMemSpanListProd
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdPLinIsHomogeneous
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MvPolynomial TensorProduct
noncomputable section
namespace GlobalTheory.InducedPBW.Injective
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
def coordP (ab : PIx p q) : Mat p q →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ ab.1.1 ab.1.2
end GlobalTheory.InducedPBW.Injective
namespace GlobalTheory.InducedPBW
end GlobalTheory.InducedPBW


