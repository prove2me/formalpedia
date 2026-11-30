-- Prove2me | Definitions.hex_ae.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreActionPreservesAdelicMatrices
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreActionPreservesAdelicMatrices
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:30:24.347514+00:00
-- url     : https://prove2.me/theorems/ae4be0e8-7a82-5d4a-aabb-fa510603ecd2
-- title:
--   Fibre Action Preserves Adelic Matrices
-- statement:
--   Definitions and structural lemmas for Fibre Action Preserves Adelic Matrices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreActionPreservesAdelicMatrices.lean

import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_30.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KronIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
namespace GlobalTheory.FibAdel
open Formalism.HermitianLatticesTheory (localization₂)
section General
variable {K : Type} [Field K] [NumberField K]
end General
end GlobalTheory.FibAdel
end


