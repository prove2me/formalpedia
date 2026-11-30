-- Prove2me | Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
-- name    : Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:32:05.491967+00:00
-- url     : https://prove2.me/theorems/ffeea457-25ab-4315-87bb-d7c05df9865b
-- title:
--   Lattice Basis Exists Holds
-- statement:
--   Definitions and structural lemmas for Lattice Basis Exists Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/LatticeBasisExistsHolds.lean

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
section Basic
variable {K : Type} [Field K] [NumberField K] {W : Type} [AddCommGroup W] [Module (𝓞 K) W]
end Basic
section BasisAt
variable {K : Type} [Field K] [NumberField K]
section Gen
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Gen
end BasisAt
section PrimeTo
variable {K : Type} [Field K] [NumberField K]
end PrimeTo
section Sandwich
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section Gen
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Gen
end Sandwich
section Entries
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end Entries
section LocalConditions
variable {K : Type} [Field K] [NumberField K] {W : Type} [AddCommGroup W] [Module (𝓞 K) W]
end LocalConditions
end Formalism.L2.DIV


