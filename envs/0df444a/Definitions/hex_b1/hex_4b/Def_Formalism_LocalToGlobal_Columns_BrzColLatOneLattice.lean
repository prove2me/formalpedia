-- Prove2me | Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
-- name    : Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:51:47.467416+00:00
-- url     : https://prove2.me/theorems/b14bf2f9-3cb9-50e3-8a0f-656f1174c777
-- title:
--   Brz Col Lat One Lattice
-- statement:
--   Definitions and structural lemmas for Brz Col Lat One Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzColLatOneLattice.lean

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
section Forms
variable {K : Type} [Field K] [NumberField K] [StarRing K] {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι]
  (b : Basis ι K V) (P : V →ₗ⋆[K] V →ₗ[K] K)
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [DecidableEq ι]
end Forms
section Val
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
end Val
section Std
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ} (lam : DomWeight n)
end Std
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end Cols
end Formalism.L2.Col


