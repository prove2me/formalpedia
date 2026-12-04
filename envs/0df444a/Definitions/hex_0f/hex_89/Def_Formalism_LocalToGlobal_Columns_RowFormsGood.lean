-- Prove2me | Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
-- name    : Formalism_LocalToGlobal_Columns_RowFormsGood
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:02:11.364843+00:00
-- url     : https://prove2.me/theorems/0f89b92a-2d6e-5a71-a359-1a13b775c39f
-- title:
--   Row Forms Good
-- statement:
--   Definitions and structural lemmas for Row Forms Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsGood.lean

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
section CM
variable {X : Fields}
end CM
section Pk
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
structure CoefPk.RatP {D : Type} (C : CoefPk X n D) : Prop where
  pair_rat : ∀ i j, C.pair (C.bV i) (C.bV j) ∈ cmMax X.K
  act_rat : ∀ (γ : UF X.E n) i j, C.bV.repr (C.rho γ (C.bV j)) i ∈ cmMax X.K
  pos : ∀ v : InfinitePlace X.K, (Matrix.of fun i j => v.embedding (C.pair (C.bV i) (C.bV j))).PosDef
structure CoefPk.DualP {D : Type} (C : CoefPk X n D) : Prop where
  symm : C.pair.IsSymm
  nondeg : C.pair.Nondegenerate
  nab_lat : ∀ d, Submodule.IsLattice X.K (C.Nab d)
  del_le : ∀ d, C.Del d ≤ C.Nab d
  dual : ∀ d, Formalism.HermitianLatticesTheory.dual C.pair (C.Nab d) = C.Del d
end Pk
section Brackets
variable {X : Fields} {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))
end Brackets
section Rows
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end Rows
end Formalism.L2.Col


