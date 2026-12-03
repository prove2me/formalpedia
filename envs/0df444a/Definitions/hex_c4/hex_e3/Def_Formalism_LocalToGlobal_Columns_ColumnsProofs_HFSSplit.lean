-- Prove2me | Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
-- name    : Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:14:14.222792+00:00
-- url     : https://prove2.me/theorems/c4e30177-1f01-5104-a060-98f47eac4145
-- title:
--   HFSSplit
-- statement:
--   Definitions and structural lemmas for HFSSplit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSSplit.lean

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV
section Poly
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
def HeckePolyFor (op : I → Module.End K V) (p : K[X]) : Prop :=
  p ≠ 0 ∧ ∃ s : Finset I, (∀ x, ∃ c : I → K, op x = ∑ y ∈ s, c y • op y) ∧ ∀ y ∈ s, Polynomial.aeval (op y) p = 0
end Poly
section Lifts
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] {ι : K →+* L}
  {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
namespace GSDBC
def Lifts (A' : Module.End L S'.EqFun) (A : Module.End K S.EqFun) : Prop := ∀ φ, A' (b.lift φ) = b.lift (A φ)
variable {b}
variable (b)
end GSDBC
end Lifts
section HeckeLift
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] {ι : K →+* L}
  {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
  {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
  (c : DecoPts S E n ST SG) (c' : DecoPts S' E n ST SG)
namespace GSDBC
end GSDBC
end HeckeLift
end Formalism.L2.Col


