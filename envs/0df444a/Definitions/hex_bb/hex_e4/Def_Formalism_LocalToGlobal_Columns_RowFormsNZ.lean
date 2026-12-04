-- Prove2me | Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
-- name    : Formalism_LocalToGlobal_Columns_RowFormsNZ
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:21:54.405171+00:00
-- url     : https://prove2.me/theorems/bbe461da-9ac0-587f-bccd-076293485cd5
-- title:
--   Row Forms NZ
-- statement:
--   Definitions and structural lemmas for Row Forms NZ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Chr
variable {n : ℕ}
def sgnU (κ : Type) [CommRing κ] : ℤˣ →* κˣ := Units.map (Int.castRingHom κ).toMonoidHom
variable {κ K : Type} [CommRing κ] [Field K]
end Chr
section Gen
variable {X : Fields} {n : ℕ} [NeZero n] {SG : Finset (HeightOneSpectrum (𝓞 X.E))}
end Gen
section Signs
variable {X : Fields} {Pr : Primes X} {R : Ranks}
open Classical in

def XiSign (Pr : Primes X) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (ξ : Chr X.F X.E X.K) : Prop :=
  ∏ P ∈ QE sel ξ \ Pr.vGs, resChar ξ P (-1) = 1
end Signs
section Final
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end Final
section Dat
variable {X : Fields} {Pr : Primes X} {R : Ranks}
end Dat
end Formalism.L2.Col


