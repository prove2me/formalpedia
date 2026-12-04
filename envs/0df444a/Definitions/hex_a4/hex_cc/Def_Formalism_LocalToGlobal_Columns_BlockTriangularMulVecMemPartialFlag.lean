-- Prove2me | Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
-- name    : Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:47.287194+00:00
-- url     : https://prove2.me/theorems/a4cc5aba-4dc6-5a16-bdc0-fdfe68c7776e
-- title:
--   Block Triangular Mul Vec Mem Partial Flag
-- statement:
--   Definitions and structural lemmas for Block Triangular Mul Vec Mem Partial Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Mat
variable {k : Type} [CommRing k]
def ob2rMat {N : ℕ} (φ : (Fin N → k) ≃ₗ[k] (Fin N → k)) : Matrix (Fin N) (Fin N) k := fun l s => φ (Pi.single s 1) l
def ob2rGam (n : ℕ) {N : ℕ} (l : Fin N) : ℕ := if l.1 < n then 0 else l.1 - n + 1
end Mat
section Lift
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
def ob2rConj (q n c : ℕ) (L : Matrix (Fin (n + c)) (Fin (n + c)) E) : Matrix (Fin (n + c)) (Fin (n + c)) E :=
  Matrix.diagonal (fun l : Fin (n + c) => (q : E) ^ LocE.scE n (fun i => i + 1) l.1) * L *
    Matrix.diagonal (fun l : Fin (n + c) => ((q : E) ^ LocE.scE n (fun i => i + 1) l.1)⁻¹)
end Lift
section B3
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end B3
end Formalism.L2.Col


