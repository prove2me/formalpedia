-- Prove2me | Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
-- name    : Formalism_LocalToGlobal_Columns_ChainTopLawTw
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:44:28.34009+00:00
-- url     : https://prove2.me/theorems/1a085e5f-7964-57ec-8483-34df9c8c6eef
-- title:
--   Chain Top Law Tw
-- statement:
--   Definitions and structural lemmas for Chain Top Law Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean

import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
section FtY
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end FtY
section Core
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
def IsKOneType (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) {N : ℕ} (cc : ℕ) (g : Sp E N ≃ₗ[E] Sp E N) : Prop :=
  g ∈ GLint E N P ∧ (∀ (i j : Fin N), (i.1 + 1 = N ↔ ¬ j.1 + 1 = N) → IntAt P (((q : E) ^ cc)⁻¹ * g (Pi.single j 1) i)) ∧
    ∀ (i : Fin N), i.1 + 1 = N → IntAt P (((q : E) ^ cc)⁻¹ * (g (Pi.single i 1) i - 1))
end Core
section Core2
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Core2
section Core3
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Core3
section K1
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
end K1
section GlobalTheory
variable {κ : Type} [CommRing κ]
def LastRowColIdentity {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) κ) : Prop :=
  (∀ j : Fin n, M (Fin.last n) (Fin.castSucc j) = 0) ∧ (∀ i : Fin n, M (Fin.castSucc i) (Fin.last n) = 0) ∧
    M (Fin.last n) (Fin.last n) = 1
end GlobalTheory
section RedBlk
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end RedBlk
section Gen2
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Gen2
end Formalism.L2.Col


