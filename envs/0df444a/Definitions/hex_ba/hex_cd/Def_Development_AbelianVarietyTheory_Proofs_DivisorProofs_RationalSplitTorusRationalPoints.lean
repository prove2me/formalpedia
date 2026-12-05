-- Prove2me | Definitions.hex_ba.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPoints
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T23:25:11.367776+00:00
-- url     : https://prove2.me/theorems/bacd87bb-b7dd-526d-ab18-80ef44d227c2
-- title:
--   Rational Split Torus Rational Points
-- statement:
--   Definitions and structural lemmas for Rational Split Torus Rational Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSplitTorusRationalPoints.lean

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_a3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerLast
import Theorems.hex_da.hex_15.Thm_GlobalTheory_StdPar_yx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
open Formalism.UG (cT)
namespace GlobalTheory.IdTorus
section Rat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
example (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) : cT (σ : E →+* E) Y * J * X = 1 :=
  yx hσ hJ hW
end Rat
end GlobalTheory.IdTorus


