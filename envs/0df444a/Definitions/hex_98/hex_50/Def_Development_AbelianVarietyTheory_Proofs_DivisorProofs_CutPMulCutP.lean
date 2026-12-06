-- Prove2me | Definitions.hex_98.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutPMulCutP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutPMulCutP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:46:28.622264+00:00
-- url     : https://prove2.me/theorems/985013ee-6cc3-56b4-9a2d-e3def7081b7b
-- title:
--   Cut PMul Cut P
-- statement:
--   Definitions and structural lemmas for Cut PMul Cut P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutPMulCutP.lean

import Mathlib
import Definitions.hex_c0.hex_2a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MemSpanCentreTranslates_a7dade5361c99a1c
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
namespace GlobalTheory.CentreFin
variable {n r : ℕ}
def cutP (J : Matrix (Fin n) (Fin n) ℂ) (X Y : Matrix (Fin n) (Fin r) ℂ) (k : Fin r) : Matrix (Fin n) (Fin n) ℂ :=
  X * diagonal (fun i => if i ≤ k then (1 : ℂ) else 0) * (Yᴴ * J)
variable {J : Matrix (Fin n) (Fin n) ℂ} {X Y : Matrix (Fin n) (Fin r) ℂ}
section Global
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end Global
end GlobalTheory.CentreFin
end


