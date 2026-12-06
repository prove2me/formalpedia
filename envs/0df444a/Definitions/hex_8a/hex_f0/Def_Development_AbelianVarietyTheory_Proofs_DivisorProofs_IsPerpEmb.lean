-- Prove2me | Definitions.hex_8a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerpEmb
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerpEmb
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T19:02:59.611751+00:00
-- url     : https://prove2.me/theorems/8af0b8d4-cb16-56cf-a119-f753a724db94
-- title:
--   Is Perp Emb
-- statement:
--   Definitions and structural lemmas for Is Perp Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPerpEmb.lean

import Mathlib
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT)
namespace GlobalTheory.LeviFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
def gram {d : ℕ} (B : Matrix (Fin n) (Fin d) E) : Matrix (Fin d) (Fin d) E := cT (σ : E →+* E) B * J * B
def IsPerpEmb (X Y : Matrix (Fin n) (Fin r) E) (k : Fin r) {d : ℕ} (B : Matrix (Fin n) (Fin d) E)
    (ι : GAd σ (gram σ J B) →* GAd σ J) : Prop :=
  d + 2 * (k.val + 1) = n ∧ cT (σ : E →+* E) (GlobalTheory.StdPar.initCols X k) * J * B = 0 ∧
    cT (σ : E →+* E) (GlobalTheory.StdPar.initCols Y k) * J * B = 0 ∧ IsHermND σ (gram σ J B) ∧
    ∀ h, (matHom _ σ J (ι h)).1 =
      1 + adMat F B * ((matHom _ σ (gram σ J B) h).1 - 1) * adMat F ((gram σ J B)⁻¹ * cT (σ : E →+* E) B * J)
end GlobalTheory.LeviFin
end


