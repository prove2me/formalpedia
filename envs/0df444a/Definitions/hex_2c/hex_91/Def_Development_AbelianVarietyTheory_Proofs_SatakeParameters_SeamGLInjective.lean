-- Prove2me | Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SeamGLInjective
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SeamGLInjective
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T16:45:17.267622+00:00
-- url     : https://prove2.me/theorems/2c91893f-b717-5f24-82d7-604e5a9e1b6f
-- title:
--   Seam GLInjective
-- statement:
--   Definitions and structural lemmas for Seam GLInjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SeamGLInjective.lean

import Mathlib
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLatBack
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwU
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G
open scoped TensorProduct
def CongX {E : Type} [Field E] [NumberField E] {N : ℕ} (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (h : Sp E N ≃ₗ[E] Sp E N) : Prop :=
  ∀ a b, Formalism.L2.Col.IntAt P ((((qOf P : ℕ) : E) ^ n)⁻¹ * (LinearMap.toMatrix' h.toLinearMap - 1) a b)
section Seam
variable {D : D7} {X : Fields} (s : Seam D X)
def seamLE {n : ℕ} (g : GL (Fin n) D.host.E) : Sp X.E n ≃ₗ[X.E] Sp X.E n :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv X.E (Fin n → X.E)
    (Matrix.GeneralLinearGroup.toLin (bc (s.iE.symm : D.host.E →+* X.E) g))
end Seam
end GlobalTheory.TwU
end


