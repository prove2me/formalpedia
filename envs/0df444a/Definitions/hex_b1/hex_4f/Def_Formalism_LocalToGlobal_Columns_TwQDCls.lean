-- Prove2me | Definitions.hex_b1.hex_4f.Def_Formalism_LocalToGlobal_Columns_TwQDCls
-- name    : Formalism_LocalToGlobal_Columns_TwQDCls
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T20:54:56.167663+00:00
-- url     : https://prove2.me/theorems/b14f8e51-edd5-5278-b428-d2cee56d9367
-- title:
--   Tw QDCls
-- statement:
--   Definitions and structural lemmas for Tw QDCls, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQDCls.lean

import Definitions.hex_75.hex_3d.Def_Formalism_LocalToGlobal_Columns_TwQOrb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG Formalism.HermitianLatticesTheory
section QCls
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}
variable (ST SG Q) in

def FrExists : Prop :=
  ∀ (d : DecoSet E n ST SG) (P : Q), ∃ f : Sp E n ≃ₗ[E] Sp E n, ∀ y, f y ∈ d.1.at P.1 ↔ y ∈ stdAt E n P.1
variable (H : Subgroup (GLG E n SG))
end QCls
end Formalism.L2.Col


