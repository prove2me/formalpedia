-- Prove2me | Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:18:20.369592+00:00
-- url     : https://prove2.me/theorems/fa7de248-ccd3-42d9-b68e-cbf26f5a4ddd
-- title:
--   Column Addition Fixes Transpose
-- statement:
--   Definitions and structural lemmas for Column Addition Fixes Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/ColumnAdditionFixesTranspose.lean

import Definitions.hex_a6.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_StepW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct
section Alg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
def GM (g : ℕ) (z : Fin n → Fv F v ⊗[F] E) : Prop :=
  ∃ y ∈ latLoc (E := E) v Λ, z = sc (E := E) v (g : Fv F v) • y
variable {σ J v Λ}
def CongL (g : ℕ) {r : ℕ} (X X' : TupV (E := E) v n (r + 1)) : Prop :=
  ∀ a, GM v Λ g (locF v X' a - locF v X a)
end Alg
end PI.LocMassTypW


