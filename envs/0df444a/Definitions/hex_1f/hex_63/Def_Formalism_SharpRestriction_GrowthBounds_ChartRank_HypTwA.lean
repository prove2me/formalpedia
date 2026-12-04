-- Prove2me | Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:46:32.098665+00:00
-- url     : https://prove2.me/theorems/1f63e5c0-0757-548a-ac82-033c052ccb9c
-- title:
--   Hyp Tw A
-- statement:
--   Definitions and structural lemmas for Hyp Tw A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypTwA.lean

import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open scoped TensorProduct
def unitsOf {K : Type} [CommRing K] (O : Subring K) : Subgroup Kˣ where
  carrier := {z | (z : K) ∈ O ∧ ((z⁻¹ : Kˣ) : K) ∈ O}
  one_mem' := ⟨O.one_mem, by rw [inv_one]; exact O.one_mem⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨O.mul_mem ha hb, by rw [_root_.mul_inv_rev]; exact O.mul_mem hb' ha'⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨ha', by rw [inv_inv]; exact ha⟩
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {p : ℕ} {G : GAtP p}
def epsU (B B' γ : GL (Fin n) E) (k : ℕ) : Eˣ :=
  (Matrix.GeneralLinearGroup.det B' * (Matrix.GeneralLinearGroup.det B)⁻¹) ^ k * (Matrix.GeneralLinearGroup.det γ)⁻¹
end Gen
end Formalism.MainNotions.G.ChF
end


