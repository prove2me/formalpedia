-- Prove2me | Definitions.hex_d4.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LiftXEqRename
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LiftXEqRename
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:57:59.908894+00:00
-- url     : https://prove2.me/theorems/d4ff2ca4-009b-4322-9314-2b11875456b8
-- title:
--   Lift XEq Rename
-- statement:
--   Definitions and structural lemmas for Lift XEq Rename, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/WickVanishing/LiftXEqRename.lean

import Definitions.hex_b0.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SCWick
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_03.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_DivPowInteg
import Theorems.hex_62.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_TB_SCPf_nablaL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.TB.SCPf.nablaL_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace ReciprocityTheory.ChartRestriction.G.TB.SCPf
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k]
def embX (d : ℕ) : Fin 1 × Fin d ↪ Fin d ⊕ Fin d :=
  ⟨fun p => Sum.inl p.2, fun p q hpq => by
    obtain ⟨a, i⟩ := p
    obtain ⟨b, j⟩ := q
    simp only [Sum.inl.injEq] at hpq
    rw [Subsingleton.elim a b, hpq]⟩
def GoodE (R : Type) [CommRing R] [Algebra R k] (E0 X : AA k d) : Prop :=
  ∃ G : AA k d, IntAA (R := R) k G ∧ X = E0 * G
end ReciprocityTheory.ChartRestriction.G.TB.SCPf


