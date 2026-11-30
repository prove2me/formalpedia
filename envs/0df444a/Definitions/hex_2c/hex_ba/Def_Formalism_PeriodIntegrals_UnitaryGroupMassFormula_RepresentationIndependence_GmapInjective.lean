-- Prove2me | Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:10:51.330077+00:00
-- url     : https://prove2.me/theorems/2cbacc33-4c57-5c4e-a258-bba7be72366c
-- title:
--   Gmap Injective
-- statement:
--   Definitions and structural lemmas for Gmap Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
theorem iso_ap {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (x y : S.V) :
    S.hT (γ x) (γ y) = S.hT x y :=
  hγ x y
theorem iso_symm {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) : γ.symm ∈ Formalism.HermitianLatticesTheory.isom S.hT :=
  (Formalism.HermitianLatticesTheory.isom S.hT).inv_mem hγ
variable {r : ℕ}
def mapF {T : E} (γ : S.V ≃ₗ[E] S.V) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : FlagG S r T) : FlagG S r T where
  e := fun a => γ (F.e a)
  z := γ F.z
  e_indep := F.e_indep.map' (γ : S.V →ₗ[E] S.V) γ.ker
  e_iso a b := by rw [iso_ap hγ]; exact F.e_iso a b
  z_orth a := by rw [iso_ap hγ]; exact F.z_orth a
  z_norm := by rw [iso_ap hγ]; exact F.z_norm
def mapL {T : E} (γ : S.V ≃ₗ[E] S.V) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : LFlag S r T) : LFlag S r T :=
  ⟨mapF γ hγ F.fl, γ F.zt⟩
end PI.RepsIndep.Tr


