-- Prove2me | Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:15:17.43414+00:00
-- url     : https://prove2.me/theorems/3c5f8637-37d4-564c-b0cd-fced05771cb0
-- title:
--   Abs Defs
-- statement:
--   Definitions and structural lemmas for Abs Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AbsDefs.lean

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
noncomputable section
open MvPowerSeries UpperTheory.V.Alg
namespace UpperTheory.V.UnitaryThreeInertia.Abs
section Free
variable (O : Type) [CommRing O] {σ : Type} [Fintype σ] (wt : σ → ℤ)
theorem freeOrigin : (WPres.free O wt).HasOrigin := fun f hf => by
  have : f = 0 := hf
  rw [this, map_zero]
abbrev FA : Type := (WPres.free O wt).A
abbrev Fgr : ℤ → Submodule O (FA O wt) := (WPres.free O wt).gr
def x0 : FA O wt →ₐ[O] O := (WPres.free O wt).originA (freeOrigin O wt)
variable {O wt}
abbrev ser (f : FA O wt) : MvPowerSeries σ O := f.1
theorem free_part (j : ℤ) : (WPres.free O wt).part j = wtPart O wt j := by
  ext f
  exact ⟨fun ⟨g, hg, e⟩ => (show g = f from e) ▸ hg, fun hf => ⟨f, hf, rfl⟩⟩
def mkF {j : ℤ} (f : MvPowerSeries σ O) (hf : f ∈ wtPart O wt j) : FA O wt :=
  ⟨f, (WPres.free O wt).part_le_A (j := j) ⟨f, hf, rfl⟩⟩
@[simp] theorem ser_mkF {j : ℤ} (f : MvPowerSeries σ O) (hf : f ∈ wtPart O wt j) : ser (mkF f hf) = f := rfl
end Free
section ToA
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] (W : WPres O ℤ R)
theorem π_mem_A (f : FA O W.wt) : W.π (ser f) ∈ W.A := by
  refine Submodule.iSup_induction (WPres.free O W.wt).part (motive := fun g => W.π g ∈ W.A) f.2 (fun j g hg => ?_)
    (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
  rw [free_part] at hg
  exact W.part_le_A ⟨g, hg, rfl⟩
def toA : FA O W.wt →ₐ[O] W.A := (W.π.comp (WPres.free O W.wt).A.val).codRestrict W.A (π_mem_A W)
end ToA
end UpperTheory.V.UnitaryThreeInertia.Abs


