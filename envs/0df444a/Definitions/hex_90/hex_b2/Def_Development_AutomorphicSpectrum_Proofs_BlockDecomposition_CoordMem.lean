-- Prove2me | Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:23:42.781968+00:00
-- url     : https://prove2.me/theorems/90b27397-daa8-59cd-a0f7-bfe90d10e11b
-- title:
--   Coord Mem
-- statement:
--   Definitions and structural lemmas for Coord Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoordMem.lean

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
noncomputable section
namespace GlobalTheory.CompanionTheory.ReesBasis
open scoped Classical
variable {Λ : Type} [CommRing Λ] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} Λ} (Φ : Flt F)
  {T₁ T₂ : C} {ι : Type} (e : (ι →₀ F.obj T₁) ≃ₗ[Λ] F.obj T₂)
  (he : ∀ r z, e z ∈ (Φ.S r).S T₂ ↔ ∀ a, z a ∈ (Φ.S r).S T₁)
include he in

theorem coord_mem (r : ℕ) (w : F.obj T₂) (hw : w ∈ (Φ.S r).S T₂) (a : ι) : e.symm w a ∈ (Φ.S r).S T₁ :=
  (he r _).1 (by simpa using hw) a
include he in

theorem filt_mem (p : ι → Prop) (r : ℕ) (w : F.obj T₂) (hw : w ∈ (Φ.S r).S T₂) :
    e (Finsupp.filter p (e.symm w)) ∈ (Φ.S r).S T₂ := by
  refine (he r _).2 fun a => ?_
  by_cases ha : p a
  · rw [Finsupp.filter_apply_pos _ _ ha]
    exact coord_mem Φ e he r w hw a
  · rw [Finsupp.filter_apply_neg _ _ ha]
    exact zero_mem _
def co (a : ι) : Φ.Pr T₂ →ₗ[ℤ[X]] Φ.Pr T₁ :=
  Flt.lin
    { toFun := fun x r => ⟨e.symm (x r).1 a, coord_mem Φ e he r _ (x r).2 a⟩
      map_zero' := funext fun r => Subtype.ext (show e.symm (0 : F.obj T₂) a = 0 by simp)
      map_add' := fun x y => funext fun r => Subtype.ext
        (show e.symm ((x r).1 + (y r).1) a = e.symm (x r).1 a + e.symm (y r).1 a by simp) } fun x => by
    rw [Flt.X_smul, Flt.X_smul]
    funext r
    cases r with
    | zero => exact Subtype.ext (show e.symm (0 : F.obj T₂) a = 0 by simp)
    | succ n => exact Subtype.ext (show e.symm (Φ.μ • (x n).1) a = Φ.μ • e.symm (x n).1 a by simp)
def fl (p : ι → Prop) : Φ.Pr T₂ →ₗ[ℤ[X]] Φ.Pr T₂ :=
  Flt.lin
    { toFun := fun x r => ⟨e (Finsupp.filter p (e.symm (x r).1)), filt_mem Φ e he p r _ (x r).2⟩
      map_zero' := funext fun r => Subtype.ext
        (show e (Finsupp.filter p (e.symm (0 : F.obj T₂))) = 0 by simp [Finsupp.filter_zero])
      map_add' := fun x y => funext fun r => Subtype.ext
        (show e (Finsupp.filter p (e.symm ((x r).1 + (y r).1))) =
          e (Finsupp.filter p (e.symm (x r).1)) + e (Finsupp.filter p (e.symm (y r).1)) by
            simp [Finsupp.filter_add]) } fun x => by
    rw [Flt.X_smul, Flt.X_smul]
    funext r
    cases r with
    | zero => exact Subtype.ext (show e (Finsupp.filter p (e.symm (0 : F.obj T₂))) = 0 by simp [Finsupp.filter_zero])
    | succ n =>
      refine Subtype.ext (show e (Finsupp.filter p (e.symm (Φ.μ • (x n).1))) =
        Φ.μ • e (Finsupp.filter p (e.symm (x n).1)) from ?_)
      rw [← map_smul]
      congr 1
      ext a
      by_cases ha : p a <;> simp [Finsupp.filter_apply, ha]
def ev (T : C) (r : ℕ) : Φ.Pr T →+ F.obj T where
  toFun x := (x r).1
  map_zero' := rfl
  map_add' _ _ := rfl
end GlobalTheory.CompanionTheory.ReesBasis


