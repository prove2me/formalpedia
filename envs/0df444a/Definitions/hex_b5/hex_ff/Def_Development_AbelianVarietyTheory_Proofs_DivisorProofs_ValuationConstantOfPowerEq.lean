-- Prove2me | Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T08:14:57.993516+00:00
-- url     : https://prove2.me/theorems/b5ff8477-5198-5811-a591-7277cde97577
-- title:
--   Valuation Constant Of Power Eq
-- statement:
--   Definitions and structural lemmas for Valuation Constant Of Power Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
namespace GlobalTheory.ValConstOfPowEq
noncomputable section
section Units
variable {X Y Z : Scheme.{0}}
end Units
section Exist
variable {X R : Type} {Z : Scheme.{0}}
def chartGen (D : LB Z) {Y : Scheme.{0}} (q : Y ⟶ Z) (j₀ : D.ι) (hj₀ : q ⁻¹ᵁ D.U j₀ = ⊤) :
    (D.pull q).Gen where
  s := fun j => res (fun x hx => ⟨LB.wchart_le D (fun _ => q) j PUnit.unit hx,
    show x ∈ q ⁻¹ᵁ D.U j₀ by rw [hj₀]; trivial⟩ : (D.pull q).U j ≤ q ⁻¹ᵁ (D.U (j PUnit.unit) ⊓ D.U j₀))
    (pullU q _ (D.g (j PUnit.unit) j₀))
end Exist
section Coord
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Z : Scheme.{0}} {f : Z ⟶ Spec (.of O)}
theorem top_le_generic {R C : Type} [CommRing R] [Field C] [Algebra R C] (D : LB Z)
    (ybar : Spec (.of R) ⟶ Z) (y : Spec (.of C) ⟶ genericFibre f)
    (hy : y ≫ genericι f = Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ ybar)
    (j₀ : D.ι) (hj₀ : ybar ⁻¹ᵁ D.U j₀ = ⊤) :
    ⊤ ≤ y ⁻¹ᵁ (D.pull (genericι f)).U (fun _ => j₀) := by
  intro p _
  refine Set.mem_iInter.2 fun _ => ?_
  show (y ≫ genericι f).base p ∈ D.U j₀
  rw [hy]
  have : (Spec.map (CommRingCat.ofHom (algebraMap R C))).base p ∈ ybar ⁻¹ᵁ D.U j₀ := by
    rw [hj₀]; trivial
  exact this
end Coord
section Val
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Z : Scheme.{0}} {f : Z ⟶ Spec (.of O)}
end Val
section Main
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Z : Scheme.{0}} {f : Z ⟶ Spec (.of O)}
end Main
end
end GlobalTheory.ValConstOfPowEq


