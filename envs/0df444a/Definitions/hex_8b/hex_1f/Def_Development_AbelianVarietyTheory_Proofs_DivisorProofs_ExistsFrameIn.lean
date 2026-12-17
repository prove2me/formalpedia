-- Prove2me | Definitions.hex_8b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameIn
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameIn
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:40:51.833484+00:00
-- url     : https://prove2.me/theorems/8b1f5bf6-98c9-5b5e-8bee-b239716a1614
-- title:
--   Exists Frame In
-- statement:
--   Definitions and structural lemmas for Exists Frame In, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameIn.lean

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_23.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeFlag
import Definitions.hex_a1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsLowInv
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ShFam.Cell
section Mat
variable {R : Type} [CommRing R] {m : ℕ}
end Mat
section Pt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
def FrameIn {V : (gen Z).Opens} (hV : IsAffineOpen V) {φV : c.F →+* Γ(gen Z, V)}
    (f₀ : EigFrame Z φV (hV.fromSpec ≫ genι Z)) (w : ∀ τ : E →+* ℂ, Equiv.Perm (Fin (Dw.mult τ))) {R : Type}
    [CommRing R] (ψ : Γ(gen Z, V) →+* R) {x : Sp R ⟶ gen Z} (hx : spMap ψ ≫ hV.fromSpec = x) {φ : c.F →+* R}
    (g : EigFrame Z φ (x ≫ genι Z)) (a : Coord Dw → R) : Prop :=
  ∃ A : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) R,
    (∀ τ i, g.vec τ i = ∑ k, A τ i k • GlobalTheory.LieLocFrame.res (x' := x ≫ genι Z) ψ (by rw [← hx, Category.assoc]) (f₀.vec τ k)) ∧
    ∀ τ, InCell (A τ) (w τ) (fun p => a ⟨τ, p⟩)
end Pt
end GlobalTheory.ShFam.Cell


