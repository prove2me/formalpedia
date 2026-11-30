-- Prove2me | solution 1 for LateralTheory.E.LeafTwTensExistsPf.Phi_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:13:55.903368+00:00
-- url     : https://prove2.me/submissions/2c1ef2b7-aa37-4451-89b1-65b72d9577de

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_0c.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExistsPf
import Theorems.hex_66.hex_9a.Thm_LateralTheory_E_LeafTwTensExistsPf_Phi_lof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC MonoidalCategory
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwTensExistsPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafTwTensExistsPf
theorem _root_.solution (I J : Cx R) (U : Scheme.{0}) (w : ℤ) : Function.Bijective (Phi I J U w) := by
  classical
  let hc := hcol I J U w
  let Ψ := hc.desc (dsCocone I J U w)
  have h1 : ∀ x, Ψ.hom (Phi I J U w x) = x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => erw [map_zero]; first | rfl | exact map_zero Ψ.hom
    | add x y hx hy => erw [map_add, map_add, hx, hy]; rfl
    | of p t =>
      rw [Phi_lof]
      have := congrArg (fun f => f.hom t) (hc.fac (dsCocone I J U w) ⟨⟨p.1, p.2⟩⟩)
      exact this
  have h2 : ∀ y, Phi I J U w (Ψ.hom y) = y := by
    let PhiH : (dsCocone I J U w).pt ⟶ (((evaluation Scheme.{0}ᵒᵖ (ModuleCat.{1} (ULift.{1} R))).obj (op U)).mapCocone
      ((GX I J).cofanMapObj (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) w)).pt :=
      ModuleCat.ofHom (Phi I J U w)
    have : Ψ ≫ PhiH = 𝟙 _ := by
      apply hc.hom_ext
      rintro ⟨k⟩
      rw [← Category.assoc, hc.fac, Category.comp_id]
      ext t
      exact Phi_lof I J U w ⟨k.1, k.2⟩ t
    intro y
    exact congrArg (fun f => f.hom y) this
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩
end LateralTheory.E.LeafTwTensExistsPf
