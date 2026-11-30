-- Prove2me | solution 1 for LateralTheory.E.LeafSHSysPf.root_of_cof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:35:02.219128+00:00
-- url     : https://prove2.me/submissions/d79bbd67-c1b0-4426-b0e1-38f5fc76dc48

import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafSHSysPf
open LateralTheory.E.E4 LateralTheory.E.LeafVanBStalkPf
open Polynomial
namespace LateralTheory.E.LeafSHSysPf
theorem _root_.solution {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (c : Cocone D)
    {Ω : Type} [Field Ω] (ω : c.pt →+* Ω)
    (H : ∀ (j : J) (E : Type) (_ : CommRing E) (_ : Algebra (D.obj j) E) (_ : Algebra.Etale (D.obj j) E) (ψ : E →+* Ω),
      ψ.comp (algebraMap (D.obj j) E) = ω.comp (c.ι.app j).hom →
      ∃ (j' : J) (g : j ⟶ j') (φ : E →+* D.obj j'), φ.comp (algebraMap (D.obj j) E) = (D.map g).hom ∧
        ω.comp ((c.ι.app j').hom.comp φ) = ψ)
    (j : J) (P : (D.obj j)[X]) (hP : P.Monic) (y : Ω) (hy : (P.map (ω.comp (c.ι.app j).hom)).eval y = 0)
    (hd : (P.derivative.map (ω.comp (c.ι.app j).hom)).eval y ≠ 0) :
    ∃ b : c.pt, (P.map (c.ι.app j).hom).eval b = 0 ∧ ω b = y := by
  let Q : StandardEtalePair (D.obj j) := ⟨P, hP, P.derivative, ⟨1, 0, 1, by ring⟩⟩
  let _ : Algebra (D.obj j) Ω := (ω.comp (c.ι.app j).hom).toAlgebra
  have hm : Q.HasMap y := by
    refine ⟨?_, ?_⟩
    · show aeval y P = 0
      rw [aeval_def, eval₂_eq_eval_map]; exact hy
    · show IsUnit (aeval y (derivative P))
      rw [aeval_def, eval₂_eq_eval_map]; exact isUnit_iff_ne_zero.2 hd
  obtain ⟨j', g, φ, h1, h2⟩ := H j Q.Ring inferInstance inferInstance inferInstance (Q.lift y hm).toRingHom
    (Q.lift y hm).comp_algebraMap
  refine ⟨(c.ι.app j').hom (φ Q.X), ?_, ?_⟩
  · have h0 : aeval Q.X Q.f = 0 := Q.hasMap_X.1
    have := congrArg ((c.ι.app j').hom.comp φ) h0
    rw [map_zero] at this
    rw [← this, aeval_def, hom_eval₂, RingHom.comp_assoc, h1, ← CommRingCat.hom_comp, c.w, Polynomial.eval_map]; rfl
  · have := RingHom.congr_fun h2 Q.X
    exact this.trans (Q.lift_X y hm)
end LateralTheory.E.LeafSHSysPf
