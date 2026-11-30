-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.CLB.chart_etale_of_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:50.107253+00:00
-- url     : https://prove2.me/submissions/1808750b-c3c8-4a65-a319-513e02cda314

import Mathlib
import Definitions.hex_ce.hex_96.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBAlg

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
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.CLB
namespace CrystallineSemistableComparison.Onto.CLB
theorem _root_.solution {R A S B : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    (f : R →+* A) (g : R →+* S) (φ : A →+* B) (h : S →+* B) (hf : f.Etale) (hsq : φ.comp f = h.comp g)
    (hU : ∀ (T : Type) [CommRing T] (α : A →+* T) (β : S →+* T), α.comp f = β.comp g →
      ∃ γ : B →+* T, γ.comp φ = α ∧ γ.comp h = β)
    (hE : ∀ (T : Type) [CommRing T] (γ γ' : B →+* T), γ.comp φ = γ'.comp φ → γ.comp h = γ'.comp h → γ = γ') :
    h.Etale := by
  letI : Algebra R A := f.toAlgebra
  letI : Algebra R S := g.toAlgebra
  letI : Algebra R B := (φ.comp f).toAlgebra
  haveI : Algebra.Etale R A := RingHom.etale_algebraMap.1 hf
  haveI : Algebra.Etale S (TensorProduct R S A) := Algebra.Etale.baseChange R A S
  let hA : S →ₐ[R] B := { h with commutes' := fun r => (RingHom.congr_fun hsq r).symm }
  let φA : A →ₐ[R] B := { φ with commutes' := fun r => rfl }
  let e : TensorProduct R S A →ₐ[R] B := Algebra.TensorProduct.lift hA φA (fun _ _ => Commute.all _ _)
  have he1 : e.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom = h := by
    ext s; simp [e, hA]
  have he2 : e.toRingHom.comp (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)).toRingHom = φ := by
    ext a; simp [e, φA]
  obtain ⟨γ, hγ1, hγ2⟩ := hU (TensorProduct R S A) (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)).toRingHom
    Algebra.TensorProduct.includeLeftRingHom (by
      ext r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.includeLeftRingHom_apply]
      have h1 : f r = r • (1 : A) := Algebra.algebraMap_eq_smul_one r
      have h2 : g r = r • (1 : S) := Algebra.algebraMap_eq_smul_one r
      rw [h1, h2, TensorProduct.smul_tmul])
  have hinv1 : ∀ b, e (γ b) = b := by
    intro b
    have := hE B (e.toRingHom.comp γ) (RingHom.id B)
      (by rw [RingHom.comp_assoc, hγ1, he2]; rfl) (by rw [RingHom.comp_assoc, hγ2, he1]; rfl)
    exact RingHom.congr_fun this b
  have hinv2 : ∀ z, γ (e z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s a =>
      rw [Algebra.TensorProduct.lift_tmul, map_mul]
      have e1 := RingHom.congr_fun hγ2 s
      have e2 := RingHom.congr_fun hγ1 a
      simp only [RingHom.comp_apply] at e1 e2
      change γ (h s) * γ (φ a) = _
      rw [e1, e2]
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hb : Function.Bijective e := Function.bijective_iff_has_inverse.2 ⟨γ, hinv2, hinv1⟩
  rw [← he1]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.2 inferInstance)
    (RingHom.Etale.of_bijective (f := e.toRingHom) hb)
end CrystallineSemistableComparison.Onto.CLB
