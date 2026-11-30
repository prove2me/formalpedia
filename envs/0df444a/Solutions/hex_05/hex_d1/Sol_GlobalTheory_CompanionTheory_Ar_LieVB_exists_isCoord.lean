-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.exists_isCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:20:06.431597+00:00
-- url     : https://prove2.me/submissions/e6a01853-9f32-4020-a2bc-8d3d74300b76

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.LieVB
theorem _root_.solution (c : Module.Basis (Fin g) B Ω[B⁄A]) :
    ∃ (d : Fin g → Derivation A B B) (w : Fin g → B →₀ B), IsCoord d w := by
  have hw : ∀ i, ∃ w : B →₀ B, (w.sum fun b a => a • KaehlerDifferential.D A B b) = c i := by
    intro i
    have : c i ∈ Submodule.span B (Set.range (KaehlerDifferential.D A B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    exact (Finsupp.mem_span_range_iff_exists_finsupp).1 this
  choose w hw using hw
  refine ⟨fun k => (c.coord k).compDer (KaehlerDifferential.D A B), w, ?_, ?_⟩
  · intro i k
    have := congrArg (c.coord k) (hw i)
    rw [Finsupp.sum, map_sum] at this
    rw [Finsupp.sum]
    simp only [map_smul, smul_eq_mul] at this
    refine Eq.trans (Finset.sum_congr rfl fun x _ => rfl) (this.trans ?_)
    simp [Finsupp.single_apply, eq_comm]
  · intro T M _ _ _ ε δ hL hA b
    letI : Module B M := Module.compHom M ε
    letI : Module A M := Module.compHom M (ε.comp (algebraMap A B))
    haveI : IsScalarTower A B M := ⟨fun a b m => by
      change ε (a • b) • m = ε (algebraMap A B a) • ε b • m
      rw [Algebra.smul_def, map_mul, mul_smul]⟩
    let δl : B →ₗ[A] M :=
      { toFun := δ
        map_add' := δ.map_add
        map_smul' := fun a b => by
          change δ (a • b) = ε (algebraMap A B a) • δ b
          rw [Algebra.smul_def, hL, hA, smul_zero, add_zero] }
    let δ' : Derivation A B M := Derivation.mk' δl (fun a b => hL a b)
    let L := δ'.liftKaehlerDifferential
    have hLD : ∀ b, L (KaehlerDifferential.D A B b) = δ b := fun b => by
      simp [L, δ', δl]
    have hc : ∀ k, L (c k) = (w k).sum (fun b' a => ε a • δ b') := by
      intro k
      rw [← hw k, Finsupp.sum, map_sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [map_smul, hLD]
      rfl
    rw [← hLD b]
    conv_lhs => rw [← c.sum_repr (KaehlerDifferential.D A B b)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hc]
    rfl
end GlobalTheory.CompanionTheory.Ar.LieVB
