-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordExtend.exists_of_goodChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:47.047439+00:00
-- url     : https://prove2.me/submissions/48ff7f24-e97e-4cdf-8a9a-1e66edec1857

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Theorems.hex_cc.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_gm_inj
import Theorems.hex_ca.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_mem_regAt_of_gm
import Theorems.hex_91.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_spec_germ_fromSpec
import Theorems.hex_5b.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_gm_germ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.CoordExtend
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
    (hT : CoordTie ℤ ξ x) {C : Type} [Field C] (V : ValuationSubring C)
    (zC : Spec (CommRingCat.of C) ⟶ X) (h : genPt ξ ⤳ centre zC) {c : κ}
    (hg : GoodChart V ξ x zC h c) :
    ∃ (z : Spec (CommRingCat.of V) ⟶ X) (hz : genPt ξ ⤳ centre z),
      Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z = zC ∧ InChart ξ x c ⟨centre z, hz⟩ := by
  obtain ⟨hc, hj⟩ := hg
  obtain ⟨U, hU, hmem⟩ := hT.affine c hc
  have hch : InChart ξ x c ⟨centre zC, h⟩ := ⟨hc, fun j => by
    obtain ⟨s, hs, -⟩ := hj j
    rw [← hs]
    exact mem_regAt_of_gm s⟩
  have hp : centre zC ∈ U := (hmem _).2 ⟨h, hch⟩
  have hadj : ∀ a ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x c),
      ∃ s : X.presheaf.stalk (centre zC), gm ξ h s = a ∧ val zC s ∈ V := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      exact hj j
    | algebraMap n =>
      refine ⟨(n : X.presheaf.stalk (centre zC)), by simp, ?_⟩
      rw [map_intCast]
      exact intCast_mem V n
    | add a b _ _ iha ihb =>
      obtain ⟨s, hs, hsV⟩ := iha
      obtain ⟨t, ht, htV⟩ := ihb
      exact ⟨s + t, by rw [map_add, hs, ht], by rw [map_add]; exact add_mem hsV htV⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨s, hs, hsV⟩ := iha
      obtain ⟨t, ht, htV⟩ := ihb
      exact ⟨s * t, by rw [map_mul, hs, ht], by rw [map_mul]; exact mul_mem hsV htV⟩
  let ψ : Γ(X, U) ⟶ CommRingCat.of C := X.presheaf.germ U (centre zC) hp ≫ valC zC
  have hψ : ∀ g, ψ.hom g ∈ V := by
    intro g
    have hreg : gm ξ h ((X.presheaf.germ U (centre zC) hp).hom g) ∈
        Algebra.adjoin ℤ (Set.range fun j => x j / x c) := by
      refine (hT.ring c hc _).2 fun p hpc => ?_
      have hpU : p.1 ∈ U := (hmem _).2 ⟨p.2, hpc⟩
      rw [gm_germ ξ h p.2 hp hpU g]
      exact mem_regAt_of_gm _
    obtain ⟨s, hs, hsV⟩ := hadj _ hreg
    have := gm_inj hT.gen h hs
    rw [this] at hsV
    exact hsV
  let ρ : Γ(X, U) ⟶ CommRingCat.of V := CommRingCat.ofHom (ψ.hom.codRestrict V hψ)
  have hρ : ρ ≫ CommRingCat.ofHom (algebraMap V C) = ψ := by
    ext g
    rfl
  have hzU : centre (Spec.map ρ ≫ hU.fromSpec) ∈ U := by
    have h1 : centre (Spec.map ρ ≫ hU.fromSpec) ∈ Set.range hU.fromSpec :=
      ⟨Spec.map ρ (IsLocalRing.closedPoint V), rfl⟩
    rw [hU.range_fromSpec] at h1
    exact h1
  obtain ⟨hz, hzc⟩ := (hmem _).1 hzU
  refine ⟨Spec.map ρ ≫ hU.fromSpec, hz, ?_, hzc⟩
  rw [← Category.assoc, ← Spec.map_comp, hρ]
  exact spec_germ_fromSpec zC hU hp
end GlobalTheory.CompanionTheory.Ar.CoordExtend
