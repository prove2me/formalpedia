-- Prove2me | solution 1 for P2M_LateralTheory_E_EmbedNonDeg__int_adjoin_a45c0e4f651a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:32:12.238601+00:00
-- url     : https://prove2.me/submissions/8ead1e82-2380-4521-bd6c-2adb77f0c074

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_2d.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDegOf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
  LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.EmbedNonDeg₂
namespace LateralTheory.E.EmbedNonDeg₂
theorem _root_.solution {A S K : Type} [CommRing A] [CommRing S] [Field K] [Algebra A K]
    (f : Polynomial A →+* S) (hf : f.IsIntegral) (φ : S →+* K) (t : K)
    (hc : ∀ a, φ (f (Polynomial.C a)) = algebraMap A K a) (hX : φ (f Polynomial.X) = t) (x : S) :
    IsIntegral (Algebra.adjoin A {t}) (φ x) := by
  obtain ⟨P, hm, hP⟩ := hf x
  let ψ : Polynomial A →+* Algebra.adjoin A {t} :=
    (Polynomial.aeval (⟨t, Algebra.self_mem_adjoin_singleton A t⟩ : Algebra.adjoin A {t})).toRingHom
  have key : (algebraMap (Algebra.adjoin A {t}) K).comp ψ = φ.comp f := by
    apply Polynomial.ringHom_ext
    · intro a; simp [ψ, hc]
    · simp [ψ, hX]
  refine ⟨P.map ψ, hm.map ψ, ?_⟩
  rw [Polynomial.eval₂_map, key, ← Polynomial.hom_eval₂, hP, map_zero]
end LateralTheory.E.EmbedNonDeg₂
