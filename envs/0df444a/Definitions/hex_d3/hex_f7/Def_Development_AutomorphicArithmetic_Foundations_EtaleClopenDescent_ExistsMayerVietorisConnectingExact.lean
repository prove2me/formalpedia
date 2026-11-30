-- Prove2me | Definitions.hex_d3.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsMayerVietorisConnectingExact
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsMayerVietorisConnectingExact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T22:36:34.077135+00:00
-- url     : https://prove2.me/theorems/d3f7dbe2-3273-5750-82ee-d34c89271115
-- title:
--   Exists Mayer Vietoris Connecting Exact
-- statement:
--   Definitions and structural lemmas for Exists Mayer Vietoris Connecting Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsMayerVietorisConnectingExact.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyLongExactFirstOfInjectiveStatement
import Definitions.hex_1f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceChainsMayerVietorisShortExactStatement
import Definitions.hex_62.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBiprodInlInrBijectiveStatement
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace UpperTheory.Cb.MV
variable {R : Type} [CommRing R]
noncomputable def mvS {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E) : ShortComplex (Cx R) :=
  ShortComplex.mk (biprod.lift ((chains R).map (pullback.fst f g)) (-(chains R).map (pullback.snd f g)))
    (biprod.desc ((chains R).map f) ((chains R).map g)) (by
      rw [biprod.lift_desc, Preadditive.neg_comp, ← Functor.map_comp, ← Functor.map_comp,
        pullback.condition, add_neg_cancel])
noncomputable def mvMap {U V E U' V' E' : Spc} (f : U ⟶ E) (g : V ⟶ E) (f' : U' ⟶ E') (g' : V' ⟶ E')
    (p : E ⟶ E') (u : U ⟶ U') (v : V ⟶ V') (hu : f ≫ p = u ≫ f') (hv : g ≫ p = v ≫ g') :
    mvS (R := R) f g ⟶ mvS f' g' where
  τ₁ := (chains R).map (pullback.map f g f' g' u v p hu hv)
  τ₂ := biprod.map ((chains R).map u) ((chains R).map v)
  τ₃ := (chains R).map p
  comm₁₂ := by
    apply biprod.hom_ext
    · simp only [mvS, Category.assoc, biprod.map_fst, biprod.lift_fst, biprod.lift_fst_assoc,
        ← Functor.map_comp, pullback.lift_fst, pullback.map]
    · simp only [mvS, Category.assoc, biprod.map_snd, biprod.lift_snd, biprod.lift_snd_assoc,
        Preadditive.neg_comp, Preadditive.comp_neg, ← Functor.map_comp, pullback.lift_snd, pullback.map]
  comm₂₃ := by
    apply biprod.hom_ext'
    · simp only [mvS, biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, ← Functor.map_comp, hu]
    · simp only [mvS, biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc, ← Functor.map_comp, hv]
end UpperTheory.Cb.MV


