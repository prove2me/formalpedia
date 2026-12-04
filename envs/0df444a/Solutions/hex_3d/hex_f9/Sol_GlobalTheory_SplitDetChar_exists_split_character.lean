-- Prove2me | solution 1 for GlobalTheory.SplitDetChar.exists_split_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:07:57.092485+00:00
-- url     : https://prove2.me/submissions/5654e707-d38e-4d94-bd56-b94e9c8b5053

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_4e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCharacter
import Theorems.hex_b9.hex_cc.Thm_GlobalTheory_SplitDetChar_cut_val
import Theorems.hex_9d.hex_bb.Thm_GlobalTheory_SplitDetChar_continuous_cut
import Theorems.hex_21.hex_95.Thm_GlobalTheory_SplitDetChar_mul_det
import Theorems.hex_80.hex_06.Thm_GlobalTheory_SplitDetChar_exists_select
import Theorems.hex_30.hex_b9.Thm_GlobalTheory_SplitDetChar_char_norm
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_79.hex_64.Thm_Formalism_L2_Theta_det_conj_mul
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_PlaceIdem_parts_inj
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDetChar
open GlobalTheory.IdemModTwo GlobalTheory.SplitIdem
set_option maxHeartbeats 800000
namespace GlobalTheory.SplitDetChar
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (χ : (Formalism.L2.Theta.AE D)ˣ →* Circle) (n : ℕ), IsHeckeChar D χ → ResEta D χ n → ∃ ν : Formalism.L2.Theta.GA D V →* Circle, Continuous ν ∧ (∀ g ∈ GinfC V, ν g = 1) ∧ (∀ v ε, NonSplitAt D v ε → ∀ g, SuppPl ε V g → ν g = 1) ∧ ∀ e, IsSplitIdem D e → ∀ g, SuppAt e V g → ∀ x, IsDetAt e V g x → ν g = χ x := by
  intro D V χ n hχ hres
  obtain ⟨a, haa, hinf, hns, hsp⟩ := exists_select D
  haveI : IsTopologicalRing (Formalism.L2.Theta.AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) _
  let d : Formalism.L2.Theta.GA D V →* (Formalism.L2.Theta.AE D)ˣ := Matrix.GeneralLinearGroup.det.comp (matHom V)
  have hd : ∀ g, (d g : Formalism.L2.Theta.AE D) = (Formalism.L2.Theta.mt V g).det := fun _ => rfl
  have hc : Continuous d := Matrix.GeneralLinearGroup.continuous_det.comp continuous_subtype_val
  have htriv : ∀ g, (∀ i j, a * (Formalism.L2.Theta.mt V g - 1) i j = 0) → χ (cut a haa (d g)) = 1 := fun g hg => by
    have : cut a haa (d g) = 1 := Units.ext (by
      rw [cut_val, hd, mul_det a _ hg, add_sub_cancel, Units.val_one])
    rw [this, map_one]
  refine ⟨χ.comp ((cut a haa).comp d), hχ.1.comp ((continuous_cut a haa).comp hc), fun g hg => htriv g fun i j => ?_,
    fun v ε h g hg => htriv g fun i j => ?_, fun e he g hg x hx => ?_⟩
  · refine GlobalTheory.PlaceIdem.parts_inj D _ _ (by rw [RingHom.map_mul, hinf, zero_mul, RingHom.map_zero]) ?_
    have h1 : (finPart D).mapMatrix (Formalism.L2.Theta.mt V g) = 1 := congrArg Units.val hg
    have h2 : (finPart D).mapMatrix (Formalism.L2.Theta.mt V g - 1) = 0 := by
      rw [RingHom.map_sub, h1, RingHom.map_one, sub_self]
    have h3 : finPart D ((Formalism.L2.Theta.mt V g - 1) i j) = 0 := congrFun (congrFun h2 i) j
    rw [RingHom.map_mul, h3, mul_zero, RingHom.map_zero]
  · rw [← hg i j, ← mul_assoc, hns v ε h, zero_mul]
  · show χ (cut a haa (d g)) = χ x
    have hout := mul_det (1 - (e + cA D e)) (Formalism.L2.Theta.mt V g) fun i j => by rw [sub_mul, one_mul, hg i j, sub_self]
    have hx' : (x : Formalism.L2.Theta.AE D) = e * (Formalism.L2.Theta.mt V g).det + (1 - e) := hx
    rcases hsp e he with h | h
    · congr 1
      refine Units.ext ?_
      rw [cut_val, hd, hx']
      linear_combination a * hout + ((Formalism.L2.Theta.mt V g).det - 1) * h
    · have hy : (cut a haa (d g) : Formalism.L2.Theta.AE D) = cA D e * (Formalism.L2.Theta.mt V g).det + (1 - cA D e) := by
        rw [cut_val, hd]
        linear_combination a * hout + ((Formalism.L2.Theta.mt V g).det - 1) * h
      have hcc : cA D e * cA D e = cA D e := by rw [← RingHom.map_mul, he.1]
      have hu := det_conj_mul V g
      have h1 : (cut a haa (d g) : Formalism.L2.Theta.AE D) * cA D x = 1 := by
        rw [hy, hx', RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one]
        generalize (Formalism.L2.Theta.mt V g).det = z at hu
        linear_combination (z * cA D z - z - cA D z + 1) * hcc + cA D e * hu
      have h2 := char_norm hres x (x * (cut a haa (d g))⁻¹) (by
        rw [Units.val_mul, Units.inv_eq_of_mul_eq_one_right h1])
      rw [map_mul, map_inv, mul_inv_eq_one] at h2
      exact h2.symm
end GlobalTheory.SplitDetChar
