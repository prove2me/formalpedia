-- Prove2me | solution 1 for GlobalTheory.GeoLevel.exists_root_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:46:02.243308+00:00
-- url     : https://prove2.me/submissions/837c5f74-be86-477e-b972-81589181384f

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Theorems.hex_8f.hex_94.Thm_GlobalTheory_GeoLevel_finite_root_near
import Theorems.hex_c8.hex_a5.Thm_GlobalTheory_GeoLevel_unswap_int
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_GeoLevel_root_sum
import Theorems.hex_d7.hex_87.Thm_GlobalTheory_GeoLevel_root_sum_mul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_7a.hex_fe.Thm_GlobalTheory_CharFin_integralFiniteAdeles_eq_adelicCompletion_integers
import Theorems.hex_b5.hex_10.Thm_GlobalTheory_IdeleParts_integralFiniteAdeles_eq_adelicCompletion_integers
import Theorems.hex_91.hex_4a.Thm_GlobalTheory_PlaceIdem_sig_mem
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR.Lev
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7}
set_option maxHeartbeats 400000
namespace GlobalTheory.GeoLevel
theorem _root_.solution (m : ℕ) (U : Formalism.L2.Herm.intAf D.host.F D.host.E) (a b s s' : 𝓞 D.host.E)
    (hb : (b : D.host.E) = star (a : D.host.E)) (hs : a + b = 1 + m * s) (hs' : a * b = m * s')
    (hn : unswap D U * sigR (Af D.host.F) D.sp.cm.sig (unswap D U) = 1) :
    ∃ y y', y ∈ intAE D ∧ y' ∈ intAE D ∧ y * y' = 1 ∧ y = unswap D U * sigR (Af D.host.F) D.sp.cm.sig y ∧
      ∃ p ∈ intAE D, y = unswap D (oToS D.host.F D.host.E a) + unswap D (oToS D.host.F D.host.E b) * unswap D U + m * p := by
  have hP : ∀ P : Ideal (𝓞 D.host.E), P.IsMaximal →
      ∃ t s : 𝓞 D.host.E, (s : D.host.E) = GlobalTheory.Member.cF D (t : D.host.E) ∧ t - s ∉ P := fun P hP => by
    obtain ⟨θ, t, ht, hθ⟩ := D.sp.cm.cmUnram.2.2 P hP
    exact ⟨θ, t, ht, hθ⟩
  have hc1 : GlobalTheory.Member.cF D ≠ 1 := by
    intro h
    obtain ⟨P, hM⟩ := Ideal.exists_maximal (𝓞 D.host.E)
    obtain ⟨t, s, hs, hts⟩ := hP P hM
    rw [h] at hs
    have : s = t := Subtype.ext hs
    rw [this, sub_self] at hts
    exact hts P.zero_mem
  let j : 𝓞 D.host.E →+* Af D.host.F ⊗[D.host.F] D.host.E :=
    (unswap D).comp ((Subring.subtype _).comp (oToS D.host.F D.host.E))
  let σ := sigR (Af D.host.F) D.sp.cm.sig
  have hO : ∀ z, z ∈ GlobalTheory.AdLat.RootNear.intHat D.host.F D.host.E ↔ z ∈ intAE D := fun z => by
    rw [GlobalTheory.IdeleParts.integralFiniteAdeles_eq_adelicCompletion_integers]; rfl
  have hj : ∀ t, j t ∈ GlobalTheory.AdLat.RootNear.intHat D.host.F D.host.E := fun t => (hO _).2 (unswap_int (oToS D.host.F D.host.E t))
  have hσa : σ (j a) = j b := by
    show (1 : Af D.host.F) ⊗ₜ[D.host.F] star (a : D.host.E) = 1 ⊗ₜ[D.host.F] (b : D.host.E)
    rw [hb]
  have hσb : σ (j b) = j a := by
    show (1 : Af D.host.F) ⊗ₜ[D.host.F] star (b : D.host.E) = 1 ⊗ₜ[D.host.F] (a : D.host.E)
    rw [hb, star_star]
  have hu := (hO _).2 (unswap_int U)
  have hu' := (hO _).2 (GlobalTheory.PlaceIdem.sig_mem D (unswap_int U))
  have e1 : j a + j b = 1 + m * j s := by rw [← map_add, hs, map_add, map_one, map_mul, map_natCast]
  have e2 : j a * j b = m * j s' := by rw [← map_mul, hs', map_mul, map_natCast]
  have key := finite_root_near D.host.F D.host.E (GlobalTheory.Member.cF D) D.sp.cm.deg2 hc1 hP m
    (unswap D U) (j a + j b * unswap D U) (j a + j b * σ (unswap D U))
    (j s * (j a + j b + 1) + j s' * (unswap D U + σ (unswap D U) - 2)) hu
    (add_mem (hj a) (mul_mem (hj b) hu)) (add_mem (hj a) (mul_mem (hj b) hu'))
    (add_mem (mul_mem (hj s) (add_mem (add_mem (hj a) (hj b)) (one_mem _)))
      (mul_mem (hj s') (sub_mem (add_mem hu hu') (ofNat_mem _ 2)))) hn
    (root_sum σ hσa hσb hn) (root_sum_mul hn e1 e2)
  rw [GlobalTheory.IdeleParts.integralFiniteAdeles_eq_adelicCompletion_integers]
  exact key
end GlobalTheory.GeoLevel
