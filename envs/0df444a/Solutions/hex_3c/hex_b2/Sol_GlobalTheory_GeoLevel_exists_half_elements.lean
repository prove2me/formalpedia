-- Prove2me | solution 1 for GlobalTheory.GeoLevel.exists_half_elements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:32:21.412479+00:00
-- url     : https://prove2.me/submissions/f4222e28-8743-4718-a1ab-02d90af730ab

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
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
namespace GlobalTheory.GeoLevel
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Pg : Finset (Pl E)) (h : ∀ P : Pl E, P ∈ Pg ↔ l.Mb ≤ P.asIdeal) :
    ∃ a b s s' : 𝓞 E, (b : E) = IsCMField.complexConj E (a : E) ∧ a + b = 1 + l.M * s ∧ a * b = l.M * s' ∧
      (∀ P ∈ Pg, a ∈ P.asIdeal ∧ (l.M : 𝓞 E) ∈ P.asIdeal) ∧
      ∀ P ∉ Pg, (l.M : 𝓞 E) ∈ P.asIdeal → b ∈ P.asIdeal := by
  have hbar := H.bar_eq
  have hbb : ∀ t : 𝓞 E, H.bar (H.bar t) = t := fun t =>
    RingOfIntegers.ext (by rw [hbar, hbar, IsCMField.complexConj_apply_apply])
  obtain ⟨a, ha, a', ha', haa⟩ := Submodule.mem_sup.1 (l.coprime.ge (Submodule.mem_top (x := (1 : 𝓞 E))))
  have hb : H.bar a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := Ideal.mem_map_of_mem _ ha
  have hb' : H.bar a' ∈ l.Mb := by
    obtain ⟨t, ht, rfl⟩ := (Ideal.mem_map_iff_of_surjective (H.bar : 𝓞 E →+* 𝓞 E) H.bar.surjective).1 ha'
    exact (hbb t).symm ▸ ht
  have hbb' : H.bar a + H.bar a' = 1 := by rw [← map_add, haa, map_one]
  have h1 : a + H.bar a - 1 ∈ Ideal.span {(l.M : 𝓞 E)} := by
    rw [← l.prod, Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.2 l.coprime)]
    refine ⟨?_, ?_⟩
    · have : a + H.bar a - 1 = a - H.bar a' := by linear_combination hbb'
      exact this ▸ sub_mem ha hb'
    · have : a + H.bar a - 1 = H.bar a - a' := by linear_combination haa
      exact this ▸ sub_mem hb ha'
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 h1
  obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.1 (l.prod.le (Ideal.mul_mem_mul ha hb))
  refine ⟨a, H.bar a, s, s', hbar a, by linear_combination -hs, by linear_combination -hs', fun P hP => ?_, fun P hP hm => ?_⟩
  · have hle : l.Mb ≤ P.asIdeal := (h P).1 hP
    exact ⟨hle ha, hle (Ideal.mul_le_left (l.prod.ge (Ideal.mem_span_singleton_self _)))⟩
  · rcases P.isPrime.mul_le.1 (l.prod.le.trans ((Ideal.span_singleton_le_iff_mem _).2 hm)) with h2 | h2
    · exact absurd ((h P).2 h2) hP
    · exact h2 hb
end GlobalTheory.GeoLevel
