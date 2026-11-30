-- Prove2me | solution 1 for GlobalTheory.ShortVal.Halves.exists_adjoint_halves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:26.453029+00:00
-- url     : https://prove2.me/submissions/17edb860-096c-4aa3-88e6-65f44b480e82

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HalvesFreeAndAdjoint
import Theorems.hex_7c.hex_da.Thm_GlobalTheory_ShortVal_Halves_exists_adjoint
import Theorems.hex_46.hex_10.Thm_GlobalTheory_ShortVal_Halves_cHalf_spec
import Theorems.hex_3d.hex_e5.Thm_GlobalTheory_ShortVal_Halves_ef_swap
import Theorems.hex_c1.hex_0c.Thm_GlobalTheory_ShortVal_Halves_qRep_mk
import Theorems.hex_05.hex_aa.Thm_GlobalTheory_DatumInverseCharacter_dvd_left
import Theorems.hex_a7.hex_52.Thm_GlobalTheory_DatumInverseCharacter_dvd_right
import Theorems.hex_39.hex_15.Thm_GlobalTheory_DatumInverseCharacter_exists_adjoint
import Theorems.hex_04.hex_ce.Thm_GlobalTheory_DatumInverseCharacter_mem_of_modN
import Theorems.hex_0d.hex_23.Thm_GlobalTheory_DatumInverseCharacter_modN_of_dvd
import Theorems.hex_1b.hex_8e.Thm_GlobalTheory_LevelPairing_dvd_left
import Theorems.hex_0f.hex_6f.Thm_GlobalTheory_LevelPairing_dvd_right
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
noncomputable section
namespace GlobalTheory.ShortVal.Halves
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
private theorem host_bar_bar' (a : 𝓞 E) : H.bar (H.bar a) = a := by
  apply RingOfIntegers.ext
  rw [H.bar_eq, H.bar_eq]
  exact IsCMField.complexConj_apply_apply E (a : E)
private theorem dvd_EF_cHalf_sub_of_sub_mem {N : ℕ} {I : Ideal (𝓞 E)}
    (hp : I * I.map (H.bar : 𝓞 E →+* 𝓞 E) = Ideal.span {(N : 𝓞 E)})
    (hI : I ⊔ I.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤) (a a' b b' : Dw.La)
    (hab : a - a' ∈ (I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤ : Submodule (𝓞 E) Dw.La))
    (hbb : b - b' ∈ (I • ⊤ : Submodule (𝓞 E) Dw.La)) :
    (N : ℤ) ∣ Dw.EF a' (cHalf H I • b') - Dw.EF a (cHalf H I • b) := by
  obtain ⟨hcJ, -⟩ := cHalf_spec (H := H) I hI
  have e1 : Dw.EF a' (cHalf H I • b') - Dw.EF a (cHalf H I • b) =
      -(Dw.EF (a - a') (cHalf H I • b) + Dw.EF a' (cHalf H I • (b - b'))) := by
    simp only [map_sub, LinearMap.sub_apply, smul_sub]; ring
  rw [e1, dvd_neg]
  exact dvd_add (GlobalTheory.DatumInverseCharacter.dvd_left Dw hp hcJ b hab)
    (GlobalTheory.DatumInverseCharacter.dvd_right Dw hp hcJ a' hbb)
private theorem mem_ideal_smul_of_forall_dvd_EF_cHalf {N : ℕ} (hN : N ≠ 0) {I : Ideal (𝓞 E)}
    (hp : I * I.map (H.bar : 𝓞 E →+* 𝓞 E) = Ideal.span {(N : 𝓞 E)})
    (hI : I ⊔ I.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤) (z : Dw.La)
    (h : ∀ x : Dw.La, (N : ℤ) ∣ Dw.EF x (cHalf H I • z)) :
    z ∈ (I • ⊤ : Submodule (𝓞 E) Dw.La) := by
  obtain ⟨-, hc1⟩ := cHalf_spec (H := H) I hI
  have h1 : ∀ x : Dw.La, (N : ℤ) ∣ Dw.EF (cHalf H I • z) x := fun x => by
    rw [ef_swap, dvd_neg]; exact h x
  have hmod := GlobalTheory.DatumInverseCharacter.modN_of_dvd Dw (Nat.pos_of_ne_zero hN) h1
  have hNmem : (N : 𝓞 E) ∈ I * I.map (H.bar : 𝓞 E →+* 𝓞 E) := by
    rw [hp]; exact Ideal.mem_span_singleton_self _
  have hmem := GlobalTheory.DatumInverseCharacter.mem_of_modN Dw hNmem hmod
  have hle : ((I * I.map (H.bar : 𝓞 E →+* 𝓞 E)) • ⊤ : Submodule (𝓞 E) Dw.La) ≤ I • ⊤ :=
    Submodule.smul_mono_left Ideal.mul_le_left
  have h2 : (cHalf H I - 1) • z ∈ (I • ⊤ : Submodule (𝓞 E) Dw.La) :=
    Submodule.smul_mem_smul hc1 Submodule.mem_top
  have h3 : z = cHalf H I • z - (cHalf H I - 1) • z := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  rw [h3]
  exact Submodule.sub_mem _ (hle hmem) h2
private theorem exists_forall_dvd_EF_cHalf_sub_of_linearMap {N : ℕ} {I : Ideal (𝓞 E)}
    (hp : I * I.map (H.bar : 𝓞 E →+* 𝓞 E) = Ideal.span {(N : 𝓞 E)})
    (hI : I ⊔ I.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤) (G : Dw.La →ₗ[𝓞 E] Dw.La) (t : Dw.La) :
    ∃ m : Dw.La, ∀ a : Dw.La,
      (N : ℤ) ∣ Dw.EF a (cHalf H I • m) - Dw.EF (G a) (cHalf H I • t) := by
  obtain ⟨hcJ, hc1⟩ := cHalf_spec (H := H) I hI
  obtain ⟨G', hG'⟩ := GlobalTheory.DatumInverseCharacter.exists_adjoint Dw G
  refine ⟨G' (cHalf H I • t), fun a => ?_⟩
  have h1 : ∀ a', Dw.EF (G a') (cHalf H I • t) = Dw.EF a' (G' (cHalf H I • t)) := fun a' => by
    rw [ef_swap (cHalf H I • t) (G a'), ← hG' (cHalf H I • t) a', ef_swap a' (G' (cHalf H I • t)),
      neg_neg]
  have hbar1 : H.bar (cHalf H I - 1) ∈ I.map (H.bar : 𝓞 E →+* 𝓞 E) := Ideal.mem_map_of_mem _ hc1
  have h2 : Dw.EF a (cHalf H I • G' (cHalf H I • t)) - Dw.EF (G a) (cHalf H I • t) =
      Dw.EF (G (H.bar (cHalf H I - 1) • a)) (cHalf H I • t) := by
    rw [h1, h1, Dw.adj, host_bar_bar', sub_smul, one_smul, map_sub]
  rw [h2]
  exact GlobalTheory.DatumInverseCharacter.dvd_left Dw hp hcJ t
    (by rw [map_smul]; exact Submodule.smul_mem_smul hbar1 Submodule.mem_top)
end
end GlobalTheory.ShortVal.Halves
end
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.ShortVal.Coeff
end GlobalTheory.ShortVal.Coeff
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortVal GlobalTheory.ShortVal.Halves
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
namespace GlobalTheory.ShortVal.Halves
theorem _root_.solution (N : ℕ) (hN : N ≠ 0) (I : Ideal (𝓞 E))
    (hp : I * I.map (H.bar : 𝓞 E →+* 𝓞 E) = Ideal.span {(N : 𝓞 E)})
    (hI : I ⊔ I.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤) (KJ KI : Submodule (𝓞 E) Dw.La)
    (hKJ : KJ = I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤) (hKI : KI = I • ⊤) :
    ∃ adj : ((Dw.La ⧸ KJ) ≃ₗ[𝓞 E] (Dw.La ⧸ KJ)) → ((Dw.La ⧸ KI) ≃ₗ[𝓞 E] (Dw.La ⧸ KI)),
      (∀ g g', adj (g * g') = adj g' * adj g) ∧
      ∀ (k : (Dw.La ⧸ KI) ≃ₗ[𝓞 E] (Dw.La ⧸ KI)) (kst : (Dw.La ⧸ KJ) ≃ₗ[𝓞 E] (Dw.La ⧸ KJ)),
        (∀ u v : Dw.La, ((N : ℤ) ∣ Dw.EF (qRep (kst (Submodule.Quotient.mk u))) (cHalf H I • v) -
          Dw.EF u (cHalf H I • qRep (k (Submodule.Quotient.mk v))))) ↔ k = adj kst := by
  classical
  subst hKJ hKI
  let B : (Dw.La ⧸ (I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤ : Submodule (𝓞 E) Dw.La)) →
      (Dw.La ⧸ (I • ⊤ : Submodule (𝓞 E) Dw.La)) → ZMod N :=
    fun p q => ((Dw.EF (qRep p) (cHalf H I • qRep q) : ℤ) : ZMod N)
  have key : ∀ a a' b b' : Dw.La,
      (Submodule.Quotient.mk a : Dw.La ⧸ (I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤ : Submodule (𝓞 E) Dw.La)) =
        Submodule.Quotient.mk a' →
      (Submodule.Quotient.mk b : Dw.La ⧸ (I • ⊤ : Submodule (𝓞 E) Dw.La)) = Submodule.Quotient.mk b' →
      ((Dw.EF a (cHalf H I • b) : ℤ) : ZMod N) = ((Dw.EF a' (cHalf H I • b') : ℤ) : ZMod N) := by
    intro a a' b b' hab hbb
    rw [Submodule.Quotient.eq] at hab hbb
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (dvd_EF_cHalf_sub_of_sub_mem hp hI a a' b b' hab hbb)
  have hB : ∀ a b : Dw.La, B (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      ((Dw.EF a (cHalf H I • b) : ℤ) : ZMod N) :=
    fun a b => key _ _ _ _ (qRep_mk _) (qRep_mk _)
  have hadd : ∀ p q q', B p (q + q') = B p q + B p q' := by
    intro p q q'
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    rw [← Submodule.Quotient.mk_add, hB, hB, hB, smul_add, map_add, Int.cast_add]
  have hbal : ∀ (r : 𝓞 E) p q, B p (r • q) = B (H.bar r • p) q := by
    intro r p q
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, hB, hB, Dw.adj, host_bar_bar',
      smul_comm]
  have hnd : ∀ q q', (∀ p, B p q = B p q') → q = q' := by
    intro q q' h
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    rw [Submodule.Quotient.eq]
    refine mem_ideal_smul_of_forall_dvd_EF_cHalf hN hp hI _ fun x => ?_
    have h0 := h (Submodule.Quotient.mk x)
    rw [hB, hB, ZMod.intCast_eq_intCast_iff_dvd_sub] at h0
    rw [smul_sub, map_sub]
    exact dvd_sub_comm.mp h0
  have hrep : ∀ (g : (Dw.La ⧸ (I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤ : Submodule (𝓞 E) Dw.La)) →ₗ[𝓞 E]
      (Dw.La ⧸ (I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤ : Submodule (𝓞 E) Dw.La)))
      (v : Dw.La ⧸ (I • ⊤ : Submodule (𝓞 E) Dw.La)), ∃ w, ∀ u, B (g u) v = B u w := by
    intro g v
    haveI := Dw.proj
    obtain ⟨G, hG⟩ := Module.projective_lifting_property
      ((I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤ : Submodule (𝓞 E) Dw.La).mkQ)
      (g ∘ₗ (I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤ : Submodule (𝓞 E) Dw.La).mkQ)
      (Submodule.mkQ_surjective _)
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨m, hm⟩ := exists_forall_dvd_EF_cHalf_sub_of_linearMap hp hI G t
    refine ⟨Submodule.Quotient.mk m, fun u => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have hGa : g (Submodule.Quotient.mk a) = Submodule.Quotient.mk (G a) := by
      have h0 := LinearMap.congr_fun hG a
      simpa using h0.symm
    rw [hGa, hB, hB]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (hm a)
  obtain ⟨adj, hmul, hiff⟩ := exists_adjoint (⇑H.bar) B hadd hbal hnd hrep
  refine ⟨adj, hmul, fun k kst => ?_⟩
  rw [← hiff k kst]
  have e1 : ∀ u v : Dw.La, B (kst (Submodule.Quotient.mk u)) (Submodule.Quotient.mk v) =
      ((Dw.EF (qRep (kst (Submodule.Quotient.mk u))) (cHalf H I • v) : ℤ) : ZMod N) :=
    fun u v => key _ _ _ _ rfl (qRep_mk _)
  have e2 : ∀ u v : Dw.La, B (Submodule.Quotient.mk u) (k (Submodule.Quotient.mk v)) =
      ((Dw.EF u (cHalf H I • qRep (k (Submodule.Quotient.mk v))) : ℤ) : ZMod N) :=
    fun u v => key _ _ _ _ (qRep_mk _) rfl
  constructor
  · intro h p q
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [e1, e2]
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (h u v)).symm
  · intro h u v
    have h0 := h (Submodule.Quotient.mk u) (Submodule.Quotient.mk v)
    rw [e1, e2] at h0
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h0.symm
end GlobalTheory.ShortVal.Halves
