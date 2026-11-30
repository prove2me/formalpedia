-- Prove2me | solution 1 for GlobalTheory.TSetFinCong.finite_image_tSet_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:38:09.288535+00:00
-- url     : https://prove2.me/submissions/f6aee945-76c9-4c82-a4bb-e3d8e52be61e

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteImageHeckeSetSplitPlaceCosets
import Theorems.hex_fb.hex_24.Thm_GlobalTheory_TSetFinCong_local_cong
import Theorems.hex_bb.hex_d4.Thm_GlobalTheory_TSetFinCong_natCast_le_one
import Theorems.hex_66.hex_16.Thm_GlobalTheory_TSetFinCong_cong_of_loc
import Theorems.hex_c2.hex_a6.Thm_Formalism_UG_P_glint_finite_quotient_of_dvr
import Theorems.hex_e8.hex_79.Thm_Formalism_UG_P_glint_finite_residueField
import Theorems.hex_f9.hex_ec.Thm_GlobalTheory_TSetFin_glint_int
import Theorems.hex_52.hex_52.Thm_GlobalTheory_TSetFin_triv_inv
import Theorems.hex_1c.hex_b3.Thm_GlobalTheory_TSetFin_triv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
noncomputable section
open GlobalTheory GlobalTheory.TSetFinCong
namespace GlobalTheory.TSetFinCong
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
    (J : Subgroup (Formalism.AUTREP.GAf L n)), (∃ N : ℕ, 0 < N ∧ ∀ κ, Formalism.L2.NG.Cong L n N κ → κ ∈ J) →
    ∀ (s : ReciprocityTheory.Aut.SplitPlace L) (ϖ : s.v.adicCompletion (NumberField.maximalRealSubfield L)) (k : ℕ),
    Formalism.AUTREP.IsUnif L s.v ϖ →
    ((fun x : Formalism.AUTREP.GAf L n => (x : Formalism.AUTREP.GAf L n ⧸ J)) '' Formalism.AUTREP.tSet L n s ϖ k).Finite := by
  intro L _ _ _ n J hJ s ϖ k hϖ
  classical
  obtain ⟨N, hN, hJN⟩ := hJ
  have hunif : Valued.v ϖ = WithZero.exp (-1 : ℤ) := hϖ
  have hϖ1 : Valued.v ϖ ≤ 1 := by
    rw [hunif, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
  have hϖ0 : ϖ ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hunif; exact WithZero.coe_ne_zero hunif.symm
  have hN0 : (N : s.v.adicCompletion (maximalRealSubfield L)) ≠ 0 := by
    rw [← map_natCast s.i N]; exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hN.ne')
  let μ : s.v.adicCompletionIntegers (maximalRealSubfield L) :=
    ⟨(N : s.v.adicCompletion (maximalRealSubfield L)) * ϖ,
      by rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul]; exact mul_le_one' (natCast_le_one s.v N) hϖ1⟩
  have hμ : μ ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    exact mul_ne_zero hN0 hϖ0 this
  haveI : Finite (s.v.adicCompletionIntegers (maximalRealSubfield L) ⧸ Ideal.span {μ}) :=
    Formalism.UG.P.glint_finite_quotient_of_dvr (Formalism.UG.P.glint_finite_residueField s.v) _
      (by rwa [Ne, Ideal.span_singleton_eq_bot])
  let K := s.v.adicCompletion (maximalRealSubfield L)
  let Q := s.v.adicCompletionIntegers (maximalRealSubfield L) ⧸ Ideal.span {μ}
  let c : K → Q := fun y => if h : Valued.v y ≤ 1 then
    Ideal.Quotient.mk _ ⟨y, by rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact h⟩ else 0
  have hc : ∀ y y' : K, Valued.v y ≤ 1 → Valued.v y' ≤ 1 → c y = c y' →
      ∃ e : K, Valued.v e ≤ 1 ∧ y' = y + ((N : K) * ϖ) * e := by
    intro y y' hy hy' hcy
    simp only [c, dif_pos hy, dif_pos hy'] at hcy
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hcy.symm)
    refine ⟨(a : K), a.2, ?_⟩
    have := congrArg Subtype.val ha
    simp only [μ, MulMemClass.coe_mul, AddSubgroupClass.coe_sub] at this
    rw [mul_comm _ (a : K), this]; ring
  have hmat : ∀ M M' : Matrix (Fin n) (Fin n) K, IntM M → IntM M' →
      (fun i j => c (M i j)) = (fun i j => c (M' i j)) →
      ∃ E : Matrix (Fin n) (Fin n) K, IntM E ∧ M' = M + ((N : K) * ϖ) • E := by
    intro M M' hM hM' hMM
    have : ∀ i j, ∃ e : K, Valued.v e ≤ 1 ∧ M' i j = M i j + ((N : K) * ϖ) * e := fun i j =>
      hc _ _ (hM i j) (hM' i j) (congrFun (congrFun hMM i) j)
    choose E hE1 hE2 using this
    exact ⟨Matrix.of E, hE1, by ext i j; simp [hE2]⟩
  let cl : GAf L n → (Fin n → Fin n → Q) × (Fin n → Fin n → Q) := fun x =>
    if h : x ∈ tSet L n s ϖ k then
      (fun i j => c (((h.2.choose : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j),
       fun i j => c (((h.2.choose_spec.2.choose : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j))
    else 0
  have key : ∀ x ∈ tSet L n s ϖ k, ∀ x' ∈ tSet L n s ϖ k, cl x = cl x' → (x : GAf L n ⧸ J) = x' := by
    intro x hx x' hx' hcl
    simp only [cl, dif_pos hx, dif_pos hx', Prod.mk.injEq] at hcl
    have ha := hx.2.choose_spec.1
    have hb := hx.2.choose_spec.2.choose_spec.1
    have hg := hx.2.choose_spec.2.choose_spec.2
    have ha' := hx'.2.choose_spec.1
    have hb' := hx'.2.choose_spec.2.choose_spec.1
    have hg' := hx'.2.choose_spec.2.choose_spec.2
    set a := hx.2.choose
    set b := hx.2.choose_spec.2.choose
    set a' := hx'.2.choose
    set b' := hx'.2.choose_spec.2.choose
    have ia := GlobalTheory.TSetFin.glint_int ha
    have ib := GlobalTheory.TSetFin.glint_int hb
    have ia' := GlobalTheory.TSetFin.glint_int ha'
    have ib' := GlobalTheory.TSetFin.glint_int hb'
    obtain ⟨E, hE, eE⟩ := hmat _ _ ia.1 ia'.1 hcl.1
    obtain ⟨F', hF, eF⟩ := hmat _ _ ib.1 ib'.1 hcl.2
    obtain ⟨E2, hE2, eE2⟩ := hmat _ _ ia'.1 ia.1 hcl.1.symm
    obtain ⟨F2, hF2, eF2⟩ := hmat _ _ ib'.1 ib.1 hcl.2.symm
    have h1 := local_cong ϖ k N hϖ1 hϖ0 a a' b b' _ _ ia.2 ib.2 ib'.1 E F' hE hF eE eF hg hg'
    have h2 := local_cong ϖ k N hϖ1 hϖ0 a' a b' b _ _ ia'.2 ib'.2 ib.1 E2 F2 hE2 hF2 eE2 eF2 hg' hg
    rw [QuotientGroup.eq]
    apply hJN
    have htriv : TrivOutside {s.v} (x⁻¹ * x') := GlobalTheory.TSetFin.triv_mul (GlobalTheory.TSetFin.triv_inv hx.1) hx'.1
    refine cong_of_loc s N hN _ htriv ?_ ?_
    · rw [map_mul, map_inv]; exact h1
    · rw [mul_inv_rev, inv_inv, map_mul, map_inv]; exact h2
  let g : GAf L n ⧸ J → (Fin n → Fin n → Q) × (Fin n → Fin n → Q) := fun q =>
    if h : ∃ x ∈ tSet L n s ϖ k, (x : GAf L n ⧸ J) = q then cl h.choose else 0
  refine Set.Finite.of_finite_image (f := g) (Set.toFinite _) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hgg
  have h : ∃ y ∈ tSet L n s ϖ k, (y : GAf L n ⧸ J) = x := ⟨x, hx, rfl⟩
  have h' : ∃ y ∈ tSet L n s ϖ k, (y : GAf L n ⧸ J) = x' := ⟨x', hx', rfl⟩
  simp only [g, dif_pos h, dif_pos h'] at hgg
  show (x : GAf L n ⧸ J) = x'
  rw [← h.choose_spec.2, ← h'.choose_spec.2]
  exact key _ h.choose_spec.1 _ h'.choose_spec.1 hgg
end GlobalTheory.TSetFinCong
