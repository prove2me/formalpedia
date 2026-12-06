-- Prove2me | solution 1 for GlobalTheory.CompRed.typeSp_decomp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:09:37.280045+00:00
-- url     : https://prove2.me/submissions/2f456874-78d2-437a-abe7-5428717a457d

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_ab.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCongruenceConjContainsCongruence
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicParts
import Definitions.hex_5c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPeterssonStatement
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWtExistsInvFormStatement
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInner
import Theorems.hex_cf.hex_3f.Thm_GlobalTheory_AlgFormsFin_fixedForms_finite
import Theorems.hex_6e.hex_d7.Thm_GlobalTheory_CompRed_indep_of_orth
import Theorems.hex_24.hex_bd.Thm_GlobalTheory_CompRed_isoTyp_eq
import Theorems.hex_52.hex_af.Thm_GlobalTheory_CompRed_isoTyp_le
import Theorems.hex_d3.hex_b3.Thm_GlobalTheory_CompRed_isoTyp_orth
import Theorems.hex_4e.hex_54.Thm_GlobalTheory_CompRed_isoTyp_subrep
import Theorems.hex_09.hex_ca.Thm_GlobalTheory_CompRed_le_isoTyp
import Theorems.hex_61.hex_ce.Thm_GlobalTheory_CompRed_mem_sSup_irrRep
import Theorems.hex_5e.hex_8e.Thm_GlobalTheory_CompRed_pos_zero
import Theorems.hex_bc.hex_4d.Thm_GlobalTheory_CompRed_proj_typeSp
import Theorems.hex_8e.hex_f5.Thm_GlobalTheory_T_class_sum_eq_const_mul_petersson
import Theorems.hex_ad.hex_d7.Thm_GlobalTheory_T_finite_doubleCosets_definiteUnitary_maximalLevel
import Theorems.hex_b7.hex_35.Thm_GlobalTheory_TypeOrthogonality_proj_all
import Theorems.hex_9d.hex_b1.Thm_P2M_GlobalTheory_T_algWt_exists_invForm__2b9a4c6a7ef4
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompRed
open GlobalTheory.CoefDuty
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (J : Subgroup (GAf L n)) (χ : J →* ℂˣ), (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) → FiniteDimensional ℂ (NG.TypeSp a.ρ J χ) ∧ ∃ (ι : Type) (_ : Finite ι) (S : ι → Submodule ℂ (GAf L n → a.W)), (∀ i, NG.IsIrrRep a.ρ (S i)) ∧ (∀ i i', NG.IsoRep (S i) (S i') → i = i') ∧ (∀ S', NG.IsIrrRep a.ρ S' → NG.isoTyp a.ρ S' ⊓ NG.TypeSp a.ρ J χ ≠ ⊥ → ∃ i, NG.IsoRep (S i) S') ∧ (∀ i, NG.isoTyp a.ρ (S i) ⊓ NG.TypeSp a.ρ J χ ≠ ⊥) ∧ iSupIndep (fun i => NG.isoTyp a.ρ (S i)) ∧ ⨆ i, NG.isoTyp a.ρ (S i) ⊓ NG.TypeSp a.ρ J χ = NG.TypeSp a.ρ J χ := by
  intro L _ _ _ n a J χ hlev
  classical
  obtain ⟨N, hN, hNJ⟩ := hlev
  haveI hW : FiniteDimensional ℂ a.W := a.alg.1
  have hT := GlobalTheory.T.finite_doubleCosets_definiteUnitary_maximalLevel L n
  have hfin : ∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ
      {f | f ∈ NG.AFall L n a.ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g}) := by
    intro M hM
    haveI := GlobalTheory.AlgFormsFin.fixedForms_finite L n a.ρ hT hM
    refine Submodule.finiteDimensional_of_le (S₂ := GlobalTheory.AlgFormsFin.fixedForms L n a.ρ M) (Submodule.span_le.2 ?_)
    rintro f ⟨hf, hκ⟩
    exact ⟨hf.1, hκ⟩
  obtain ⟨β, hβ⟩ := GlobalTheory.T.algWt_exists_invForm' L n a
  obtain ⟨B, hB, -⟩ := GlobalTheory.T.class_sum_eq_const_mul_petersson L n a β hβ
  have hG : GlobalTheory.TypeOrthogonality.Good a.ρ B := hB
  set V := NG.TypeSp a.ρ J χ with hVdef
  have hVA : V ≤ NG.AFall L n a.ρ := fun f hf => hf.1
  have hVle : V ≤ Submodule.span ℂ {f | f ∈ NG.AFall L n a.ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g} := by
    intro f hf
    refine Submodule.subset_span ⟨hf.1, fun κ hκ g => ?_⟩
    obtain ⟨hJ, h1⟩ := hNJ κ hκ
    have := congrFun (hf.2 ⟨κ, hJ⟩) g
    rw [h1] at this
    simpa [NG.rt] using this
  haveI : FiniteDimensional ℂ ↥(Submodule.span ℂ {f | f ∈ NG.AFall L n a.ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g}) := hfin N hN
  haveI hVfd : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hVle
  refine ⟨hVfd, ?_⟩

  let P : Set (Submodule ℂ (GAf L n → a.W)) := {q | q ≠ ⊥ ∧ ∃ S, NG.IsIrrRep a.ρ S ∧ q = NG.isoTyp a.ρ S ⊓ V}
  have hPorth : ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → ∀ x ∈ q, ∀ y ∈ q', B x y = 0 := by
    rintro q ⟨-, S, hS, rfl⟩ q' ⟨-, S', hS', rfl⟩ hne x hx y hy
    by_cases hi : NG.IsoRep S S'
    · exact absurd (by rw [isoTyp_eq hS.1.stable hi]) hne
    · exact isoTyp_orth hG hfin hS hS' hi x hx.1 y hy.1
  have hPfin : Finite P := by
    let t : P → Submodule ℂ V := fun q => (q : Submodule ℂ (GAf L n → a.W)).comap V.subtype
    have hind : iSupIndep t := by
      refine indep_of_orth (fun x : V => (B x).comp V.subtype) t (fun i x _ h0 => ?_) (fun i j hij x hx y hy => ?_)
      · exact Subtype.ext (pos_zero hG (hVA x.2) h0)
      · exact hPorth i i.2 j j.2 (fun e => hij (Subtype.ext e)) x hx y hy
    have hf := Submodule.finite_ne_bot_of_iSupIndep hind
    have hall : ∀ q : P, t q ≠ ⊥ := by
      rintro ⟨q, hq0, S, hS, rfl⟩ h
      apply hq0
      rw [eq_bot_iff]
      intro x hx
      have : (⟨x, hx.2⟩ : V) ∈ t ⟨_, hq0, S, hS, rfl⟩ := hx
      rw [h, Submodule.mem_bot] at this
      exact (Submodule.mem_bot ℂ).2 (congrArg Subtype.val this)
    have : (Set.univ : Set P).Finite := hf.subset fun q _ => hall q
    exact Set.finite_univ_iff.1 this
  have hPspec : ∀ q : P, ∃ S, NG.IsIrrRep a.ρ S ∧ (q : Submodule ℂ (GAf L n → a.W)) = NG.isoTyp a.ρ S ⊓ V :=
    fun q => q.2.2
  choose S hSirr hSq using hPspec
  have hinj : ∀ i i' : P, NG.IsoRep (S i) (S i') → i = i' := by
    intro i i' h
    apply Subtype.ext
    rw [hSq i, hSq i', isoTyp_eq (hSirr i).1.stable h]
  have hcover : ∀ S', NG.IsIrrRep a.ρ S' → NG.isoTyp a.ρ S' ⊓ V ≠ ⊥ → ∃ i, NG.IsoRep (S i) S' := by
    intro S' hS' hne
    let i : P := ⟨_, hne, S', hS', rfl⟩
    refine ⟨i, ?_⟩
    by_contra hni
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxi : x ∈ (i : Submodule ℂ (GAf L n → a.W)) := hx
    rw [hSq i] at hxi
    exact hx0 (pos_zero hG (hVA hx.2) (isoTyp_orth hG hfin (hSirr i) hS' hni x hxi.1 x hx.1))
  have hne : ∀ i : P, NG.isoTyp a.ρ (S i) ⊓ V ≠ ⊥ := fun i => by rw [← hSq i]; exact i.2.1
  have horth : ∀ i j : P, i ≠ j → ∀ x ∈ NG.isoTyp a.ρ (S i), ∀ y ∈ NG.isoTyp a.ρ (S j), B x y = 0 :=
    fun i j hij => isoTyp_orth hG hfin (hSirr i) (hSirr j) (fun h => hij (hinj i j h))
  have hindep : iSupIndep fun i : P => NG.isoTyp a.ρ (S i) :=
    indep_of_orth (fun x => B x) _ (fun i x hx h0 => pos_zero hG (isoTyp_le _ hx) h0) horth
  refine ⟨P, hPfin, S, hSirr, hinj, hcover, hne, hindep, ?_⟩
  haveI : Fintype P := Fintype.ofFinite P
  refine le_antisymm (iSup_le fun i => inf_le_right) fun x hx => ?_
  have hxA : x ∈ NG.AFall L n a.ρ := hx.1
  have hproj : ∀ i : P, ∃ p ∈ NG.isoTyp a.ρ (S i), ∀ w ∈ NG.isoTyp a.ρ (S i), B (x - p) w = 0 :=
    fun i => GlobalTheory.TypeOrthogonality.proj_all hG hfin (isoTyp_subrep (S i)) x hxA
  choose p hpmem hpo using hproj
  have hpV : ∀ i, p i ∈ V := fun i => proj_typeSp hG (isoTyp_subrep (S i)) hx (hpmem i) (hpo i)
  have hsum : ∑ i, p i ∈ ⨆ i : P, NG.isoTyp a.ρ (S i) ⊓ V :=
    Submodule.sum_mem _ fun i _ => (le_iSup (fun i : P => NG.isoTyp a.ρ (S i) ⊓ V) i) ⟨hpmem i, hpV i⟩
  set y := x - ∑ i, p i with hy
  have hyV : y ∈ V := V.sub_mem hx (V.sum_mem fun i _ => hpV i)
  have hyA : y ∈ NG.AFall L n a.ρ := hVA hyV
  have hy1 : ∀ i : P, ∀ w ∈ NG.isoTyp a.ρ (S i), B y w = 0 := by
    intro i w hw
    have e : B y w = B (x - p i) w - ∑ j ∈ Finset.univ.erase i, B (p j) w := by
      simp only [hy, map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [e, hpo i w hw, Finset.sum_eq_zero fun j hj => horth j i (Finset.ne_of_mem_erase hj) _ (hpmem j) w hw,
      sub_zero]
  have hy2 : ∀ U, NG.IsIrrRep a.ρ U → ∀ w ∈ U, B y w = 0 := by
    intro U hU w hw
    obtain ⟨q, hq, hqo⟩ := GlobalTheory.TypeOrthogonality.proj_all hG hfin (isoTyp_subrep U) y hyA
    have hqV : q ∈ V := proj_typeSp hG (isoTyp_subrep U) hyV hq hqo
    by_cases hq0 : q = 0
    · have := hqo w (le_isoTyp hU hw)
      rwa [hq0, sub_zero] at this
    · have hne' : NG.isoTyp a.ρ U ⊓ V ≠ ⊥ := fun h => hq0 (by
        have : q ∈ NG.isoTyp a.ρ U ⊓ V := ⟨hq, hqV⟩
        rwa [h, Submodule.mem_bot] at this)
      obtain ⟨i, hi⟩ := hcover U hU hne'
      refine hy1 i w ?_
      rw [isoTyp_eq (hSirr i).1.stable hi]
      exact le_isoTyp hU hw
  have hyS := mem_sSup_irrRep L n a B hB hfin y hyA
  have hle : sSup {S | NG.IsIrrRep a.ρ S} ≤ LinearMap.ker (B y) := sSup_le fun U hU w hw => hy2 U hU w hw
  have hy0 : y = 0 := pos_zero hG hyA (hle hyS)
  have : x = ∑ i, p i := by rw [← sub_eq_zero]; exact hy0
  rw [this]
  exact hsum
