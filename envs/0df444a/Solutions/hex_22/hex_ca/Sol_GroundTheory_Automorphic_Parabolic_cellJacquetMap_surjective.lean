-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.cellJacquetMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:45:36.938405+00:00
-- url     : https://prove2.me/submissions/15dd5a29-14da-426c-860a-bd5d1adc533c

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Theorems.hex_9c.hex_3a.Thm_GroundTheory_Automorphic_Parabolic_exists_bump_mem_range
import Theorems.hex_f9.hex_e4.Thm_GroundTheory_Automorphic_Parabolic_eq_on_cellDoubleCoset
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_a1.hex_3c.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_antitone
import Theorems.hex_df.hex_64.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_le
import Theorems.hex_dc.hex_bc.Thm_GroundTheory_Automorphic_GLnLocal_hasBasis_nhds_one
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_76.hex_ee.Thm_GroundTheory_Automorphic_Parabolic_exists_congruence_fixed
import Theorems.hex_2a.hex_73.Thm_GroundTheory_Automorphic_Parabolic_exists_finset_levi_eq_mul
import Theorems.hex_b0.hex_2d.Thm_GroundTheory_Automorphic_Parabolic_isClosed_levi
import Theorems.hex_2c.hex_00.Thm_GroundTheory_Automorphic_Parabolic_relIndex_ne_zero_of_isCompact_of_isOpen
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_70.hex_74.Thm_GroundTheory_Automorphic_mem_indSpace
import Theorems.hex_e9.hex_41.Thm_P2M_GroundTheory_Automorphic_Parabolic_leviProj_mem_congruenceSubgroup__c7c7a3a01a19
import Theorems.hex_fc.hex_4f.Thm_P2M_GroundTheory_Automorphic_Parabolic_sqrtModular_of_mem_integralGL__ab04268b5096
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W}
variable {Y : Set (GL (Fin n) F)} (hYo : IsOpen Y)
  (hCY : closure (doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ)) ∩ Y = doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ))
  (hYP : ∀ p ∈ blockUpper F n β, ∀ g ∈ Y, p * g ∈ Y)
  (hYQ : ∀ g ∈ Y, ∀ q ∈ blockUpper F n γ, g * q ∈ Y)
include hYo hCY hYP hYQ
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (hσ : IsSmooth σ) :
    Function.Surjective (cellJacquetMap γ w σ hYo hCY) := by
  classical
  intro φ
  suffices hφ : φ ∈ LinearMap.range (cellJacquetMap γ w σ hYo hCY) by
    obtain ⟨f, hf⟩ := hφ
    exact ⟨f, hf⟩
  set R := LinearMap.range (cellJacquetMap γ w σ hYo hCY)
  set mk := Representation.Coinvariants.mk (cellRepA β γ w σ)
  obtain ⟨-, K, hKo, hKφ⟩ := (mem_indSpace).1 φ.2
  obtain ⟨U', hU'o, hU'⟩ := isOpen_induced_iff.1 hKo
  have h1U : (1 : GL (Fin n) F) ∈ U' := by
    have : (1 : levi F n γ) ∈ (K : Set (levi F n γ)) := K.one_mem
    rw [← hU'] at this
    exact this
  obtain ⟨j₀, -, hj₀⟩ := (hasBasis_nhds_one F n).mem_iff.1 (hU'o.mem_nhds h1U)
  have hinv : ∀ J ≥ j₀, ∀ g k : levi F n γ, (k : GL (Fin n) F) ∈ congruenceSubgroup F n J →
      (φ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) (g * k) =
        (φ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) g := by
    intro J hJ g k hk
    refine hKφ k ?_ g
    have : k ∈ Subtype.val ⁻¹' U' := hj₀ (congruenceSubgroup_antitone F n hJ hk)
    rw [hU'] at this
    exact this
  obtain ⟨T, hT, hTcov⟩ := exists_finset_levi_eq_mul (F := F) (β := β) (γ := γ) (w := w) j₀

  have hlift : ∀ m : levi F n γ, ∃ v : W, ∃ j : ℕ,
      mk v = (φ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) m ∧
      ∀ J ≥ j, ∀ p : blockUpper F n β, (p : GL (Fin n) F) ∈ congruenceSubgroup F n J →
        inflateTwist F n β σ p v = v := by
    intro m
    obtain ⟨v, hv⟩ := Representation.Coinvariants.mk_surjective _
      ((φ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) m)
    obtain ⟨j, hj⟩ := exists_congruence_fixed hσ v
    refine ⟨v, j, hv, fun J hJ p hp => ?_⟩
    have hpj : (p : GL (Fin n) F) ∈ congruenceSubgroup F n j := congruenceSubgroup_antitone F n hJ hp
    rw [inflateTwist_apply, sqrtModular_of_mem_integralGL' (congruenceSubgroup_le F n j hpj),
      one_smul]
    exact hj _ (leviProj_mem_congruenceSubgroup' hpj)
  choose lv lj hlv using hlift
  let jj : GL (Fin n) F → ℕ := fun g => if h : g ∈ levi F n γ then lj ⟨g, h⟩ else 0
  set J := max j₀ (T.sup jj)
  have hJj₀ : j₀ ≤ J := le_max_left _ _

  set K₁ := levi F n γ ⊓ congruenceSubgroup F n j₀
  set L := (congruenceSubgroup F n J).subgroupOf K₁
  have hK₁ : IsCompact (K₁ : Set (GL (Fin n) F)) := by
    rw [Subgroup.coe_inf]
    exact (isCompact_congruenceSubgroup F n j₀).inter_left isClosed_levi
  have hLfin : L.index ≠ 0 :=
    relIndex_ne_zero_of_isCompact_of_isOpen hK₁ (isOpen_congruenceSubgroup F n J)
  have : L.FiniteIndex := ⟨hLfin⟩
  let _ := Fintype.ofFinite (K₁ ⧸ L)
  set Rf : Finset (GL (Fin n) F) := Finset.univ.image fun q : K₁ ⧸ L => ((Quotient.out q : K₁) : GL (Fin n) F)
  have hRf : ∀ r ∈ Rf, r ∈ K₁ := by
    intro r hr
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    exact (Quotient.out q).2
  have hRfcov : ∀ k ∈ K₁, ∃ r ∈ Rf, ∃ k' ∈ levi F n γ ⊓ congruenceSubgroup F n J, k = r * k' := by
    intro k hk
    set q : K₁ ⧸ L := QuotientGroup.mk ⟨k, hk⟩
    have hq : (Quotient.out q : K₁)⁻¹ * ⟨k, hk⟩ ∈ L := by
      rw [← QuotientGroup.eq]
      exact QuotientGroup.out_eq' q
    refine ⟨(Quotient.out q : K₁), Finset.mem_image_of_mem _ (Finset.mem_univ q),
      ((Quotient.out q : K₁) : GL (Fin n) F)⁻¹ * k, ⟨?_, Subgroup.mem_subgroupOf.1 hq⟩, by group⟩
    exact (levi F n γ).mul_mem ((levi F n γ).inv_mem (Quotient.out q).2.1) hk.1

  have hsmem : ∀ x ∈ T ×ˢ Rf, x.1 * x.2 ∈ levi F n γ ⊓ integralGL F n := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    obtain ⟨ht1, ht2⟩ := hT x.1 h1
    obtain ⟨hr1, hr2⟩ := hRf x.2 h2
    exact ⟨(levi F n γ).mul_mem ht1 hr1,
      (integralGL F n).mul_mem ht2 (congruenceSubgroup_le F n j₀ hr2)⟩
  have hlj : ∀ t (ht : t ∈ T), lj ⟨t, (hT t ht).1⟩ ≤ J := by
    intro t ht
    have : jj t = lj ⟨t, (hT t ht).1⟩ := dif_pos (hT t ht).1
    rw [← this]
    exact (Finset.le_sup ht).trans (le_max_right _ _)

  have hbump : ∀ x, ∀ hx : x ∈ T ×ˢ Rf, ∃ χ ∈ R,
      (∀ m : levi F n γ, (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) m ≠ 0 →
        ∃ b ∈ cellLeviParabolic F β γ w, ∃ k ∈ levi F n γ ⊓ congruenceSubgroup F n J,
          (m : GL (Fin n) F) = b * (x.1 * x.2) * k) ∧
      (∀ k : levi F n γ, (k : GL (Fin n) F) ∈ congruenceSubgroup F n J →
        (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ))
          (⟨x.1 * x.2, (hsmem x hx).1⟩ * k) =
        (φ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ))
          (⟨x.1 * x.2, (hsmem x hx).1⟩ * k)) := by
    intro x hx
    have ht := (Finset.mem_product.1 hx).1
    have hr := (Finset.mem_product.1 hx).2
    obtain ⟨χ, hχR, hχ1, hχ2⟩ := exists_bump_mem_range hYo hCY hYQ hYP J
      ((hlv ⟨x.1, (hT x.1 ht).1⟩).2 J (hlj x.1 ht)) (hsmem x hx)
    refine ⟨χ, hχR, hχ1, fun k hk => ?_⟩
    rw [hχ2 k hk, (hlv ⟨x.1, (hT x.1 ht).1⟩).1, hinv J hJj₀ _ k hk]
    have e : (⟨x.1 * x.2, (hsmem x hx).1⟩ : levi F n γ) =
        ⟨x.1, (hT x.1 ht).1⟩ * ⟨x.2, (hRf x.2 hr).1⟩ := rfl
    rw [e, hinv j₀ le_rfl _ _ (hRf x.2 hr).2]

  have key : ∀ P' : Finset (GL (Fin n) F × GL (Fin n) F), P' ⊆ T ×ˢ Rf →
      ∀ ψ : indSpace (cellLeviSub F β γ w) (cellInducing β γ w σ),
      (∀ g k : levi F n γ, (k : GL (Fin n) F) ∈ congruenceSubgroup F n J →
        (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) (g * k) =
          (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) g) →
      (∀ m : levi F n γ, (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) m ≠ 0 →
        ∃ x ∈ P', ∃ b ∈ cellLeviParabolic F β γ w, ∃ k ∈ levi F n γ ⊓ congruenceSubgroup F n J,
          (m : GL (Fin n) F) = b * (x.1 * x.2) * k) →
      (∀ x ∈ P', ∀ hx : x.1 * x.2 ∈ levi F n γ,
        (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) ⟨x.1 * x.2, hx⟩ = 0 ∨
        (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) ⟨x.1 * x.2, hx⟩ =
          (φ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) ⟨x.1 * x.2, hx⟩) →
      ψ ∈ R := by
    intro P'
    induction P' using Finset.induction_on with
    | empty =>
      intro _ ψ _ hsupp _
      have : ψ = 0 := Subtype.ext (funext fun m => by
        by_contra h
        obtain ⟨x, hx, -⟩ := hsupp m h
        exact Finset.notMem_empty x hx)
      rw [this]
      exact R.zero_mem
    | insert x P₀ hxP₀ ih =>
      intro hsub ψ hψinv hψsupp hψval
      have hxmem : x ∈ T ×ˢ Rf := hsub (Finset.mem_insert_self x P₀)
      have hsub₀ : P₀ ⊆ T ×ˢ Rf := (Finset.subset_insert x P₀).trans hsub
      set sM : levi F n γ := ⟨x.1 * x.2, (hsmem x hxmem).1⟩
      obtain ⟨χ, hχR, hχ1, hχ2⟩ := hbump x hxmem
      rcases hψval x (Finset.mem_insert_self x P₀) (hsmem x hxmem).1 with h0 | hφv
      ·
        apply ih hsub₀ ψ hψinv _ (fun x' hx' => hψval x' (Finset.mem_insert_of_mem hx'))
        intro m hm
        obtain ⟨x', hx', hrest⟩ := hψsupp m hm
        rcases Finset.mem_insert.1 hx' with rfl | hx'₀
        · exfalso
          apply hm
          have := eq_on_cellDoubleCoset (ψ₁ := (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ))) (ψ₂ := 0) ψ.2
            (indSpace _ _).zero_mem (s := sM) (J := J)
            (fun k hk => by rw [hψinv sM k hk, h0]; rfl) hrest
          exact this
        · exact ⟨x', hx'₀, hrest⟩
      ·
        have hψχ : ψ - χ ∈ R → ψ ∈ R := fun h => by
          have := R.add_mem h hχR
          rwa [sub_add_cancel] at this
        apply hψχ
        have hagree : ∀ m : levi F n γ, (∃ b ∈ cellLeviParabolic F β γ w,
            ∃ k ∈ levi F n γ ⊓ congruenceSubgroup F n J,
              (m : GL (Fin n) F) = b * (x.1 * x.2) * k) →
            (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) m =
              (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) m := by
          intro m hm
          exact eq_on_cellDoubleCoset ψ.2 χ.2 (s := sM) (J := J)
            (fun k hk => by rw [hχ2 k hk, hψinv sM k hk, hinv J hJj₀ sM k hk]; exact hφv) hm
        apply ih hsub₀ (ψ - χ)
        · intro g k hk
          show (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) (g * k) - (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) (g * k) =
            (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) g - (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) g
          have hχinv : (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) (g * k) =
              (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) g := by
            by_cases hg : ∃ b ∈ cellLeviParabolic F β γ w,
                ∃ k' ∈ levi F n γ ⊓ congruenceSubgroup F n J,
                  (g : GL (Fin n) F) = b * (x.1 * x.2) * k'
            · obtain ⟨b, hb, k', hk', he⟩ := hg
              have hgk : ∃ b ∈ cellLeviParabolic F β γ w,
                  ∃ k'' ∈ levi F n γ ⊓ congruenceSubgroup F n J,
                    ((g * k : levi F n γ) : GL (Fin n) F) = b * (x.1 * x.2) * k'' :=
                ⟨b, hb, k' * k, (levi F n γ ⊓ congruenceSubgroup F n J).mul_mem hk' ⟨k.2, hk⟩,
                  by rw [Subgroup.coe_mul, he]; group⟩
              rw [← hagree (g * k) hgk, ← hagree g ⟨b, hb, k', hk', he⟩, hψinv g k hk]
            · have hgk : ¬ ∃ b ∈ cellLeviParabolic F β γ w,
                  ∃ k'' ∈ levi F n γ ⊓ congruenceSubgroup F n J,
                    ((g * k : levi F n γ) : GL (Fin n) F) = b * (x.1 * x.2) * k'' := by
                rintro ⟨b, hb, k'', hk'', he⟩
                refine hg ⟨b, hb, k'' * (k : GL (Fin n) F)⁻¹,
                  (levi F n γ ⊓ congruenceSubgroup F n J).mul_mem hk''
                    ((levi F n γ ⊓ congruenceSubgroup F n J).inv_mem ⟨k.2, hk⟩), ?_⟩
                calc (g : GL (Fin n) F) = ((g * k : levi F n γ) : GL (Fin n) F) *
                      (k : GL (Fin n) F)⁻¹ := by simp
                  _ = _ := by rw [he]; group
              have e1 : (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) (g * k) = 0 := by
                by_contra h
                exact hgk (hχ1 _ h)
              have e2 : (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) g = 0 := by
                by_contra h
                exact hg (hχ1 _ h)
              rw [e1, e2]
          rw [hψinv g k hk, hχinv]
        · intro m hm
          have hm' : (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) m -
              (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) m ≠ 0 := hm
          by_cases hD : ∃ b ∈ cellLeviParabolic F β γ w,
              ∃ k ∈ levi F n γ ⊓ congruenceSubgroup F n J, (m : GL (Fin n) F) = b * (x.1 * x.2) * k
          · exact absurd (by rw [hagree m hD, sub_self]) hm'
          · have hχm : (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) m = 0 := by
              by_contra h
              exact hD (hχ1 m h)
            rw [hχm, sub_zero] at hm'
            obtain ⟨x', hx', hrest⟩ := hψsupp m hm'
            rcases Finset.mem_insert.1 hx' with rfl | hx'₀
            · exact absurd hrest hD
            · exact ⟨x', hx'₀, hrest⟩
        · intro x' hx' hx'l
          show (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) ⟨x'.1 * x'.2, hx'l⟩ - (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) ⟨x'.1 * x'.2, hx'l⟩ = 0 ∨
            (ψ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) ⟨x'.1 * x'.2, hx'l⟩ - (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) ⟨x'.1 * x'.2, hx'l⟩ =
              (φ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) ⟨x'.1 * x'.2, hx'l⟩
          by_cases hD : ∃ b ∈ cellLeviParabolic F β γ w,
              ∃ k ∈ levi F n γ ⊓ congruenceSubgroup F n J,
                ((⟨x'.1 * x'.2, hx'l⟩ : levi F n γ) : GL (Fin n) F) = b * (x.1 * x.2) * k
          · left
            rw [hagree _ hD, sub_self]
          · have hχm : (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ))
                ⟨x'.1 * x'.2, hx'l⟩ = 0 := by
              by_contra h
              exact hD (hχ1 _ h)
            rw [hχm, sub_zero]
            exact hψval x' (Finset.mem_insert_of_mem hx') hx'l

  apply key (T ×ˢ Rf) subset_rfl φ (fun g k hk => hinv J hJj₀ g k hk)
  · intro m _
    obtain ⟨b, hb, t, ht, k, hk, he⟩ := hTcov m m.2
    have hk₁ : k ∈ K₁ := ⟨(Subgroup.mem_inf.1 hk).1, (Subgroup.mem_inf.1 hk).2⟩
    obtain ⟨r, hr, k', hk', hkr⟩ := hRfcov k hk₁
    refine ⟨(t, r), Finset.mem_product.2 ⟨ht, hr⟩, b, hb, k', hk', ?_⟩
    rw [he, hkr]
    group
  · intro x _ hx
    exact Or.inr rfl
end GroundTheory.Automorphic.Parabolic
