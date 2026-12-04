-- Prove2me | solution 1 for GlobalTheory.DetInv.span_wedge_lie_fil_eq_smul_detLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:42:30.722689+00:00
-- url     : https://prove2.me/submissions/9d3c9a4b-4837-4eef-a863-1ff5382842bd

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_33.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisQuotientLatticeEigenStatement
import Definitions.hex_d2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantPropertyStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInterStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonicalStatement
import Definitions.hex_4e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrankStatement
import Definitions.hex_d4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationHerbrandEigenspaceStatement
import Definitions.hex_5c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiEigenSublatticeFreeEqDifferentScaledStatement
import Definitions.hex_48.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationOfLsmulShiftStatement
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanOfIsLatticeBasis
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationOfComponentsMemEigenSpanStatement
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Theorems.hex_84.hex_46.Thm_GlobalTheory_FrameModel_isFiltration_modelLattice_ker
import Theorems.hex_65.hex_ab.Thm_GlobalTheory_FrameModel_mulVec_eq_zero_iff_mem_filSpace
import Theorems.hex_77.hex_71.Thm_GlobalTheory_FrameModel_finrank_add_finrank_map_eig
import Theorems.hex_67.hex_d7.Thm_GlobalTheory_FrameModel_isLatticeBasis_lie
import Theorems.hex_42.hex_7e.Thm_GlobalTheory_FrameModel_det_append_eq_mul_det
import Theorems.hex_d9.hex_a2.Thm_GlobalTheory_FrameModel_alternating_apply_eq_det_smul
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_FrameModel_isLatticeBasis_map
import Theorems.hex_74.hex_cd.Thm_GlobalTheory_FrameModel_eq_zero_of_apply_eq_zero
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_FrameModel_exists_eig_apply_eq
import Theorems.hex_13.hex_d3.Thm_GlobalTheory_FrameModel_mem_eigPart_iff
import Theorems.hex_cb.hex_58.Thm_GlobalTheory_FrameModel_mem_freeLattice_iff
import Theorems.hex_6e.hex_54.Thm_GlobalTheory_FrameModel_mem_iSup_eig_iff
import Theorems.hex_d5.hex_91.Thm_GlobalTheory_FrameModel_mem_modelLattice
import Theorems.hex_bd.hex_c8.Thm_GlobalTheory_T_dvr_alpha_determinant_property
import Theorems.hex_24.hex_d2.Thm_GlobalTheory_T_exists_basis_quotient_lattice_eigen
import Theorems.hex_c7.hex_b4.Thm_GlobalTheory_T_intertwiner_maps_eigenspaces
import Theorems.hex_ef.hex_a4.Thm_GlobalTheory_T_lie_rank_eq_finrank_eigen_inter
import Theorems.hex_bd.hex_3a.Thm_GlobalTheory_T_padic_ring_hom_eq_canonical
import Theorems.hex_78.hex_e1.Thm_GlobalTheory_T_ring_homs_dvr_card_eq_finrank
import Theorems.hex_e6.hex_21.Thm_GlobalTheory_T_sandwich_datum_eigen_multiplicity
import Theorems.hex_df.hex_67.Thm_GlobalTheory_T_sandwich_datum_scalar_action


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.FrameModel Matrix TensorProduct
set_option maxHeartbeats 1600000
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (α : Λ), Algebra.adjoin ℤ_[p] {α} = ⊤ → ∀ (a b h : ℕ), h = Module.finrank ℤ_[p] Λ * (a + b) → ∀ (D : Datum ε h Λ) (τ : Λ →+* O) (z : Fin (a + b) → eig C (actH D) τ), IsBasisOf C (lieSub C D τ) (fun i => bC C D (z (Fin.castAdd b i))) → IsBasisOf C (filQuot C D τ) (fun i => (z (Fin.natAdd a i) : Fin h → C)) → ∃ c : C, v c = ∏ᶠ σ : {σ : Λ →+* O // σ ≠ τ}, v (algebraMap O C (τ α) - algebraMap O C (σ.1 α)) ^ D.lieRank σ.1 ∧ (Submodule.span O {exteriorPower.ιMulti C (a + b) z} : Set (detLine C (actH D) τ (a + b))) = (fun w => c • w) '' (detLattice C (actH D) τ (a + b) : Set (detLine C (actH D) τ (a + b))) := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ α hα a b h hh D τ z hzL hzF
  classical
  obtain ⟨⟨hindT, -, -⟩, ⟨hindH, htopH, hdimH⟩⟩ :=
    GlobalTheory.T.sandwich_datum_eigen_multiplicity p C v O hv ε hε Λ (a + b) h hh D
  obtain ⟨e, hQ, -, -, hdet⟩ :=
    GlobalTheory.T.exists_basis_quotient_lattice_eigen C v O Λ h (a + b) hv (actH D) τ hindH htopH (hdimH τ)
  obtain ⟨Φ, hΦ1, hΦ2⟩ := GlobalTheory.T.dvr_alpha_determinant_property p C v O hv ε hε Λ α hα (a + b) h hh D
  haveI : Finite (Λ →+* O) := (GlobalTheory.T.ring_homs_dvr_card_eq_finrank p C v O hv Λ).1
  letI : Fintype (Λ →+* O) := Fintype.ofFinite _
  have hinj : Function.Injective (embVal v hv α) := by
    intro σ σ' he
    have he' : σ α = σ' α := hv.hom_inj (congrArg Subtype.val he)
    let S : Subalgebra ℤ_[p] Λ :=
      { σ.eqLocus σ' with
        algebraMap_mem' := fun r => by
          show σ (algebraMap ℤ_[p] Λ r) = σ' (algebraMap ℤ_[p] Λ r)
          have h1 := GlobalTheory.T.padic_ring_hom_eq_canonical p O (σ.comp (algebraMap ℤ_[p] Λ))
          have h2 := GlobalTheory.T.padic_ring_hom_eq_canonical p O (σ'.comp (algebraMap ℤ_[p] Λ))
          exact (RingHom.congr_fun h1 r).trans (RingHom.congr_fun h2 r).symm }
    have hle : Algebra.adjoin ℤ_[p] {α} ≤ S := Algebra.adjoin_le (by simpa [S] using he')
    ext x
    have hx : x ∈ Algebra.adjoin ℤ_[p] {α} := hα ▸ Algebra.mem_top
    exact hle hx
  have hint := GlobalTheory.T.sandwich_datum_scalar_action p C v O hv ε hε Λ h D
  have hX : ∀ l, D.G.map (WittVector.fontaineTheta O p) * actH D l =
      actT D l * D.G.map (WittVector.fontaineTheta O p) := by
    intro l
    have e' := congrArg (fun M => M.map (WittVector.fontaineTheta O p)) (hint.2.2.1 l)
    simp only [Matrix.map_mul] at e'
    unfold actH actT
    rw [e']
    simp only [rhoTA, Matrix.map_map]
    rfl
  have hfilt : GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.IsFiltration (embVal v hv α) (modelLattice v Φ D.Fil) :=
    isFiltration_modelLattice_ker C v O hv Λ α h (a + b) (actH D) (actT D) _ Φ hX hΦ1 hΦ2
  have hker : ∀ y : Fin h → C, bC C D y = 0 ↔
      ∀ s, Φ y s ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.filSpace (modelLattice v Φ D.Fil) s :=
    mulVec_eq_zero_iff_mem_filSpace C v O hv Λ α h (a + b) (actH D) (actT D) _ Φ hX hΦ1 hΦ2 hinj hfilt
  have hrank : ∀ s, a + b - Module.finrank C (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.filSpace (modelLattice v Φ D.Fil) s) =
      D.lieRank s := by
    intro s
    have h1 := finrank_add_finrank_map_eig C v O hv Λ h (a + b) (actH D) Φ (bC C D) _ hΦ1 hker s
    have h2 : LinearMap.range (bC C D) ⊓ eig C (actT D) s = (eig C (actH D) s).map (bC C D) :=
      (GlobalTheory.T.intertwiner_maps_eigenspaces C O Λ h (actH D) (actT D)
        (D.G.map (WittVector.fontaineTheta O p)) hX).2 htopH hindT s
    rw [GlobalTheory.T.lie_rank_eq_finrank_eigen_inter p C v O hv ε Λ h D s, h2]
    omega
  have hu := isLatticeBasis_lie C v O hv Λ α h (a + b) (actH D) (actT D) _ Φ hX hΦ1 hΦ2 hker τ a
    (fun i => z (Fin.castAdd b i)) hzL
  let π : (Fin h → C) →ₗ[C] (Fin (a + b) → C) :=
    (LinearMap.proj τ : ((Λ →+* O) → Fin (a + b) → C) →ₗ[C] _) ∘ₗ Φ.toLinearMap
  have hπ : ∀ x, π x = Φ x τ := fun _ => rfl
  have hE : ∀ x ∈ eig C (actH D) τ, π x = 0 → x = 0 :=
    eq_zero_of_apply_eq_zero v hv (actH D) Φ hΦ1 τ
  have hm := isLatticeBasis_map v hv π _ hE (fun i => (z (Fin.natAdd a i) : Fin h → C))
    (fun i => (z _).2) hzF.1
    (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.eigenQuot (W := fun _ => Fin (a + b) → C) (modelLattice v Φ D.Fil) τ) (by
      intro w
      rw [hzF.2]
      unfold GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.eigenQuot filQuot
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨t, ht, rfl⟩ := (mem_modelLattice v hv Φ _ _).1 hy
        obtain ⟨x, hx, hxe⟩ := exists_eig_apply_eq v hv (actH D) Φ hΦ1 τ (Φ (incl C h t) τ)
        exact ⟨x, (mem_eigPart_iff v hv (actH D) Φ hΦ1 τ _ x).2 ⟨hx, t, ht, hxe.symm⟩, hxe⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨-, t, ht, hte⟩ := (mem_eigPart_iff v hv (actH D) Φ hΦ1 τ _ x).1 hx
        exact ⟨_, (mem_modelLattice v hv Φ _ _).2 ⟨t, ht, rfl⟩, hte⟩)
  have hspan : ∀ x : Fin h → C, x ∈ Submodule.span O (Set.range fun i => (e i : Fin h → C)) ↔
      ∃ x' ∈ quotLattice C (actH D) τ, (x' : Fin h → C) = x := by
    intro x
    have : Set.range (fun i => (e i : Fin h → C)) =
        ((eig C (actH D) τ).subtype.restrictScalars O) '' Set.range e := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, Submodule.mem_map, hQ]
    rfl
  have hx := isLatticeBasis_map v hv π _ hE (fun i => (e i : Fin h → C))
    (fun i => (e _).2) (e.linearIndependent.map' _ (Submodule.ker_subtype _))
    (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.eigenQuot (W := fun _ => Fin (a + b) → C)
      (GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.freeLattice (embVal v hv α) (a + b)) τ) (by
      intro w
      unfold GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.eigenQuot
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨t, rfl⟩ := (mem_freeLattice_iff v hv α Φ hΦ2 _).1 hy
        obtain ⟨x, hx, hxe⟩ := exists_eig_apply_eq v hv (actH D) Φ hΦ1 τ (Φ (incl C h t) τ)
        refine ⟨x, (hspan x).2 ⟨⟨x, hx⟩, ⟨t, ?_⟩, rfl⟩, hxe⟩
        rw [mem_iSup_eig_iff v hv (actH D) Φ hΦ1, map_sub, Pi.sub_apply, sub_eq_zero]
        exact hxe.symm
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨x', ⟨t, ht⟩, rfl⟩ := (hspan x).1 hx
        rw [mem_iSup_eig_iff v hv (actH D) Φ hΦ1, map_sub, Pi.sub_apply, sub_eq_zero] at ht
        exact ⟨_, (mem_freeLattice_iff v hv α Φ hΦ2 _).2 ⟨t, rfl⟩, ht⟩)
  have hp0 : (p : C) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hv0 : 0 < v (p : C) := zero_lt_iff.2 ((v.ne_zero_iff).2 hp0)
  have hv1 : v (p : C) < 1 := by
    have hp : algebraMap O C (p : O) = (p : C) := map_natCast _ _
    refine lt_of_le_of_ne (hp ▸ hv.map_le_one _) fun h1 => (Fact.out : ¬IsUnit (p : O)) ?_
    exact hv.isUnit_of_one (hp ▸ hp0.isUnit) (hp ▸ h1)
  obtain ⟨c, hc, hcd⟩ := det_append_eq_mul_det C v (p : C) hv0 hv1 (Λ →+* O) (embVal v hv α) a b
    (modelLattice v Φ D.Fil) τ hinj hfilt _ _ _ hx hu hm
  have hX0 : (Matrix.of fun i => π (e i)).det ≠ 0 := by
    have hu : IsUnit (Matrix.of fun i => π (e i)) :=
      Matrix.linearIndependent_rows_iff_isUnit.1 hx.1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  have hce : e.det z = c := by
    have h1 := alternating_apply_eq_det_smul
      ((Matrix.detRowAlternating : (Fin (a + b) → C) [⋀^Fin (a + b)]→ₗ[C] C).compLinearMap
        (π ∘ₗ (eig C (actH D) τ).subtype)) e z
    have h2 : (Fin.append (fun i => Φ (z (Fin.castAdd b i)) τ)
        (fun i => π (z (Fin.natAdd a i)))) = fun i => π (z i) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]
    rw [h2] at hcd
    apply mul_right_cancel₀ hX0
    rw [← hcd]
    exact h1.symm
  refine ⟨c, ?_, ?_⟩
  · rw [hc, finprod_eq_prod_of_fintype]
    rw [Finset.prod_subtype (p := fun σ : Λ →+* O => σ ≠ τ) (Finset.univ.erase τ) (by simp)]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [hrank]
    rfl
  · rw [hdet, alternating_apply_eq_det_smul _ e z, hce]
    ext w
    simp only [SetLike.mem_coe, Submodule.mem_span_singleton, Set.mem_image]
    constructor
    · rintro ⟨o, rfl⟩
      exact ⟨_, ⟨o, rfl⟩, smul_comm _ _ _⟩
    · rintro ⟨_, ⟨o, rfl⟩, rfl⟩
      exact ⟨o, smul_comm _ _ _⟩
end GlobalTheory.DetInv
