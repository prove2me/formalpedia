-- Prove2me | solution 1 for GlobalTheory.T.identityCoset_entry_proportional_columnDatum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:06:29.641877+00:00
-- url     : https://prove2.me/submissions/3b6a97b9-9b25-49c1-b4b1-46cfaa12433d

import Mathlib
import Definitions.hex_60.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdentityCosetEntryProportionalColumnDatum
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_c8.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdentityCosetEntryProportionalColumnDatumStatement
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_c7.hex_08.Thm_GlobalTheory_EntryBridge_omPhi_one
import Theorems.hex_8c.hex_36.Thm_GlobalTheory_EntryBridge_om_one_one
import Theorems.hex_4b.hex_cb.Thm_GlobalTheory_EntryBridge_phi_per
import Theorems.hex_cd.hex_4d.Thm_GlobalTheory_EntryBridge_phi_supp
import Theorems.hex_11.hex_70.Thm_GlobalTheory_EntryBridge_volN_one_ne
import Theorems.hex_ba.hex_52.Thm_GlobalTheory_StepData_Chain_ofType_regular
import Theorems.hex_a2.hex_7f.Thm_GlobalTheory_StepData_intM_of_mem_KO
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_StepData_valuation_det_of_mem_KO
import Theorems.hex_51.hex_48.Thm_GlobalTheory_StepData_volNat_Cgrp_pos
import Theorems.hex_47.hex_6d.Thm_GlobalTheory_SymBridge_ComplRes_dvd_of_v
import Theorems.hex_d0.hex_5a.Thm_GlobalTheory_SymBridge_ComplRes_exists_rep_one
import Theorems.hex_49.hex_21.Thm_GlobalTheory_SymBridge_ComplRes_q_mem
import Theorems.hex_7e.hex_e0.Thm_GlobalTheory_SymBridge_ComplRes_q_ne_zero
import Theorems.hex_52.hex_97.Thm_GlobalTheory_SymBridge_ComplRes_q_not_mem_sq
import Theorems.hex_30.hex_13.Thm_GlobalTheory_SymBridge_ComplRes_rep
import Theorems.hex_4b.hex_3d.Thm_GlobalTheory_SymBridge_ComplRes_v_div_q
import Theorems.hex_7f.hex_42.Thm_GlobalTheory_SymBridge_ComplRes_v_eq_one_iff_red
import Theorems.hex_49.hex_19.Thm_GlobalTheory_SymBridge_ComplRes_v_int_le_one
import Theorems.hex_6e.hex_3b.Thm_GlobalTheory_SymBridge_ComplRes_v_lt_one_iff_red
import Theorems.hex_b3.hex_6f.Thm_GlobalTheory_SymBridge_PhiAgreeProof_det_mem_of_intM
import Theorems.hex_30.hex_d2.Thm_GlobalTheory_SymBridge_PhiAgreeProof_det_zPos
import Theorems.hex_a5.hex_2f.Thm_GlobalTheory_SymBridge_PhiAgreeProof_exists_KO_of_det
import Theorems.hex_7c.hex_45.Thm_GlobalTheory_SymBridge_PhiAgreeProof_places_iff_pattern
import Theorems.hex_7c.hex_14.Thm_GlobalTheory_SymBridge_PhiAgreeProof_symmetricLevelCharacter_rationalPoint_eq_residue
import Theorems.hex_e9.hex_d7.Thm_GlobalTheory_SymBridge_PhiAgreeProof_zPos_equiv
import Theorems.hex_d2.hex_72.Thm_GlobalTheory_SymBridge_PhiAgreeProof_zPos_ixSucc_inl
import Theorems.hex_b7.hex_bb.Thm_GlobalTheory_T_completionChain_lattice_entries_agree
import Theorems.hex_e5.hex_94.Thm_GlobalTheory_T_integral_periodic_compactSupport_eq_finiteSum
import Theorems.hex_92.hex_6f.Thm_GlobalTheory_T_iteratedDepthOneLevel_character_closed_form
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_T_symmetricLevelChain_pattern_iterated
import Theorems.hex_08.hex_c7.Thm_GlobalTheory_UnfoldSum_affPt_add
import Theorems.hex_c6.hex_1d.Thm_GlobalTheory_UnfoldSum_affPt_free
import Theorems.hex_8c.hex_b6.Thm_GlobalTheory_UnfoldSum_ch_add
import Theorems.hex_52.hex_5b.Thm_GlobalTheory_UnfoldSum_ch_eq
import Theorems.hex_3a.hex_f6.Thm_GlobalTheory_UnfoldSum_ch_freeMat_int
import Theorems.hex_ae.hex_45.Thm_GlobalTheory_UnfoldSum_coords_apply
import Theorems.hex_54.hex_5b.Thm_GlobalTheory_UnfoldSum_free_bound
import Theorems.hex_cb.hex_67.Thm_GlobalTheory_UnfoldSum_free_small
import Theorems.hex_34.hex_9b.Thm_GlobalTheory_UnfoldSum_unfoldingAffineLinearMap_apply_single
import Theorems.hex_9c.hex_43.Thm_P2M_GlobalTheory_SymBridge_ComplRes_coe_nat__25ece2696984
import Theorems.hex_d3.hex_3f.Thm_P2M_GlobalTheory_SymBridge_ComplRes_residue_eq_zero_iff__7d5abb9d15da
import Theorems.hex_fe.hex_a0.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_intAt_natCast__a2a3dee24d1e
import Theorems.hex_51.hex_d0.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_intAt_one__ad87def2345f
import Theorems.hex_e0.hex_52.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_intAt_sub__db10dd4ab633
import Theorems.hex_cc.hex_fa.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_intAt_zero__dcc328b81f12
import Theorems.hex_18.hex_c9.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_redP_eq_iff__ac72657c00ae
import Theorems.hex_b8.hex_e7.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_redP_zero__b9563ccf1adb
import Theorems.hex_1b.hex_00.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_reduction_one__3ef8d164658a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}
theorem v_nat_le_one (h : IsCompl P q ι ϖ) (i : ℕ) : valuation k (i : k) ≤ 1 := by
  have := v_int_le_one h (i : 𝓞 E); rwa [coe_nat', map_natCast] at this
end GlobalTheory.SymBridge.ComplRes
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}
theorem resCard_eq (h : IsCompl P q ι ϖ) (hu : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) : resCard k = q := by
  have hmem : ∀ i : ℕ, (i : k) ∈ 𝒪[k] := fun i => (Valuation.mem_integer_iff _ _).mpr (v_nat_le_one h i)
  let f : Fin q → 𝓀[k] := fun i => IsLocalRing.residue 𝒪[k] ⟨((i : ℕ) : k), hmem i⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have h1 : IsLocalRing.residue 𝒪[k] (⟨((i : ℕ) : k), hmem i⟩ - ⟨((j : ℕ) : k), hmem j⟩) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hij
      rw [residue_eq_zero_iff', hu] at h1
      have hd : valuation k ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : k) ≤ valuation k (ϖ : k) ^ 1 := by
        rw [pow_one]; push_cast; exact h1
      have := dvd_of_v h hu 1 _ hd
      have hmod : (j : ℕ) ≡ (i : ℕ) [MOD q ^ 1] := by
        rw [Nat.modEq_iff_dvd]; push_cast at this ⊢; exact this
      exact Fin.ext (hmod.eq_of_lt_of_lt (by simpa using j.2) (by simpa using i.2)).symm
    · intro z
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
      obtain ⟨i, hi, hv⟩ := exists_rep_one h hu (x : k) ((Valuation.mem_integer_iff _ _).mp x.2)
      refine ⟨⟨i, hi⟩, ?_⟩
      show IsLocalRing.residue 𝒪[k] _ = _
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff']
      have e : ((⟨((i : ℕ) : k), hmem i⟩ - x : 𝒪[k]) : k) = - ((x : k) - i) := by
        simp
      rw [e, Valuation.map_neg, hu]; exact hv
  unfold resCard
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_fin]
end GlobalTheory.SymBridge.ComplRes
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}
theorem residues : ∀ (E k : Type) [Field E] [NumberField E] [StarRing E] [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (ϖ : kˣ),
    IsCompl P q ι ϖ → GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ →
      (∀ a, valuation k (ι a) < 1 ↔ IntAt P (a / (q : E))) ∧
      (∀ a, IntAt P a → (valuation k (ι a) < 1 ↔ redP P a = 0)) ∧
      (∀ a, IntAt P a → (valuation k (ι a) = 1 ↔ IsUnit (redP P a))) ∧
      (q : E) ≠ 0 ∧ ((q : ℕ) : 𝓞 E) ∈ P.asIdeal ∧ ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 ∧ resCard k = q ∧
      ∀ (n : ℕ) (x : k), x ∈ 𝒪[k] → ∃! i : ℕ, i < q ^ n ∧ valuation k (x - (i : k)) ≤ valuation k ((ϖ : k) ^ n) := by
  intro E k _ _ _ _ _ _ _ P q ι ϖ h hu
  exact ⟨v_div_q h hu, fun a ha => v_lt_one_iff_red h hu ha, fun a ha => v_eq_one_iff_red h hu ha, q_ne_zero h, q_mem h,
    q_not_mem_sq h hu, resCard_eq h hu, fun n x hx => rep h hu n x hx⟩
end GlobalTheory.SymBridge.ComplRes
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.residues_of_completionAtPrimeWithUniformizer : ∀ (E k : Type) [Field E] [NumberField E] [StarRing E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (ϖ : kˣ), IsCompl P q ι ϖ → GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ → (∀ a, valuation k (ι a) < 1 ↔ IntAt P (a / (q : E))) ∧ (∀ a, IntAt P a → (valuation k (ι a) < 1 ↔ redP P a = 0)) ∧ (∀ a, IntAt P a → (valuation k (ι a) = 1 ↔ IsUnit (redP P a))) ∧ (q : E) ≠ 0 ∧ ((q : ℕ) : 𝓞 E) ∈ P.asIdeal ∧ ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 ∧ resCard k = q ∧ ∀ (n : ℕ) (x : k), x ∈ 𝒪[k] → ∃! i : ℕ, i < q ^ n ∧ valuation k (x - (i : k)) ≤ valuation k ((ϖ : k) ^ n) := by
  first | exact @GlobalTheory.SymBridge.ComplRes.residues | exact GlobalTheory.SymBridge.ComplRes.residues | (intros; apply GlobalTheory.SymBridge.ComplRes.residues <;> assumption)
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Plain
variable {k : Type*} [Field k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
end Plain
end GlobalTheory.StepData
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Plain
variable {k : Type*} [Field k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
end Plain
end GlobalTheory.StepData
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Plain
variable {k : Type*} [Field k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
end Plain
end GlobalTheory.StepData
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Local
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
namespace TypeDatum
variable (P : TypeDatum k a)
omit [Fintype t] [DecidableEq t]
end TypeDatum
end Local
end GlobalTheory.StepData
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Local
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
namespace TypeDatum
variable (P : TypeDatum k a)
end TypeDatum
end Local
end GlobalTheory.StepData
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Local
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
namespace TypeDatum
variable (P : TypeDatum k a)
omit [Fintype t] [DecidableEq t]
end TypeDatum
end Local
end GlobalTheory.StepData
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.PhiAgreeProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem phiAgree : ∀ (E K k : Type) [Field E] [NumberField E] [StarRing E] [Field K] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (σ₀ : K →+* ℂ) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (s κ : ℕ) (S : SymData k s κ), Comparison₂ P q ι σ₀ ψ₀ χ S → PhiAgree P q ι σ₀ ψ₀ χ S := by
  intro E K k _ _ _ _ _ _ _ _ P q ι σ₀ ψ₀ χ s κ S hT
  intro τ j c h n' c' n c₂ hn' hn hc' hc₂ e' e ho' ho x
  have hent := GlobalTheory.T.completionChain_lattice_entries_agree E K k P q ι σ₀ ψ₀ χ s κ S hT τ j c h n' c' n c₂ hn' hn hc' hc₂ e' e ho' ho x
  subst c' c₂
  obtain ⟨hres1, hres2, hres3, hq0, -, -, -, -⟩ := GlobalTheory.T.residues_of_completionAtPrimeWithUniformizer E k P q ι S.ϖ hT.compl S.unif
  have hint : ∀ a : E, ι a ∈ 𝒪[k] ↔ IntAt P a := hT.compl.int
  have hNc : n + c = κ + s + 1 + j * τ + τ := by subst hn; rw [← h]; ring
  set M := LocE.entB q κ (c + 1) n' c n (fun i => i + 1) (fun i => i + 1) x with hM
  set G : Matrix (Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j) (Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j) k :=
    Matrix.of fun a b => ι (M (zPos a) (zPos b)) with hG
  set Y : Matrix (Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j ⊕ Fin τ) (Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j) k :=
    (Matrix.of fun (a : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) (j + 1)) (b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j) => ι (M (zPos a) (zPos b))).submatrix
      (ixSucc _ _ j) id with hY
  have hL : (S.T (Fin τ)).Phi j c h (toLoc ι e e' x) =
      (S.P.iter (Fin τ) S.μ S.tame j).Phi (Fin τ) (S.μ (j + 1)) Y := by
    show (S.P.iter (Fin τ) S.μ S.tame j).Phi (Fin τ) (S.μ (j + 1))
      (((typeFrame S.ϖ (stdOrd (Fin κ) (Fin τ) (j + 1) c (by omega))).coords
        (typeFrame S.ϖ (stdOrd (Fin κ) (Fin τ) j (c + 1) (by omega))) (toLoc ι e e' x)).submatrix (ixSucc _ _ j) id) = _
    congr 2
    ext a b
    exact hent a b
  have hY1 : Y.toRows₁ = G := by
    ext a b; simp only [hY, hG, Matrix.toRows₁, Matrix.submatrix_apply, Matrix.of_apply, id, zPos_ixSucc_inl]
  have hY2 : ∀ u b, Y.toRows₂ u b = ι (M (κ + s + 1 + j * τ + u.val) (zPos b)) := by
    intro u b; rfl
  rw [hL]
  unfold LocE.PhiGS
  dsimp only
  rw [show j + 1 - 1 = j by omega]
  rw [← hM]
  have hzb : ∀ a : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j, zPos a < κ + s + 1 + j * τ := fun a => by
    obtain ⟨eqv, he⟩ := zPos_equiv κ (s + 1) τ j; rw [← he]; exact (eqv a).2
  have hzs : ∀ p, p < κ + s + 1 + j * τ → ∃ a : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j, zPos a = p := fun p hp => by
    obtain ⟨eqv, he⟩ := zPos_equiv κ (s + 1) τ j; exact ⟨eqv.symm ⟨p, hp⟩, by rw [← he]; simp⟩
  have hdetG : G.det = ι (Matrix.of fun p p' : Fin (κ + s + 1 + j * τ) => M p p').det := det_zPos ι κ (s + 1) τ j M
  have hpat := GlobalTheory.T.symmetricLevelChain_pattern_iterated k s κ S (Fin τ) j
  have htr : (∀ a b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j, IntAt P (M (zPos a) (zPos b))) → ∀ a b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j,
      (valuation k (G a b - (1 : Matrix _ _ k) a b) < 1 ↔ redP P (M (zPos a) (zPos b)) = if a = b then 1 else 0) := by
    intro hI a b
    have hI1 : IntAt P (if a = b then (1 : E) else 0) := by split_ifs; exacts [intAt_one' P, intAt_zero' P]
    have e1 : G a b - (1 : Matrix _ _ k) a b = ι (M (zPos a) (zPos b) - if a = b then 1 else 0) := by
      simp only [hG, Matrix.of_apply, Matrix.one_apply, map_sub]; split_ifs <;> simp
    rw [e1, hres2 _ (intAt_sub' (hI a b) hI1), redP_eq_iff' (hI a b) hI1]
    split_ifs <;> simp [reduction_one', redP_zero']
  split_ifs with hcond
  · obtain ⟨c1, c2, c3, c4⟩ := hcond
    have hI : ∀ a b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j, IntAt P (M (zPos a) (zPos b)) := fun a b => c1 _ _ (by have := hzb a; omega) (hzb b)
    have hGint : IntM G := fun a b => (hint _).2 (hI a b)
    have hmax : MaxM Y.toRows₂ := fun u b => by
      rw [hY2, hres1]; exact c2 _ _ (by omega) (by have := u.2; omega) (hzb b)
    have hpatG : ∀ a b, ¬ FreeIx S.ρ a b → valuation k (G a b - (1 : Matrix _ _ k) a b) < 1 := by
      intro a b hab
      rw [htr hI]
      exact ((places_iff_pattern (𝓞 E ⧸ P.asIdeal) κ S.ρ s τ j (fun p p' => redP P (M p p'))).2 ⟨c3, c4⟩) a b hab
    have hIdet : IntAt P (Matrix.of fun p p' : Fin (κ + s + 1 + j * τ) => M p p').det :=
      (hint _).1 (hdetG ▸ det_mem_of_intM hGint)
    by_cases hu : IsUnit (redP P (Matrix.of fun p p' : Fin (κ + s + 1 + j * τ) => M p p').det)
    · obtain ⟨g, hgKO, hgv⟩ := exists_KO_of_det hGint (by rw [hdetG]; exact (hres3 _ hIdet).2 hu)
      have hgJ : g ∈ (S.P.iter (Fin τ) S.μ S.tame j).J :=
        (hpat g).2 ⟨hgKO, fun a b hab => by rw [hgv]; exact hpatG a b hab⟩
      rw [TypeDatum.Phi_of_mem _ _ ⟨g, hgJ⟩ (by rw [hY1]; exact hgv) hmax]
      obtain ⟨g₀, D, hg₀, hD, hlam⟩ := GlobalTheory.T.iteratedDepthOneLevel_character_closed_form k (Fin κ ⊕ Fin (s + 1)) (Fin τ) S.P S.μ S.tame j ⟨g, hgJ⟩
      rw [hlam]
      have hl0 := symmetricLevelCharacter_rationalPoint_eq_residue E K k P q ι σ₀ ψ₀ χ s κ S hT M (fun p p' hp hp' => c1 p p' (by omega) (by omega)) g₀ (by
        rw [hg₀]; ext a b
        rcases a with a | a <;> rcases b with b | b <;> simp [hgv, hG, zPos, GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.framePos])
      have hDi : ∀ i : Fin j, ((S.μ (i.val + 1) (Matrix.GeneralLinearGroup.det (D i)) : ℂˣ) : ℂ) =
          σ₀ (LocE.unitV (χ i) (Matrix.of fun u u' : Fin τ =>
            M (κ + s + 1 + i.val * τ + u.val) (κ + s + 1 + i.val * τ + u'.val)).det) := by
        intro i
        have hDv : (D i).val = ι.mapMatrix (Matrix.of fun u u' : Fin τ =>
            M (κ + s + 1 + i.val * τ + u.val) (κ + s + 1 + i.val * τ + u'.val)) := by
          rw [(hD i).2]; ext u u'
          simp only [Ix.diagonalBlockOfMatrix, Matrix.submatrix_apply, hgv, hG, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
          rfl
        have hdv : ((Matrix.GeneralLinearGroup.det (D i) : kˣ) : k) = ι (Matrix.of fun u u' : Fin τ =>
            M (κ + s + 1 + i.val * τ + u.val) (κ + s + 1 + i.val * τ + u'.val)).det := by
          rw [Matrix.GeneralLinearGroup.val_det_apply, hDv, RingHom.map_det]
        have hv1 := valuation_det_of_mem_KO (hD i).1
        rw [hdv] at hv1
        have hIi : IntAt P (Matrix.of fun u u' : Fin τ =>
            M (κ + s + 1 + i.val * τ + u.val) (κ + s + 1 + i.val * τ + u'.val)).det :=
          (hint _).1 (by rw [Valuation.mem_integer_iff, hv1])
        exact hT.chi i _ _ hIi ((hres3 _ hIi).1 hv1) hdv
      have hdg : ((Matrix.GeneralLinearGroup.det g : kˣ) : k) =
          ι (Matrix.of fun p p' : Fin (κ + s + 1 + j * τ) => M p p').det := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, hgv, hdetG]
      have hmu := hT.chi j _ _ hIdet hu hdg
      unfold LocE.lamGvS
      simp only [Units.val_mul, Units.coe_prod, Units.val_inv_eq_inv_val, map_mul, map_inv₀, map_prod]
      rw [hl0, hmu, ← Fin.prod_univ_eq_prod_range]
      congr 2
      exact Finset.prod_congr rfl fun i _ => hDi i
    · have h0 : LocE.unitV (χ j) (Matrix.of fun p p' : Fin (κ + s + 1 + j * τ) => M p p').det = 0 := by
        unfold LocE.unitV; rw [dif_neg hu]
      rw [h0, _root_.inv_zero, mul_zero, map_zero]
      by_contra hne
      obtain ⟨⟨g, hgJ, hgv⟩, -⟩ := (TypeDatum.Phi_ne_zero_iff _ _).1 hne
      rw [hY1] at hgv
      have hv := valuation_det_of_mem_KO ((S.P.iter (Fin τ) S.μ S.tame j).le_KO hgJ)
      rw [Matrix.GeneralLinearGroup.val_det_apply, hgv, hdetG] at hv
      exact hu ((hres3 _ hIdet).1 hv)
  · rw [map_zero]
    by_contra hne
    obtain ⟨⟨g, hgJ, hgv⟩, hmax⟩ := (TypeDatum.Phi_ne_zero_iff _ _).1 hne
    rw [hY1] at hgv
    obtain ⟨hgKO, hgpat⟩ := (hpat g).1 hgJ
    have hGint : IntM G := hgv ▸ intM_of_mem_KO hgKO
    have hI : ∀ a b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j, IntAt P (M (zPos a) (zPos b)) := fun a b => (hint _).1 (hGint a b)
    have hbot : ∀ (u : Fin τ) (b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j), IntAt P (M (κ + s + 1 + j * τ + u.val) (zPos b) / q) :=
      fun u b => (hres1 _).1 (by rw [← hY2]; exact hmax u b)
    apply hcond
    refine ⟨?_, ?_, ?_⟩
    · intro p p' hp hp'
      obtain ⟨b, rfl⟩ := hzs p' hp'
      by_cases hpa : p < κ + s + 1 + j * τ
      · obtain ⟨a, rfl⟩ := hzs p hpa; exact hI a b
      · obtain ⟨u, hu⟩ : ∃ u : Fin τ, p = κ + s + 1 + j * τ + u.val :=
          ⟨⟨p - (κ + s + 1 + j * τ), by omega⟩, by simp only; omega⟩
        subst hu
        have := (hbot u b).mul (intAt_natCast' P q)
        rwa [div_mul_cancel₀ _ hq0] at this
    · intro p p' hp hp2 hp'
      obtain ⟨b, rfl⟩ := hzs p' hp'
      obtain ⟨u, hu⟩ : ∃ u : Fin τ, p = κ + s + 1 + j * τ + u.val :=
        ⟨⟨p - (κ + s + 1 + j * τ), by omega⟩, by simp only; omega⟩
      subst hu; exact hbot u b
    · exact (places_iff_pattern (𝓞 E ⧸ P.asIdeal) κ S.ρ s τ j (fun p p' => redP P (M p p'))).1
        (fun a b hab => (htr hI a b).1 (by have := hgpat a b hab; rwa [hgv] at this))
end GlobalTheory.SymBridge.PhiAgreeProof
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.symLevelTestFunctions_agree_rationalPoints : ∀ (E K k : Type) [Field E] [NumberField E] [StarRing E] [Field K] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (σ₀ : K →+* ℂ) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (s κ : ℕ) (S : SymData k s κ), Comparison₂ P q ι σ₀ ψ₀ χ S → PhiAgree P q ι σ₀ ψ₀ χ S := by
  first | exact @GlobalTheory.SymBridge.PhiAgreeProof.phiAgree | exact GlobalTheory.SymBridge.PhiAgreeProof.phiAgree | (intros; apply GlobalTheory.SymBridge.PhiAgreeProof.phiAgree <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord2
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
theorem affPt_eq (hc : 1 ≤ c) (he : IsOrd (yPos (fun a => (d a).val) n) e)
    (he' : IsOrd (yPos (fun a => (d' a).val) n') e') (x₀ : (Fin n' → E) →ₗ[E] (Fin n → E))
    (t : Loc.FC n' (c + 1) n c → E) :
    affPt 1 (toLoc ι d d' x₀) (fun rs => ι (t (freeEquiv hc he he' rs))) = toLoc ι e e' (Loc.xx1 x₀ t) := by
  classical
  ext r s
  have hF := free_iff hc he he' (r, s)
  simp only [toLoc, unfoldingAffineLinearMap_apply_single]
  by_cases h : Free 1 (r, s)
  · have hf := hF.1 h
    rw [dif_pos hf]
    simp only [affPt, Matrix.add_apply, Matrix.of_apply, dif_pos h]
    have hb : basePt c (toLoc ι d d' x₀) r s = 0 := by
      rcases r with r | l <;> rcases s with s | i
      · simp [Free] at h
      · simp [basePt]
      · simp [Free] at h
      · simp only [Free] at h
        simp [basePt, Fin.val_eq_val, h.ne]
    rw [hb, zero_add]; rfl
  · have hf : ¬ Loc.IsFree n' n c (e r).val (e' s).val := fun h' => h (hF.2 h')
    rw [dif_neg hf]
    simp only [affPt, Matrix.add_apply, Matrix.of_apply, dif_neg h, add_zero]
    rcases r with r | l <;> rcases s with s | i
    · have hs : (e' (.inl s)).val < n' := by rw [ord_inl' he']; exact (d' s).2
      have hl : (e (.inl r)).val < n := by rw [ord_inl he]; exact (d r).2
      rw [dif_pos hs, dif_pos hl]
      have h1 : (⟨(e (.inl r)).val, hl⟩ : Fin n) = d r := Fin.ext (ord_inl he r)
      have h2 : (⟨(e' (.inl s)).val, hs⟩ : Fin n') = d' s := Fin.ext (ord_inl' he' s)
      rw [h1, h2]
      simp [basePt, LinearMap.toMatrix'_apply, toLoc]
    · have hs : ¬ (e' (.inr i)).val < n' := by rw [ord_inr' he']; omega
      have hl : (e (.inl r)).val < n := by rw [ord_inl he]; exact (d r).2
      rw [dif_neg hs, if_neg (by rw [ord_inr' he']; omega)]
      simp [basePt]
    · have hs : (e' (.inl s)).val < n' := by rw [ord_inl' he']; exact (d' s).2
      have hl : ¬ (e (.inr l)).val < n := by rw [ord_inr he]; omega
      rw [dif_pos hs, dif_neg hl]
      simp [basePt]
    · have hs : ¬ (e' (.inr i)).val < n' := by rw [ord_inr' he']; omega
      rw [dif_neg hs]
      simp only [ord_inr he, ord_inr' he', basePt]
      simp [Fin.val_eq_val]
end Coord2
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
theorem sumAgree : SumAgree := by
  unfold SumAgree
  intro E K k _ _ _ _ _ _ _ _ _ _ P q ι ϖ σ₀ ψ ν psi hC hU hψ hν hpsi U' U _ _ _ _ c n' c' n c₂ A B hc hc' hc₂ hA hB
    d' d e' e hoe' hoe Φ ΦE hΦ hsupp hper x₀
  subst c' c₂
  classical
  have hq : ι (q : E) = (ϖ : k) := hC.unif.symm
  have hq0 : (q : E) ≠ 0 := fun h0 => ϖ.ne_zero (by rw [← hq, h0, map_zero])
  obtain ⟨-, -, -, -, -, -, hres, hrep⟩ := GlobalTheory.T.residues_of_completionAtPrimeWithUniformizer E k P q ι ϖ hC hU
  have hv : valuation k (ϖ : k) < 1 := (hU ϖ).2 le_rfl
  have hψ1 : ∀ b : k, valuation k b ≤ 1 → ψ b = 1 := fun b hb =>
    (hψ 1).2 le_rfl b (by simpa using hb)
  have hA0 : ((ϖ : k) ^ A) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have hinv : (((ϖ ^ A)⁻¹ : kˣ) : k) = ((ϖ : k) ^ A)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hιv : ∀ i : ℕ, ι ((i : E) / (q : E) ^ A) = (i : k) * ((ϖ : k) ^ A)⁻¹ := fun i => by
    rw [map_div₀, map_pow, map_natCast, hq, div_eq_mul_inv]
  set T : Finset k := (LocE.valsQ E q A B).image ι with hTdef
  have hmemT : ∀ t, t ∈ T ↔ ∃ i : ℕ, i < q ^ (A + B) ∧ (i : k) * ((ϖ : k) ^ A)⁻¹ = t := fun t => by
    simp only [hTdef, LocE.valsQ, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (hιv i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, hιv i⟩
  have hnat : ∀ i : ℕ, valuation k (i : k) ≤ 1 := fun i => by
    rw [← Valuation.mem_integer_iff]; exact natCast_mem _ i
  have hT1 : ∀ t ∈ T, valuation k t ≤ valuation k (((ϖ ^ A)⁻¹ : kˣ) : k) := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := (hmemT t).1 ht
    rw [hinv, map_mul]
    exact mul_le_of_le_one_left zero_le' (hnat i)
  have hT2 : ∀ x : k, valuation k x ≤ valuation k (((ϖ ^ A)⁻¹ : kˣ) : k) →
      ∃! t, t ∈ T ∧ valuation k (x - t) ≤ valuation k ((ϖ : k) ^ B) := by
    intro x hx
    have hz : x * (ϖ : k) ^ A ∈ 𝒪[k] := by
      rw [Valuation.mem_integer_iff, map_mul]
      calc valuation k x * valuation k ((ϖ : k) ^ A)
          ≤ valuation k (((ϖ : k) ^ A)⁻¹) * valuation k ((ϖ : k) ^ A) := by
            rw [← hinv]; gcongr
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hA0, map_one]
    obtain ⟨i, ⟨hi, hzi⟩, huniq⟩ := hrep (A + B) _ hz
    have key : ∀ j : ℕ, valuation k (x - (j : k) * ((ϖ : k) ^ A)⁻¹) ≤ valuation k ((ϖ : k) ^ B) ↔
        valuation k (x * (ϖ : k) ^ A - (j : k)) ≤ valuation k ((ϖ : k) ^ (A + B)) := fun j => by
      have e1 : x * (ϖ : k) ^ A - (j : k) = (x - (j : k) * ((ϖ : k) ^ A)⁻¹) * (ϖ : k) ^ A := by
        field_simp
      rw [e1, pow_add, mul_comm ((ϖ : k) ^ A) ((ϖ : k) ^ B), map_mul, map_mul (valuation k) ((ϖ : k) ^ B)]
      have : valuation k ((ϖ : k) ^ A) ≠ 0 := by simpa using hA0
      exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 this)).symm
    refine ⟨(i : k) * ((ϖ : k) ^ A)⁻¹, ⟨(hmemT _).2 ⟨i, hi, rfl⟩, (key i).2 hzi⟩, ?_⟩
    rintro t ⟨ht, htx⟩
    obtain ⟨j, hj, rfl⟩ := (hmemT t).1 ht
    rw [huniq j ⟨hj, (key j).1 htx⟩]
  set X₀ := toLoc ι d d' x₀ with hX₀
  let F : ({rs : (U ⊕ Fin c) × (U' ⊕ Fin (c + 1)) // Free 1 rs} → k) → ℂ :=
    fun u => Φ (affPt 1 X₀ u) * (ψ (-ch (affPt 1 X₀ u)) : ℂ)
  have hF1 : ∀ u, F u ≠ 0 → ∀ i, valuation k (u i) ≤ valuation k (((ϖ ^ A)⁻¹ : kˣ) : k) := by
    intro u hu i
    have h1 : Φ (affPt 1 X₀ u) ≠ 0 := left_ne_zero_of_mul hu
    have := free_bound ϖ hv hA (hsupp _ h1) i.1 i.2
    rwa [affPt_free] at this
  have hF2 : ∀ u y, (∀ i, valuation k (y i) ≤ valuation k ((ϖ : k) ^ B)) → F (u + y) = F u := by
    intro u y hy
    simp only [F, affPt_add, ch_add]
    rw [hper _ _ (free_small ϖ hv y hy)]
    congr 1
    rw [neg_add, AddChar.map_add_eq_mul, hψ1 (-ch (freeMat y)) (by rw [Valuation.map_neg]; exact ch_freeMat_int ϖ hv y hy), mul_one]
  have key := GlobalTheory.T.integral_periodic_compactSupport_eq_finiteSum k ν hν ϖ hU A B T hT1 hT2 _ F hF1 hF2
  have hL : opE ψ ν 1 Φ X₀ = ∫ u, F u ∂(Measure.pi fun _ => ν) := rfl
  rw [hL, key]
  simp only [Loc.E1, map_mul, map_pow, map_inv₀, map_natCast, map_sum, hres]
  rw [Fintype.card_congr (freeEquiv hc hoe hoe')]
  congr 1
  symm
  refine Finset.sum_nbij (fun t rs => ι (t (freeEquiv hc hoe hoe' rs))) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Fintype.mem_piFinset] at ht ⊢
    exact fun rs => Finset.mem_image_of_mem ι (ht _)
  · intro a _ b _ hab
    funext p
    have := congrFun hab ((freeEquiv hc hoe hoe').symm p)
    simp only [Equiv.apply_symm_apply] at this
    exact ι.injective this
  · intro u hu
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hu
    choose g hg1 hg2 using fun a => Finset.mem_image.1 (hu a)
    refine ⟨fun p => g ((freeEquiv hc hoe hoe').symm p), ?_, funext fun rs => ?_⟩
    · rw [Finset.mem_coe, Fintype.mem_piFinset]
      exact fun p => hg1 _
    · simp only [Equiv.symm_apply_apply, hg2]
  · intro t _
    simp only [F]
    rw [affPt_eq ι hc hoe hoe' x₀ t, hΦ, ch_eq ι hoe hoe']
    by_cases h0 : ΦE (Loc.xx1 x₀ t) = 0
    · simp [h0]
    congr 1
    set X := Loc.xx1 x₀ t
    have hnz : Φ (toLoc ι e e' X) ≠ 0 := by rw [hΦ]; exact (map_ne_zero σ₀).2 h0
    have hI := hsupp _ hnz
    have hint : ι ((q : E) * Loc.chArg X) ∈ 𝒪[k] := by
      rw [map_mul, hq, ← ch_eq ι hoe hoe', ch, Finset.mul_sum]
      refine sum_mem fun i _ => ?_
      have := hI (Sum.inr i) (Sum.inr i.succ)
      rw [coords_apply] at this
      convert this using 1
      simp only [wt, Sum.elim_inr, Fin.val_succ]
      field_simp
      ring
    have hIA : IntAt P (-((q : E) * Loc.chArg X)) := (hC.int _).1 (by rw [map_neg]; exact neg_mem hint)
    have h2 := hpsi _ hIA
    rw [neg_div, mul_div_cancel_left₀ _ hq0] at h2
    rw [← h2, map_neg]
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unfoldingIntegral_eq_finiteSum_overNumberField : SumAgree := by
  first | exact @GlobalTheory.UnfoldSum.sumAgree | exact GlobalTheory.UnfoldSum.sumAgree | (intros; apply GlobalTheory.UnfoldSum.sumAgree <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
noncomputable section
noncomputable section
namespace GlobalTheory.EntryBridge
theorem entry_agree : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k) (s : ℕ) (S : SymData k s R.k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → AtType Ch sel mu cst σ₀ P ι S → EntryAgree Ch sel mu cst σ₀ P ι S ν := by
  intro X Pr R Ch sel S₀ mu cst σ₀ P k _ _ _ _ ι s S _ _ ν hν hA
  intro j c h e' e he' he
  obtain ⟨-, -, -, -, hq, hu, -, -⟩ := GlobalTheory.T.residues_of_completionAtPrimeWithUniformizer X.E k P.1 (qOf P.1) ι S.ϖ hA.tie.compl S.unif
  haveI := hν.1
  have hm := hA.steps
  have hdeep := hA.deep
  have hcj : cOf R j = c + 1 + 1 := by unfold cOf; omega
  have hcj1 : cOf R (j + 1) = c + 1 := by unfold cOf; omega
  have hreg : (S.T (Fin R.t)).Regular := Chain.ofType_regular _ _ _ _ _
  obtain ⟨ho, hc, -⟩ := hreg.2.2 (j + 1) (c + 1) (by omega)
  have hvN := volNat_Cgrp_pos ν ho hc ((S.T (Fin R.t)).bas (j + 1) (c + 1) (by omega)) 1
  set V : X.K := Loc.volN X.K (Loc.Cbe (Jat (Pr := Pr) (R := R) cst.sharp (j + 1) P.1) (1 : AutY X R (j + 1)))
      (Loc.N1 X.E (R.N (j + 1)) (cOf R (j + 1)) ⊓ stabL X.E _ (lamYat (Pr := Pr) (R := R) (j + 1) P.1)) with hV
  set W : ℝ := volNat ν ((S.T (Fin R.t)).bas (j + 1) (c + 1) (by omega)) (Cgrp ((S.T (Fin R.t)).lev (j + 1) (c + 1) (by omega)).J 1) with hW
  have hvol : V ≠ 0 := by
    rw [hV, hA.sharp]; exact volN_one_ne (j + 1) hA.mem hu
  let E' : XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1 + 1) ≃ Fin (R.N j + cOf R j) :=
    (e'.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by rw [hcj])))
  let E : XIx (Fin R.k) (Fin R.t) (j + 1) ⊕ Fin (c + 1) ≃ Fin (R.N (j + 1) + cOf R (j + 1)) :=
    (e.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by rw [hcj1])))
  have hE'0 : IsOrd (yPos (fun a => (e' a).val) (R.N j)) E' := by
    rintro (a | a) <;> simp [E', yPos]
  have hE0 : IsOrd (yPos (fun a => (e a).val) (R.N (j + 1))) E := by
    rintro (a | a) <;> simp [E, yPos]
  have hf' : (fun a => (e' a).val) = xPos := funext he'
  have hf : (fun a => (e a).val) = xPos := funext he
  have hE' : IsOrd (yPos xPos (R.N j)) E' := hf' ▸ hE'0
  have hE : IsOrd (yPos xPos (R.N (j + 1))) E := hf ▸ hE0
  have hΦE := GlobalTheory.T.symLevelTestFunctions_agree_rationalPoints X.E X.K k P.1 (qOf P.1) ι σ₀ (psi0P Ch P.1) (chiP Ch P.1) s R.k S hA.tie
    R.t j (c + 1) (by omega) (R.N j) (cOf R j) (R.N (j + 1)) (cOf R (j + 1)) rfl rfl hcj hcj1 E' E hE' hE
  have hpsi : ∀ a, IntAt P.1 a → (S.ψ (ι (a / (qOf P.1 : X.E))) : ℂ) = σ₀ (cst.psi P (a / (qOf P.1 : X.E))) := by
    intro a ha
    rw [hA.tie.psi a ha, hA.psi0 a ha]
  have hsum := GlobalTheory.T.unfoldingIntegral_eq_finiteSum_overNumberField X.E X.K k P.1 (qOf P.1) ι S.ϖ σ₀ S.ψ ν (cst.psi P) hA.tie.compl S.unif S.cond hν hpsi
    (XIx (Fin R.k) (Fin R.t) j) (XIx (Fin R.k) (Fin R.t) (j + 1)) (c + 1) (R.N j) (cOf R j) (R.N (j + 1)) (cOf R (j + 1))
    cst.A cst.B (by omega) hcj hcj1 (by omega) hA.ok.B_pos e' e E' E hE'0 hE0 _ _ hΦE
    (fun x hx => phi_supp S (Fin R.t) j (c + 1) (by omega) x hx)
    (fun x y hy => phi_per S (Fin R.t) j (c + 1) (by omega) x y hy)
  have hrS : R.rS = S.ρ := by have := S.odd; unfold Ranks.rS; omega
  have hr : R.r = R.k + s + 1 := by unfold Ranks.r; omega
  refine ⟨((W⁻¹ : ℝ) : ℂ) / σ₀ V⁻¹, ?_, fun x => ?_⟩
  · exact div_ne_zero (by exact_mod_cast (inv_ne_zero hvN.ne')) ((map_ne_zero σ₀).2 (inv_ne_zero hvol))
  · have e1 : (S.T (Fin R.t)).entry S.ψ ν j c h 1 1 (toLoc ι e e' x) =
        ((W⁻¹ : ℝ) : ℂ) * opE S.ψ ν 1 ((S.T (Fin R.t)).Phi j (c + 1) (by omega)) (toLoc ι e e' x) := by
      simp only [Chain.entry, xi, flat, om_one_one]
      rfl
    have e2 : XiAt Ch sel mu cst j P 1 1 x = V⁻¹ * Loc.E1 (n' := R.N j) (c' := cOf R j) (n := R.N (j + 1)) (c := cOf R (j + 1))
        (cst.psi P) (LocE.valsQ X.E (qOf P.1) cst.A cst.B) (((qOf P.1 : X.K) ^ cst.B)⁻¹)
        (LocE.PhiGS (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k S.ρ (R.k + s + 1) R.t (j + 1) (cOf R j) (R.N j)
          (cOf R (j + 1)) (R.N (j + 1))) x := by
      unfold XiAt E1at
      rw [omPhi_one Ch sel mu cst j P hq hu]
      unfold PhiAt
      rw [if_pos hA.mem, if_pos hA.sharp, hrS, hr]
    rw [e1, hsum x, e2, map_mul]
    have h1 : σ₀ V⁻¹ ≠ 0 := (map_ne_zero σ₀).2 (inv_ne_zero hvol)
    rw [div_mul_eq_mul_div, eq_div_iff h1]
    ring
end GlobalTheory.EntryBridge
end
end
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
set_option maxHeartbeats 1000000
theorem solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k) (s : ℕ) (S : SymData k s R.k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → AtType Ch sel mu cst σ₀ P ι S → EntryAgree Ch sel mu cst σ₀ P ι S ν := by
  first | exact @GlobalTheory.EntryBridge.entry_agree | exact GlobalTheory.EntryBridge.entry_agree | (intros; apply GlobalTheory.EntryBridge.entry_agree <;> assumption)
