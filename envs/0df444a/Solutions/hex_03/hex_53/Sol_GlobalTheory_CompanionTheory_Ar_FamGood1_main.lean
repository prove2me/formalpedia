-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FamGood1.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:16:26.530586+00:00
-- url     : https://prove2.me/submissions/a56e3140-9c4e-4e26-8f0f-be9325e4b4bd

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_d7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFacts
import Theorems.hex_f4.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_span_self
import Theorems.hex_16.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_span_union
import Theorems.hex_d9.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_span_span
import Theorems.hex_8f.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_fg_of_locFree
import Theorems.hex_e9.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_mulLat_std
import Theorems.hex_34.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_fam_span
import Theorems.hex_90.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_fam_sup
import Theorems.hex_93.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_flatten_summand
import Theorems.hex_bf.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_bc_image
import Theorems.hex_f7.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_vanSub_min
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_8f.hex_63.Thm_PositivityTheory_Xgn_t_chart_noeth_frac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FamGood1
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
namespace GlobalTheory.CompanionTheory.Ar.FamGood1
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (d : ℕ), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → fnField O x = ⊤ → ∀ {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} [Fintype Sg] {r s : Sg → ℕ} (p : ℕ), p.Prime → ∀ (w : O) (χ : Sg → F → O) (φ : Equiv.Perm Sg) (D : (∀ k, ι k) → LieLatticeData Ω F n Sg r s), IsLatticeFamily O x p w χ φ D → ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (ι' : K' → Type) (_ : ∀ k, Fintype (ι' k)) (z : (Σ k, ι' k) → Ω), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O (joinCoord x z)) d ∧ (∀ c, mseg (joinCoord x z) c ≠ 0 → (pullFamily O x z D c).Good₁ (chartRing O (mseg (joinCoord x z)) c) p (fun τ a => algebraMap O Ω (χ τ a))) := by
  classical
  intro O _ _ _ Ω _ _ K _ _ ι _ x d hm hf F _ _ _ n Sg _ r s p _ w χ φ D hD
  let E := (Fin n → F) → Ω
  let T : Set E := Set.range fun j : Fin n → F => (Pi.single j (p : Ω) : E)
  have hl1 : ∀ (R : Subalgebra O Ω) (D' : LieLatticeData Ω F n Sg r s), D'.l1 R p = D'.M ⊔ spanOver R T := by
    intro R D'
    rw [LieLatticeData.l1, mulLat_std]
  let U : Option (Sg ⊕ Fin (n + 1) ⊕ Sg × Fin n) → Submodule Ω E
    | none => ⊥
    | some (.inl τ) => LinearMap.range (linMap n fun a => algebraMap O Ω (χ τ a))
    | some (.inr (.inl i)) => vanSub Ω F n i
    | some (.inr (.inr q)) => charSub (fun a => algebraMap O Ω (χ q.1 a)) q.2
  let Γ : Bool → (∀ k, ι k) → AddSubgroup E
    | true => fun c => (D c).M ⊔ spanOver (chartRing O (mseg x) c) T
    | false => fun c => (D c).M
  obtain ⟨K', i1, i2, ι', i3, z, hz, hfree⟩ := flatten_summand O Ω K ι x d hm hf
    (Bool × Option (Sg ⊕ Fin (n + 1) ⊕ Sg × Fin n)) E (fun q => U q.2) (fun q => Γ q.1) (by
      rintro ⟨b, j⟩
      cases b
      · exact ⟨hD.famM, fun c hc => fg_of_locFree _ (hD.base c hc).freeM⟩
      · refine ⟨fam_sup O x hD.famM (fam_span O x T), fun c hc => ?_⟩
        obtain ⟨S, hS, hT⟩ := fg_of_locFree _ (hD.base c hc).freeM
        refine ⟨S ∪ Finset.univ.image fun j : Fin n → F => (Pi.single j (p : Ω) : E), ?_, ?_⟩
        · rw [Finset.coe_union, span_union, ← hS, Finset.coe_image, Finset.coe_univ, Set.image_univ]
        · rw [Finset.coe_union, Submodule.span_union, hT, top_sup_eq])
  refine ⟨K', i1, i2, ι', i3, z, hz, fun c hc => ?_⟩
  obtain ⟨hc0, hle⟩ := ((PositivityTheory.Xgn.t_chart_noeth_frac O Ω K ι x).2.2 K' ι' z).2 c hc
  have hM : (pullFamily O x z D c).M =
      spanOver (chartRing O (mseg (joinCoord x z)) c) (Γ false (restrictChart c) : Set E) := by
    show spanOver _ (bcMap Ω Ω _ '' _) = _
    rw [bc_image]
  have hL : (pullFamily O x z D c).l1 (chartRing O (mseg (joinCoord x z)) c) p =
      spanOver (chartRing O (mseg (joinCoord x z)) c) (Γ true (restrictChart c) : Set E) := by
    rw [hl1, hM, ← span_union]
    have hst := (hD.base _ hc0).freeM.1
    have : Γ true (restrictChart c) =
        spanOver (chartRing O (mseg x) (restrictChart c)) (((D (restrictChart c)).M : Set E) ∪ T) := by
      rw [span_union, span_self _ hst]
    rw [this, span_span _ hle]
  have hr : Module.finrank Ω E = Fintype.card F ^ n := by simp [E]
  refine ⟨?_, fun τ => ?_, fun i => ?_, fun τ i => ?_⟩
  · rw [hL, ← hr]
    exact (hfree (true, none) c hc).1
  · rw [hL]
    exact (hfree (true, some (.inl τ)) c hc).2
  · rw [hM, ← vanSub_min]
    exact (hfree (false, some (.inr (.inl ⟨min i n, by omega⟩))) c hc).2
  · rw [hM]
    exact (hfree (false, some (.inr (.inr (τ, i)))) c hc).2
end GlobalTheory.CompanionTheory.Ar.FamGood1
