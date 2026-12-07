-- Prove2me | solution 2 for GlobalTheory.MeanGenus.rows_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:03.789472+00:00
-- url     : https://prove2.me/submissions/2c38e082-8944-48cc-bd05-7fa0f74a687b

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRepsOfFinite
import Definitions.hex_8a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameMiddleConjugateUnipotentStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardMiddleLatticesOverGenusLatticeStatement
import Definitions.hex_f4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMean
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_MeanGenus_sum_over_fibres
import Theorems.hex_c6.hex_d3.Thm_GlobalTheory_MeanGenus_rowLat_gmap
import Theorems.hex_09.hex_07.Thm_GlobalTheory_MeanGenus_exists_ext
import Theorems.hex_e1.hex_5b.Thm_GlobalTheory_MeanGenus_exists_res
import Theorems.hex_c3.hex_90.Thm_GlobalTheory_MeanGenus_latL_gmap
import Theorems.hex_12.hex_40.Thm_GlobalTheory_MeanGenus_Lsub_eq_of_latL
import Theorems.hex_7b.hex_ca.Thm_GlobalTheory_MeanGenus_card_autLz
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_4d.hex_6e.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_gmap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_13.hex_e4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiscriminantKernelAutomorphisms_mem_orthModIsotropicLatticePerpNegative_iff
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cc.hex_f7.Thm_GlobalTheory_T_card_middleLattices_over_genus_lattice
import Theorems.hex_26.hex_f7.Thm_GlobalTheory_T_rowBaseLattices_mem_same_hermitianGenus
import Theorems.hex_3a.hex_68.Thm_GlobalTheory_T_row_lattices_same_middle_conjugate_unipotent
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MeanGenus
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
namespace GlobalTheory.MeanGenus
theorem _root_.solution (D : D7) (u : D.what₂.Word) (hp : (Tu D u).Prime) (h3 : 3 ≤ Tu D u)
    (hs : SplitsCompletely (E := D.host.E) (Tu D u)) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u) (what₂ : Finset (LatV D)) (hrows : IsRowReps D F0 what₂)
    (Λ₀ : LatV D) (hΛ₀ : IsRowLat D F0 Λ₀) (reps : Finset (LatW D))
    (hreps : Formalism.ThetaLiftIndependence.IsClassReps (D.sp.X 0).hT (L0X D Λ₀ (lf D F0)) reps) (N : LatW D → ℝ≥0∞)
    (hN : ∀ γ ∈ Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT, ∀ L, N (Formalism.HermitianLatticesTheory.gmap γ L) = N L) :
    ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * N (L0X D Λ (lf D F0)) =
      (((Tu D u - 1) ^ D.R.f : ℕ) : ℝ≥0∞) *
        ∑ L' ∈ reps, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT L') : ℝ))⁻¹ * N L' := by
  classical
  letI iW : MulAction (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) (LatW D) := actW D
  letI iWE : MulAction (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT)
      (Submodule (𝓞 D.host.E) ((D.sp.X 0).V × D.host.E)) := actWE D
  have hT0 : ((Tu D u : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hz' : F0.z = (D.cOf u)⁻¹ • D.sp.zm := hz.trans rfl
  have hlift := GlobalTheory.T.row_lattices_same_middle_conjugate_unipotent D u hp h3 hs F0 he hz
  let p : Submodule (𝓞 D.host.E) ((D.sp.X 0).V × D.host.E) → LatW D := fun 𝓛 =>
    𝓛.comap ((LinearMap.inl D.host.E (D.sp.X 0).V D.host.E).restrictScalars (𝓞 D.host.E))
  have hp_eq : ∀ (g : Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) 𝓛, p (g • 𝓛) = g • p 𝓛 := by
    intro g 𝓛
    ext w
    show (w, (0 : D.host.E)) ∈ Formalism.HermitianLatticesTheory.gmap (hat g.1) 𝓛 ↔ w ∈ Formalism.HermitianLatticesTheory.gmap g.1 (p 𝓛)
    rw [Formalism.HermitianLatticesTheory.isomAct_mem_gmap, Formalism.HermitianLatticesTheory.isomAct_mem_gmap]
    rfl
  let 𝒜 : Set (Submodule (𝓞 D.host.E) ((D.sp.X 0).V × D.host.E)) :=
    {𝓛 | ∃ Λ', IsRowLat D F0 Λ' ∧ latL D F0 Λ' = 𝓛}
  have h𝒜 : ∀ (g : Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT), ∀ a ∈ 𝒜, g • a ∈ 𝒜 := by
    rintro g _ ⟨Λ', hΛ', rfl⟩
    obtain ⟨γ, hγ, hγe, hind⟩ := exists_ext he hz' hT0 g.2
    exact ⟨Formalism.HermitianLatticesTheory.gmap γ Λ', rowLat_gmap hγ hγe hΛ', latL_gmap hγ hind Λ'⟩
  have hrow : ∀ a ∈ 𝒜, ∃! Λ, Λ ∈ what₂ ∧
      ∃ g : Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT, g • latL D F0 Λ = a := by
    rintro _ ⟨Λ', hΛ', rfl⟩
    obtain ⟨Λ'', ⟨hΛ''s, γ, hγ, hγΛ⟩, huniq⟩ := hrows.2 Λ' hΛ'
    obtain ⟨g, hg, hind⟩ := exists_res he hz' hT0 hγ
    refine ⟨Λ'', ⟨hΛ''s, ⟨g, hg⟩, ?_⟩, ?_⟩
    · show Formalism.HermitianLatticesTheory.gmap (hat g) (latL D F0 Λ'') = latL D F0 Λ'
      rw [← hγΛ, latL_gmap hγ hind]
    · rintro Λ₁ ⟨hΛ₁s, g₁, hg₁⟩
      apply huniq
      refine ⟨hΛ₁s, ?_⟩
      obtain ⟨γ₁, hγ₁, hγ₁e, hind₁⟩ := exists_ext he hz' hT0 g₁.2
      have hrow₁ : IsRowLat D F0 Λ₁ := hrows.1 Λ₁ hΛ₁s
      have hL : latL D F0 (Formalism.HermitianLatticesTheory.gmap γ₁ Λ₁) = latL D F0 Λ' := by
        rw [latL_gmap hγ₁ hind₁]
        exact hg₁
      have hLs := Lsub_eq_of_latL he hz' hT0 hL
      obtain ⟨n, hn, -, hnΛ⟩ := hlift _ _ (rowLat_gmap hγ₁ hγ₁e hrow₁) hΛ' hLs
      exact ⟨n * γ₁, mul_mem_stabF D F0 hn hγ₁, by rw [GlobalTheory.RowMassCompare.gmap_mul', hnΛ]⟩
  have hpL : ∀ Λ, p (latL D F0 Λ) = L0X D Λ (lf D F0) := by
    intro Λ
    ext w
    exact (GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms.mem_orthModIsotropicLatticePerpNegative_iff D u F0 hz Λ w).symm
  have hreps' : ∀ a ∈ 𝒜, ∃! M, M ∈ reps ∧ ∃ g : Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT, g • M = p a := by
    rintro _ ⟨Λ', hΛ', rfl⟩
    rw [hpL]
    obtain ⟨M, ⟨hMs, g, hg, hgM⟩, huniq⟩ :=
      hreps.2 _ (GlobalTheory.T.rowBaseLattices_mem_same_hermitianGenus D u hp h3 hs F0 he hz Λ₀ hΛ₀ Λ' hΛ')
    refine ⟨M, ⟨hMs, ⟨g, hg⟩, hgM⟩, ?_⟩
    rintro M' ⟨hM's, g', hg'⟩
    exact huniq M' ⟨hM's, g'.1, g'.2, hg'⟩
  have hcount : ∀ M ∈ reps, {a | a ∈ 𝒜 ∧ p a = M}.ncard = (Tu D u - 1) ^ D.R.f := by
    intro M hM
    exact GlobalTheory.T.card_middleLattices_over_genus_lattice D u hp h3 hs F0 he hz Λ₀ hΛ₀ M (hreps.1 M hM)
  have hc : (Tu D u - 1) ^ D.R.f ≠ 0 := pow_ne_zero _ (by omega)
  have key := sum_over_fibres p hp_eq 𝒜 h𝒜 what₂ (latL D F0)
    (fun Λ hΛ => ⟨Λ, hrows.1 Λ hΛ, rfl⟩) hrow reps hreps' ((Tu D u - 1) ^ D.R.f) hc hcount N
    (fun g M => hN g.1 g.2 M)
  have hL : ∀ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * N (L0X D Λ (lf D F0)) =
      ENNReal.ofReal ((Nat.card (MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT)
        (latL D F0 Λ)) : ℝ))⁻¹ * N (p (latL D F0 Λ)) := by
    intro Λ hΛ
    have hc' : Nat.card (autLz D F0 Λ) =
        Nat.card (MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) (latL D F0 Λ)) := by
      rw [card_autLz he hz' hT0 hlift (hrows.1 Λ hΛ)]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => Iff.rfl))
    show ENNReal.ofReal ((Nat.card (autLz D F0 Λ) : ℝ))⁻¹ * _ = _
    rw [hc', hpL]
  have hR : ∀ M ∈ reps, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT M) : ℝ))⁻¹ * N M =
      ENNReal.ofReal ((Nat.card (MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) M) : ℝ))⁻¹ *
        N M := by
    intro M _
    have e : Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT M) =
        Nat.card (MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) M) :=
      Nat.card_congr
        { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          invFun := fun y => ⟨y.1.1, show _ ∧ _ from ⟨y.1.2, y.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [e]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  exact key
end GlobalTheory.MeanGenus
