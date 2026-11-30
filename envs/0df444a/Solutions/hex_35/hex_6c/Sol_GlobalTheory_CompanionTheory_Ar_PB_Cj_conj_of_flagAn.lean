-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Cj.conj_of_flagAn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:14:30.567295+00:00
-- url     : https://prove2.me/submissions/77b18220-a6be-458c-b080-eb46273f1702

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_80.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugationInvariantSingularPotentialStatement
import Definitions.hex_36.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularizationStatement
import Definitions.hex_a8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicDegreeOneBiholomorphismStatement
import Definitions.hex_12.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BiholomorphicLiftSystemStatement
import Definitions.hex_2b.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftSystemComplexConjugationStatement
import Definitions.hex_88.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugationAntiholomorphicChartsStatement
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftSystemRealStructureStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_0a.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothContinuous
import Theorems.hex_67.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_fs_conj
import Theorems.hex_58.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_not_mem_top
import Theorems.hex_43.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_base
import Theorems.hex_d3.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_smooth_continuous
import Theorems.hex_6b.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_clampT_eq
import Theorems.hex_27.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_onStep_conjAvg
import Theorems.hex_be.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_conjAvg_conj
import Theorems.hex_73.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_conjAvg_log
import Theorems.hex_24.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_holoOn_comp
import Theorems.hex_f7.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_log_sub_orbit
import Theorems.hex_a6.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_cj
import Theorems.hex_6b.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_symm
import Theorems.hex_bb.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_trans
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_76.hex_e8.Thm_GlobalTheory_T_biholomorphic_lift_system
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_T_conjugation_antiholomorphic_charts
import Theorems.hex_f3.hex_0d.Thm_GlobalTheory_T_conjugation_invariant_singular_potential
import Theorems.hex_37.hex_ac.Thm_GlobalTheory_T_holomorphic_degree_one_biholomorphism
import Theorems.hex_f5.hex_c1.Thm_GlobalTheory_T_lift_system_complex_conjugation
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_T_lift_system_real_structure
import Theorems.hex_5d.hex_4a.Thm_GlobalTheory_T_singular_weight_monotone_regularization
import Theorems.hex_75.hex_22.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_continuous
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d5.hex_b2.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_interior_bdry_eq_empty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.Cj
theorem _root_.solution [Fintype Ψ] {M : FlagModel y Ψ N j} {n d : ℕ} {BM : BaseMetric M n}
    (FA : FlagAn BM d)
    (h1 : ∀ x x', SameOrbit (BM.Rb.lift x' x') (fun q => starRingEnd ℂ (BM.Rb.lift x x q)) →
      (x' ∈ bdry BM.s ↔ x ∈ bdry BM.s) ∧ rW BM.L BM.s x' = rW BM.L BM.s x)
    (h2 : ∀ p, ∀ z ∈ mcPts (mCoordIdeal y), ∀ x, x ∉ bdry BM.s → SameOrbit (basePart M.blk z) (BM.Rb.lift x x) →
      (BM.hom p).h (fun q => starRingEnd ℂ (z q)) = (BM.hom p).h z) :
    ∃ FA' : FlagAn BM d, ∀ a t, IsConjInvariantH (FA'.Re.line a t) := by
  have hdeg : IsDegreeOff FA.S.A FA.Re.R.A FA.Re.π 1 ∅ := by
    have := FA.Re.degree
    rwa [FA.deg_one, FA.br_empty] at this
  obtain ⟨g, hgπ, hπg, hgh⟩ := GlobalTheory.T.holomorphic_degree_one_biholomorphism FA.S.A FA.Re.R.A FA.Re.π FA.Re.holo hdeg
  have hsys := GlobalTheory.T.biholomorphic_lift_system FA.J_top FA.Re.R FA.S.A g FA.Re.π hgπ hπg hgh FA.Re.holo
  obtain ⟨c, hspec, hcont, hinv⟩ := GlobalTheory.T.lift_system_complex_conjugation hsys
  have hanal := GlobalTheory.T.conjugation_antiholomorphic_charts hsys c hspec hcont
  have hmem : ∀ r, FA.Re.R.lift r r ∈ mcPts (mCoordIdeal y) := fun r =>
    FA.Re.R.mem r r (FA.Re.R.mem_U r)

  have hbase : ∀ x, SameOrbit (BM.Rb.lift (FA.pr (c x)) (FA.pr (c x)))
      (cj (BM.Rb.lift (FA.pr x) (FA.pr x))) := by
    intro x
    have e1 := FA.pr_eq (g (c x))
    have e2 := FA.pr_eq (g x)
    rw [hπg] at e1 e2
    have e3 := sameOrbit_base M.blk (hspec x)
    refine sameOrbit_trans (sameOrbit_symm e1) (sameOrbit_trans e3 ?_)
    exact sameOrbit_cj e2
  have hs_eq : ∀ x, FA.S.s x x = BM.s (FA.pr x) (FA.pr x) := fun x => by rw [FA.s_eq]
  have hbd : ∀ x, x ∈ bdry FA.S.s ↔ FA.pr x ∈ bdry BM.s := fun x => by
    change FA.S.s x x = 0 ↔ BM.s (FA.pr x) (FA.pr x) = 0
    rw [hs_eq]
  have hrW : ∀ x, rW FA.S.L FA.S.s x = rW BM.L BM.s (FA.pr x) := fun x => by
    unfold rW logNormSec
    rw [hs_eq, FA.L_eq]
    rfl
  have hcb : ∀ x, c x ∈ bdry FA.S.s ↔ x ∈ bdry FA.S.s := fun x => by
    rw [hbd, hbd]; exact (h1 _ _ (hbase x)).1
  have hcr : ∀ x, rW FA.S.L FA.S.s (c x) = rW FA.S.L FA.S.s x := fun x => by
    rw [hrW, hrW]; exact (h1 _ _ (hbase x)).2

  have href : ∀ a, IsConjInvariantH (FA.Re.ref a) := fun a => by
    cases a with
    | none => rw [FA.ref_none]; exact fs_conj _
    | some p => rw [FA.ref_some]; exact fs_conj _
  have hth : ∀ a x, ∃ V : Set FA.S.X, IsOpen V ∧ x ∈ V ∧ ∃ G : FA.S.X → ℂ, FA.S.A.HoloOn V G ∧
      ∀ y' ∈ V, (FA.S.th a).φ (c x) (c y') - (FA.S.th a).φ x y' = (G y').re := fun a =>
    GlobalTheory.T.lift_system_real_structure hsys c hspec hcont hanal (FA.Re.ref a) (href a) (FA.S.th a) fun x => by
      obtain ⟨V, hV, hxV, G, hG, hGe⟩ := FA.Re.ref_pot a (g x) (Set.mem_univ _)
      refine ⟨g ⁻¹' V, hV.preimage hgh.1, hxV, G ∘ g, holoOn_comp hgh hG, fun y' hy' => ?_⟩
      have := hGe (g y') hy'
      simp only [potOf, LocPot.pullback, hπg] at this
      exact this

  have hph : ∀ p, ∀ x ∉ bdry FA.S.s, FA.S.ph (some p) (c x) = FA.S.ph (some p) x := by
    intro p x hx
    have hx' : c x ∉ bdry FA.S.s := fun h => hx ((hcb x).1 h)
    have e1 := FA.hom_eq p (g x) (by rw [hπg]; exact hx)
    have e2 := FA.hom_eq p (g (c x)) (by rw [hπg]; exact hx')
    rw [hπg] at e1 e2
    have hpx : FA.pr x ∉ bdry BM.s := fun h => hx ((hbd x).2 h)
    have hzz := FA.pr_eq (g x)
    rw [hπg] at hzz
    have hinvh : (BM.hom p).h (cj (FA.Re.R.lift (g x) (g x))) = (BM.hom p).h (FA.Re.R.lift (g x) (g x)) :=
      h2 p _ (hmem (g x)) (FA.pr x) hpx hzz
    have ho := log_sub_orbit (BM.hom p) (FA.Re.ref (some p)) (by rw [BM.hom_deg, FA.ref_some]; rfl)
      (cj_nonzero (hmem (g x)).1) (hspec x)
    have hr : (FA.Re.ref (some p)).h (cj (FA.Re.R.lift (g x) (g x))) =
        (FA.Re.ref (some p)).h (FA.Re.R.lift (g x) (g x)) := href (some p) _
    rw [hinvh, hr] at ho
    linarith
  have hphall : ∀ a, ∀ x ∉ bdry FA.S.s, FA.S.ph a (c x) = FA.S.ph a x := fun a => by
    cases a with
    | none => intro x _; rw [FA.ph_none.1]; rfl
    | some p => exact hph p

  have hreg : ∀ a, ∃ C' t' : ℝ, IsRegFamily FA.S.A FA.S.Θ FA.S.L FA.S.s (FA.S.th a) (FA.S.ph a)
        (fun t y' => (FA.S.phT a t y' + FA.S.phT a t (c y')) / 2) C' t' ∧
      IsRegFamilyC2 FA.S.A FA.S.s (FA.S.ph a) fun t y' => (FA.S.phT a t y' + FA.S.phT a t (c y')) / 2 :=
    fun a => GlobalTheory.T.conjugation_invariant_singular_potential (d + 1) FA.S.X FA.S.A FA.S.Θ FA.S.L FA.S.s FA.S.nb FA.S.m FA.S.W FA.S.potL FA.S.sec
      FA.S.snc FA.S.norm_le FA.S.potΘ FA.S.posΘ c hcont hinv hanal hcb hcr (FA.S.th a) (FA.S.ph a) (FA.S.phT a)
      FA.S.C FA.S.t₀ (FA.S.sing a).1 (hth a) (hphall a) (FA.S.reg a) (FA.S.c2 a)
  choose Cf tf hregf hc2f using hreg
  have hne : (Finset.univ : Finset (Option (Ψ × Fin N))).Nonempty := ⟨none, Finset.mem_univ _⟩
  set T : ℝ := min (min (Finset.univ.inf' hne tf) FA.S.t₀) (Real.exp (-1)) with hTdef
  have ht00 : 0 < FA.S.t₀ := (FA.S.reg none).1
  have hT0 : 0 < T := by
    refine lt_min (lt_min ?_ ht00) (Real.exp_pos _)
    rw [Finset.lt_inf'_iff]
    exact fun a _ => (hregf a).1
  have hTS : T ≤ FA.S.t₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hTf : ∀ a, T ≤ tf a := fun a =>
    ((min_le_left _ _).trans (min_le_left _ _)).trans (Finset.inf'_le _ (Finset.mem_univ a))
  have hTe : T ≤ Real.exp (-1) := min_le_right _ _
  set Cs : ℝ := ∑ a, |Cf a| with hCs
  have hCle : ∀ a, |Cf a| ≤ Cs := fun a =>
    Finset.single_le_sum (f := fun a => |Cf a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have hreg' : ∀ a, IsRegFamily FA.S.A FA.S.Θ FA.S.L FA.S.s (FA.S.th a) (FA.S.ph a)
      (fun t y' => (FA.S.phT a t y' + FA.S.phT a t (c y')) / 2) Cs T := fun a =>
    (GlobalTheory.T.singular_weight_monotone_regularization (d + 1) FA.S.X FA.S.A FA.S.Θ FA.S.L FA.S.s FA.S.nb FA.S.m FA.S.W FA.S.potL FA.S.sec
      FA.S.snc FA.S.norm_le FA.S.potΘ FA.S.posΘ).2.1 _ _ _ _ _ _ _ (hCle a) hT0 (hTf a) hTe (hregf a) (FA.S.sing a).1

  have hline : ∀ a t, 0 < t → t ≤ T → ∀ x,
      Real.log ((avgLine FA.Re T a t).h (FA.Re.R.lift x x)) =
        Real.log ((FA.Re.ref a).h (FA.Re.R.lift x x)) +
        (FA.S.phT a t (FA.Re.π x) + FA.S.phT a t (c (FA.Re.π x))) / 2 := by
    intro a t h0 ht x
    cases a with
    | none =>
      have e := FA.Re.line_eq none t h0 (ht.trans hTS) x
      change Real.log ((FA.Re.line none t).h (FA.Re.R.lift x x)) = _
      rw [e, FA.ph_none.2 t]
      simp
    | some p =>
      change Real.log ((conjAvg (FA.Re.line (some p) (clampT T t))).h (FA.Re.R.lift x x)) = _
      rw [clampT_eq h0 ht, conjAvg_log _ (hmem x).1]
      have e1 := FA.Re.line_eq (some p) t h0 (ht.trans hTS) x
      have e2 := FA.Re.line_eq (some p) t h0 (ht.trans hTS) (g (c (FA.Re.π x)))
      rw [hπg] at e2
      have hsp := hspec (FA.Re.π x)
      rw [hgπ] at hsp
      have ho := log_sub_orbit (FA.Re.line (some p) t) (FA.Re.ref (some p)) (FA.Re.line_deg _ _)
        (cj_nonzero (hmem x).1) hsp
      have hr : (FA.Re.ref (some p)).h (cj (FA.Re.R.lift x x)) = (FA.Re.ref (some p)).h (FA.Re.R.lift x x) :=
        href (some p) _
      rw [hr] at ho
      linarith
  have hpot : ∀ a t, (∀ y', FA.S.phT a t (c y') = FA.S.phT a t y') →
      (avgSys FA.S c Cs T hreg' hc2f).potT a t = FA.S.potT a t := by
    intro a t h
    have e : (fun y' => (FA.S.phT a t y' + FA.S.phT a t (c y')) / 2) = FA.S.phT a t := by
      funext y'
      rw [h y']
      ring
    change FA.S.th a + LocPot.ofFun (fun y' => (FA.S.phT a t y' + FA.S.phT a t (c y')) / 2) =
      FA.S.th a + LocPot.ofFun (FA.S.phT a t)
    rw [e]
  refine ⟨{ S := avgSys FA.S c Cs T hreg' hc2f
            Re := avgRe FA.Re c Cs T hreg' hc2f hT0 hTS hline
            J_top := FA.J_top
            deg_one := FA.deg_one
            br_empty := FA.br_empty
            ref_some := FA.ref_some
            ref_none := FA.ref_none
            line_none := FA.line_none
            ph_none := ⟨FA.ph_none.1, fun t => ?_⟩
            pos_none := ?_
            pr := FA.pr
            pr_holo := FA.pr_holo
            pr_eq := FA.pr_eq
            L_eq := FA.L_eq
            s_eq := FA.s_eq
            hom_eq := FA.hom_eq
            step := fun p t => onStep_conjAvg M (FA.step p _)
            step_ph := ?_
            flat := ?_ }, ?_⟩
  · change (fun y' => (FA.S.phT none t y' + FA.S.phT none t (c y')) / 2) = 0
    rw [FA.ph_none.2 t]
    funext y'
    simp
  · obtain ⟨c₀, hc₀, hp⟩ := FA.pos_none
    refine ⟨c₀, hc₀, fun t => ?_⟩
    rw [hpot none t fun y' => by rw [FA.ph_none.2 t]; rfl]
    exact hp t
  · refine fun p (x : FA.Re.R.X) (x' : FA.Re.R.X) hpr hblk => ?_
    obtain ⟨hph0, hpt⟩ := FA.step_ph p x x' hpr hblk
    refine ⟨hph0, fun t => ?_⟩
    change (FA.S.phT (some p) t (FA.Re.π x) + FA.S.phT (some p) t (c (FA.Re.π x))) / 2 =
      (FA.S.phT (some p) t (FA.Re.π x') + FA.S.phT (some p) t (c (FA.Re.π x'))) / 2
    have hinj : FA.pr (c (FA.Re.π x)) = FA.pr (c (FA.Re.π x')) := by
      refine BM.Rb.inj _ _ (not_mem_top rfl _) (sameOrbit_trans (hbase (FA.Re.π x)) ?_)
      have hpr' : FA.pr (FA.Re.π x) = FA.pr (FA.Re.π x') := hpr
      rw [hpr']
      exact sameOrbit_symm (hbase (FA.Re.π x'))
    have hb : ∀ k, M.blk p = some k → ∃ a : ℂ, ∀ m : ι k,
        FA.Re.R.lift (g (c (FA.Re.π x))) (g (c (FA.Re.π x))) ⟨k, m⟩ =
          a * FA.Re.R.lift (g (c (FA.Re.π x'))) (g (c (FA.Re.π x'))) ⟨k, m⟩ := by
      intro k hk
      obtain ⟨a, ha⟩ := hblk k hk
      have hs1 := hspec (FA.Re.π x)
      have hs2 := hspec (FA.Re.π x')
      rw [hgπ] at hs1 hs2
      obtain ⟨b, hb0, hbe⟩ := hs1
      obtain ⟨b', hb0', hbe'⟩ := hs2
      refine ⟨b k * starRingEnd ℂ a * (b' k)⁻¹, fun m => ?_⟩
      have e1 := congrFun hbe ⟨k, m⟩
      have e2 := congrFun hbe' ⟨k, m⟩
      rw [e1, e2]
      have e3 : FA.Re.R.lift x x ⟨k, m⟩ = a * FA.Re.R.lift x' x' ⟨k, m⟩ := ha m
      simp only [cj]
      rw [e3, map_mul]
      have := hb0' k
      field_simp
    have hlast := (FA.step_ph p (g (c (FA.Re.π x))) (g (c (FA.Re.π x')))
      (by rw [hπg, hπg]; exact hinj) hb).2 t
    rw [hπg, hπg] at hlast
    rw [hpt t, hlast]
  · intro p hp t
    have hs : FA.S.A.Smooth (FA.S.ph (some p)) := by
      have h0 := ((FA.S.reg (some p)).2.2 FA.S.t₀ ht00 le_rfl).1
      rwa [(FA.flat p hp FA.S.t₀).2.2] at h0
    have hc1 := smooth_continuous hs
    have hd : Dense (bdry FA.S.s)ᶜ :=
      interior_eq_empty_iff_dense_compl.1 (LeviFormBoundaryTopology.interior_bdry_eq_empty FA.S.sec FA.S.snc)
    have hcp : ∀ y', FA.S.ph (some p) (c y') = FA.S.ph (some p) y' :=
      congrFun (Continuous.ext_on hd (hc1.comp hcont) hc1 fun y' hy' => hph p y' hy')
    obtain ⟨f1, f2, f3⟩ := FA.flat p hp t
    have hpt : ∀ y', FA.S.phT (some p) t (c y') = FA.S.phT (some p) t y' := by
      rw [f3]; exact hcp
    have e := hpot (some p) t hpt
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; exact f1
    · rw [e]; exact f2
    · change (fun y' => (FA.S.phT (some p) t y' + FA.S.phT (some p) t (c y')) / 2) = FA.S.ph (some p)
      funext y'
      rw [hpt y', f3]
      ring
  · intro a t
    cases a with
    | none =>
      change IsConjInvariantH (FA.Re.line none t)
      rw [FA.line_none]
      exact fs_conj _
    | some p => exact conjAvg_conj _
end GlobalTheory.CompanionTheory.Ar.PB.Cj
