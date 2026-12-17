-- Prove2me | solution 1 for WitnessExpansion.observation_1
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T11:59:22.176513+00:00
-- url     : https://prove2.me/submissions/9c7771db-a520-4497-b04d-992028e8873f

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

instance instSCm (D : Type) [Fintype D] [DecidableEq D] :
    SecondCountableTopology (Matrix D D ℂ) := by
  have : Countable D := Finite.to_countable
  have h : SecondCountableTopology (D → D → ℂ) := inferInstance
  exact h

instance instSCu (D : Type) [Fintype D] [DecidableEq D] :
    SecondCountableTopology (unitaryGroup D ℂ) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance instSCc (D : Type) [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ)) :
    SecondCountableTopology G.topologicalClosure :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

theorem haarProb_prob {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ)) :
    IsProbabilityMeasure (haarProb G) := by
  constructor
  unfold haarProb
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))
  simpa using this

theorem map_mul_right_haar {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ))
    (g : unitaryGroup D ℂ) (hg : g ∈ G) :
    Measure.map (fun x => x * g) (haarProb G) = haarProb G := by
  have hg' : g ∈ G.topologicalClosure := Subgroup.le_topologicalClosure _ hg
  unfold haarProb
  rw [Measure.map_map (by fun_prop) measurable_subtype_coe]
  have : ((fun x => x * g) ∘ (Subtype.val : G.topologicalClosure → _)) =
      (Subtype.val ∘ fun x => x * (⟨g, hg'⟩ : G.topologicalClosure)) := by
    funext x; rfl
  rw [this, ← Measure.map_map measurable_subtype_coe (by fun_prop)]
  set μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure) with hμ
  have hprob : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))⟩
  have hc := Measure.isMulInvariant_eq_smul_of_compactSpace (Measure.map (fun x => x * (⟨g, hg'⟩ : G.topologicalClosure)) μ) μ
  have h1 : (Measure.map (fun x => x * (⟨g, hg'⟩ : G.topologicalClosure)) μ) Set.univ = 1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp
  rw [hc] at h1
  simp at h1
  rw [h1, one_smul] at hc
  rw [hc]


instance instProbHaar {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ)) :
    IsProbabilityMeasure (haarProb G) := haarProb_prob G

variable {D : Type} [Fintype D] [DecidableEq D]

theorem wexp_conj (O : Matrix D D ℂ) (V U : unitaryGroup D ℂ) (ρ : Matrix D D ℂ) :
    wexp O V ((U : Matrix D D ℂ) * ρ * star (U : Matrix D D ℂ)) = wexp O (V * U) ρ := by
  unfold wexp
  congr 1
  have h1 : ((V * U : unitaryGroup D ℂ) : Matrix D D ℂ) = (V : Matrix D D ℂ) * (U : Matrix D D ℂ) := rfl
  rw [h1, star_mul]
  set X := star (V : Matrix D D ℂ) * O * (V : Matrix D D ℂ) with hX
  have e1 : star (V : Matrix D D ℂ) * O * (V : Matrix D D ℂ) * ((U : Matrix D D ℂ) * ρ * star (U : Matrix D D ℂ))
      = (X * ((U : Matrix D D ℂ) * ρ)) * star (U : Matrix D D ℂ) := by
    rw [hX]; simp only [Matrix.mul_assoc]
  have e2 : star (U : Matrix D D ℂ) * star (V : Matrix D D ℂ) * O * ((V : Matrix D D ℂ) * (U : Matrix D D ℂ)) * ρ
      = star (U : Matrix D D ℂ) * (X * ((U : Matrix D D ℂ) * ρ)) := by
    rw [hX]; simp only [Matrix.mul_assoc]
  rw [e1, e2, Matrix.trace_mul_comm]

theorem wexp_cont (O ρ : Matrix D D ℂ) : Continuous (fun V : unitaryGroup D ℂ => wexp O V ρ) := by
  unfold wexp
  refine Complex.continuous_re.comp ?_
  refine Continuous.matrix_trace ?_
  have hc : Continuous (fun V : unitaryGroup D ℂ => (V : Matrix D D ℂ)) := continuous_subtype_val
  have hs : Continuous (fun V : unitaryGroup D ℂ => star (V : Matrix D D ℂ)) := continuous_star.comp hc
  exact (((hs.matrix_mul continuous_const).matrix_mul hc).matrix_mul continuous_const)

open scoped MatrixOrder in
theorem trace_mul_nonneg_aux {A ρ : Matrix D D ℂ}
    (hA : A.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (A * ρ).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have h1 : (A * (star B * B)).trace = (B * A * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_comm A, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem wexp_nonneg {O ρ : Matrix D D ℂ} (hO : O.PosSemidef) (hρ : ρ.PosSemidef)
    (V : unitaryGroup D ℂ) : 0 ≤ wexp O V ρ := by
  unfold wexp
  have : (star (V : Matrix D D ℂ) * O * (V : Matrix D D ℂ)).PosSemidef := by
    have := hO.conjTranspose_mul_mul_same (V : Matrix D D ℂ)
    simpa [Matrix.star_eq_conjTranspose] using this
  exact trace_mul_nonneg_aux this hρ

theorem wexp_aff (O ρ₁ ρ₂ : Matrix D D ℂ) (a b : ℝ) (V : unitaryGroup D ℂ) :
    wexp O V (a • ρ₁ + b • ρ₂) = a * wexp O V ρ₁ + b * wexp O V ρ₂ := by
  unfold wexp
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul]
  simp


theorem integ_pow (O ρ : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) (α : ℝ) (hα : 1 ≤ α) :
    Integrable (fun V : unitaryGroup D ℂ => (wexp O V ρ) ^ α) (haarProb G) := by
  have hc : Continuous (fun V : unitaryGroup D ℂ => (wexp O V ρ) ^ α) :=
    (wexp_cont O ρ).rpow_const (fun _ => Or.inr (by linarith))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem moment_convex {O : Matrix D D ℂ} (hO : O.PosSemidef) (G : Subgroup (unitaryGroup D ℂ))
    (α : ℝ) (hα : 1 ≤ α) (M : ℝ) :
    Convex ℝ {ρ : Matrix D D ℂ | ρ.PosSemidef ∧ weMomentR O G α ρ ≤ M} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨(hx1.smul ha).add (hy1.smul hb), ?_⟩
  have hpt : ∀ V : unitaryGroup D ℂ, (wexp O V (a • x + b • y)) ^ α ≤
      a * (wexp O V x) ^ α + b * (wexp O V y) ^ α := by
    intro V
    rw [wexp_aff]
    have := (convexOn_rpow hα).2 (Set.mem_Ici.mpr (wexp_nonneg hO hx1 V))
      (Set.mem_Ici.mpr (wexp_nonneg hO hy1 V)) ha hb hab
    simpa [smul_eq_mul] using this
  unfold weMomentR at hx2 hy2 ⊢
  have i1 := integ_pow O x G α hα
  have i2 := integ_pow O y G α hα
  calc ∫ V, (wexp O V (a • x + b • y)) ^ α ∂(haarProb G)
      ≤ ∫ V, (a * (wexp O V x) ^ α + b * (wexp O V y) ^ α) ∂(haarProb G) :=
        integral_mono (integ_pow O _ G α hα) ((i1.const_mul a).add (i2.const_mul b)) hpt
    _ = a * ∫ V, (wexp O V x) ^ α ∂(haarProb G) + b * ∫ V, (wexp O V y) ^ α ∂(haarProb G) := by
        rw [integral_add (i1.const_mul a) (i2.const_mul b), integral_const_mul, integral_const_mul]
    _ ≤ a * M + b * M := by gcongr
    _ = M := by rw [← add_mul, hab, one_mul]

theorem inf_convex (O : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) (c : ℝ) :
    Convex ℝ {ρ : Matrix D D ℂ | ∀ᵐ V ∂(haarProb G), wexp O V ρ ≤ c} := by
  intro x hx y hy a b ha hb hab
  have hx' : ∀ᵐ V ∂(haarProb G), wexp O V x ≤ c := hx
  have hy' : ∀ᵐ V ∂(haarProb G), wexp O V y ≤ c := hy
  show ∀ᵐ V ∂(haarProb G), wexp O V (a • x + b • y) ≤ c
  filter_upwards [hx', hy'] with V h1 h2
  rw [wexp_aff]
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]


theorem mulRight_mp {G : Subgroup (unitaryGroup D ℂ)} {U : unitaryGroup D ℂ} (hU : U ∈ G) :
    MeasurePreserving (fun x : unitaryGroup D ℂ => x * U) (haarProb G) (haarProb G) :=
  ⟨by fun_prop, map_mul_right_haar G U hU⟩

theorem moment_orbit (O ρ : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) (α : ℝ) (hα : 1 ≤ α)
    (U : unitaryGroup D ℂ) (hU : U ∈ G) :
    weMomentR O G α ((U : Matrix D D ℂ) * ρ * star (U : Matrix D D ℂ)) = weMomentR O G α ρ := by
  unfold weMomentR
  simp only [wexp_conj]
  have hc : Continuous (fun V : unitaryGroup D ℂ => (wexp O V ρ) ^ α) :=
    (wexp_cont O ρ).rpow_const (fun _ => Or.inr (by linarith))
  exact (mulRight_mp hU).integral_comp' (f := MeasurableEquiv.mulRight U) (g := fun V : unitaryGroup D ℂ => (wexp O V ρ) ^ α) |>.symm ▸ rfl


theorem inf_orbit_le (O ρ : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ))
    (U : unitaryGroup D ℂ) (hU : U ∈ G) :
    weNormInf O G ((U : Matrix D D ℂ) * ρ * star (U : Matrix D D ℂ)) ≤ weNormInf O G ρ := by
  unfold weNormInf
  have hb : IsBoundedUnder (· ≤ ·) (ae (haarProb G)) (fun V : unitaryGroup D ℂ => wexp O V ρ) := by
    obtain ⟨b, hb⟩ := (isCompact_univ.image (wexp_cont O ρ)).bddAbove
    exact isBoundedUnder_of ⟨b, fun V => hb (Set.mem_image_of_mem (fun V : unitaryGroup D ℂ => wexp O V ρ) (Set.mem_univ V))⟩
  have h1 := ae_le_essSup hb
  have h2 := (mulRight_mp hU).quasiMeasurePreserving.tendsto_ae.eventually h1
  obtain ⟨b', hb'⟩ := (isCompact_univ.image (wexp_cont O ((U : Matrix D D ℂ) * ρ * star (U : Matrix D D ℂ)))).bddBelow
  refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_of_le (ae (haarProb G)) (x := b')
    fun V => hb' (Set.mem_image_of_mem (fun V : unitaryGroup D ℂ => wexp O V ((U : Matrix D D ℂ) * ρ * star (U : Matrix D D ℂ))) (Set.mem_univ V)))
  filter_upwards [h2] with V hV
  rw [wexp_conj]
  exact hV

theorem inf_orbit (O ρ : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ))
    (U : unitaryGroup D ℂ) (hU : U ∈ G) :
    weNormInf O G ((U : Matrix D D ℂ) * ρ * star (U : Matrix D D ℂ)) = weNormInf O G ρ := by
  refine le_antisymm (inf_orbit_le O ρ G U hU) ?_
  have := inf_orbit_le O ((U : Matrix D D ℂ) * ρ * star (U : Matrix D D ℂ)) G U⁻¹ (G.inv_mem hU)
  have e : ((U⁻¹ : unitaryGroup D ℂ) : Matrix D D ℂ) = star (U : Matrix D D ℂ) := rfl
  rw [e, star_star] at this
  have e2 : star (U : Matrix D D ℂ) * ((U : Matrix D D ℂ) * ρ * star (U : Matrix D D ℂ)) * (U : Matrix D D ℂ) = ρ := by
    have h1 : star (U : Matrix D D ℂ) * (U : Matrix D D ℂ) = 1 := Unitary.coe_star_mul_self U
    have h2 : (U : Matrix D D ℂ) * star (U : Matrix D D ℂ) = 1 := Unitary.coe_mul_star_self U
    calc _ = (star (U : Matrix D D ℂ) * (U : Matrix D D ℂ)) * ρ * (star (U : Matrix D D ℂ) * (U : Matrix D D ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = ρ := by rw [h1]; simp
  rw [e2] at this
  exact this

theorem sSup_hull (F S : Set (Matrix D D ℂ)) (nrm : Matrix D D ℂ → ℝ) (c : ℝ) (ψ : Matrix D D ℂ)
    (hS : Convex ℝ S) (hF : F ⊆ S) (hψ : ψ ∈ F) (hn : ∀ σ ∈ S, nrm σ ≤ c) (hc : nrm ψ = c) :
    sSup (nrm '' convexHull ℝ F) = c := by
  have hsub : convexHull ℝ F ⊆ S := convexHull_min hF hS
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨ψ, subset_convexHull ℝ F hψ, rfl⟩⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact hn σ (hsub hσ)
  · refine le_csSup ⟨c, ?_⟩ ⟨ψ, subset_convexHull ℝ F hψ, hc⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact hn σ (hsub hσ)


theorem ae_le_inf (O ρ : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) :
    ∀ᵐ V ∂(haarProb G), wexp O V ρ ≤ weNormInf O G ρ := by
  have hb : IsBoundedUnder (· ≤ ·) (ae (haarProb G)) (fun V : unitaryGroup D ℂ => wexp O V ρ) := by
    obtain ⟨b, hb⟩ := (isCompact_univ.image (wexp_cont O ρ)).bddAbove
    exact isBoundedUnder_of ⟨b, fun V => hb (Set.mem_image_of_mem (fun V : unitaryGroup D ℂ => wexp O V ρ) (Set.mem_univ V))⟩
  exact ae_le_essSup hb

theorem inf_le_of_ae (O σ : Matrix D D ℂ) (G : Subgroup (unitaryGroup D ℂ)) (c : ℝ)
    (h : ∀ᵐ V ∂(haarProb G), wexp O V σ ≤ c) : weNormInf O G σ ≤ c := by
  obtain ⟨b', hb'⟩ := (isCompact_univ.image (wexp_cont O σ)).bddBelow
  exact essSup_le_of_ae_le _ h (isCoboundedUnder_le_of_le (ae (haarProb G)) (x := b')
    fun V => hb' (Set.mem_image_of_mem (fun V : unitaryGroup D ℂ => wexp O V σ) (Set.mem_univ V)))

theorem main {D : Type} [Fintype D] [DecidableEq D] (O : Matrix D D ℂ)
    (hO : O.PosSemidef) (G : Subgroup (unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (unitaryGroup D ℂ))) (ψ₀ : D → ℂ) (hψ₀ : IsUnitVec ψ₀) :
    let Fpure : Set (Matrix D D ℂ) :=
      {ρ | ∃ U ∈ G, ρ = (U : Matrix D D ℂ) * proj ψ₀ * star (U : Matrix D D ℂ)}
    (∀ α : ℝ, 1 ≤ α → ∀ ψ ∈ Fpure, weThresholdR O G α (convexHull ℝ Fpure) = weNormR O G α ψ) ∧
    (∀ ψ ∈ Fpure, weThresholdInf O G (convexHull ℝ Fpure) = weNormInf O G ψ) := by
  intro Fpure
  have hpsd : ∀ ρ ∈ Fpure, ρ.PosSemidef := by
    rintro ρ ⟨U, hU, rfl⟩
    have h0 : (proj ψ₀).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ₀
    have := h0.mul_mul_conjTranspose_same (U : Matrix D D ℂ)
    simpa [Matrix.star_eq_conjTranspose] using this
  have h0mem : proj ψ₀ ∈ Fpure := ⟨1, G.one_mem, by simp⟩
  constructor
  · intro α hα ψ hψ
    have hmom : ∀ ρ ∈ Fpure, weMomentR O G α ρ = weMomentR O G α (proj ψ₀) := by
      rintro ρ ⟨U, hU, rfl⟩
      exact moment_orbit O (proj ψ₀) G α hα U hU
    unfold weThresholdR
    refine sSup_hull Fpure {ρ | ρ.PosSemidef ∧ weMomentR O G α ρ ≤ weMomentR O G α ψ}
      (fun σ => weNormR O G α σ) (weNormR O G α ψ) ψ (moment_convex hO G α hα _) ?_ hψ ?_ rfl
    · intro ρ hρ
      exact ⟨hpsd ρ hρ, ((hmom ρ hρ).trans (hmom ψ hψ).symm).le⟩
    · rintro σ ⟨hσ, hm⟩
      have hnn : 0 ≤ weMomentR O G α σ :=
        integral_nonneg fun V => Real.rpow_nonneg (wexp_nonneg hO hσ V) α
      exact Real.rpow_le_rpow hnn hm (inv_nonneg.mpr (by linarith))
  · intro ψ hψ
    have hinf : ∀ ρ ∈ Fpure, weNormInf O G ρ = weNormInf O G (proj ψ₀) := by
      rintro ρ ⟨U, hU, rfl⟩
      exact inf_orbit O (proj ψ₀) G U hU
    unfold weThresholdInf
    refine sSup_hull Fpure {ρ | ∀ᵐ V ∂(haarProb G), wexp O V ρ ≤ weNormInf O G ψ}
      (fun σ => weNormInf O G σ) (weNormInf O G ψ) ψ (inf_convex O G _) ?_ hψ ?_ rfl
    · intro ρ hρ
      have := ae_le_inf O ρ G
      rwa [(hinf ρ hρ).trans (hinf ψ hψ).symm] at this
    · intro σ hσ
      exact inf_le_of_ae O σ G _ hσ

end WitnessExpansion

theorem solution {D : Type} [Fintype D] [DecidableEq D] (O : Matrix D D ℂ)
    (hO : O.PosSemidef) (G : Subgroup (Matrix.unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (Matrix.unitaryGroup D ℂ))) (ψ₀ : D → ℂ) (hψ₀ : WitnessExpansion.IsUnitVec ψ₀) :
    let Fpure : Set (Matrix D D ℂ) :=
      {ρ | ∃ U ∈ G, ρ = (U : Matrix D D ℂ) * WitnessExpansion.proj ψ₀ * star (U : Matrix D D ℂ)}
    (∀ α : ℝ, 1 ≤ α → ∀ ψ ∈ Fpure, WitnessExpansion.weThresholdR O G α (convexHull ℝ Fpure) = WitnessExpansion.weNormR O G α ψ) ∧
    (∀ ψ ∈ Fpure, WitnessExpansion.weThresholdInf O G (convexHull ℝ Fpure) = WitnessExpansion.weNormInf O G ψ) :=
  WitnessExpansion.main O hO G hG ψ₀ hψ₀
