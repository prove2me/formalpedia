-- Prove2me | Definitions.hex_2e.hex_9a.Def_EulerChunk3641_016bbu
-- name    : EulerChunk3641_016bbu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:48:04.863684+00:00
-- url     : https://prove2.me/theorems/2e9aced5-67f8-55a2-867d-53bd0c1d0b45
-- title:
--   EulerChunk3641_016bbu
-- statement:
--   EulerChunk3641_016bbu is a chunk in the Euler development, the 016bb successor importing only the published Def_EulerChunk3641_016bau module. It develops the terminal datum for the actual supported, mean-zero cylinder space.

import Definitions.hex_05.hex_bf.Def_EulerChunk3641_016bau
section EulerChunkUnit

/-! The literal terminal datum belongs to the actual supported, mean-zero cylinder space. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerSpatialCutoffs EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpSupportedSubspace
  EulerCylinderAngleAverage EulerCylinderConstantMap EulerCylinderSmoothOrbit EulerCylinderSobolevSpace
  EulerCylinderScalarPrimitive EulerCylinderFieldReflection
open scoped ContDiff

theorem terminal_map {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) (L : U →L[ℝ] V) :
    terminal δ hδ (L ξ) = EulerCylinderConstantMap.map period L (terminal δ hδ ξ) := by
  apply Lp.ext
  filter_upwards [terminal_ae δ hδ (L ξ),map_ae period L (terminal δ hδ ξ),
    terminal_ae δ hδ ξ] with x hl hr hu
  rw [hl,hr,hu]
  exact (L.map_smul (scalarField δ x) ξ).symm

private theorem terminal_vector_average (δ : ℝ) (hδ : 0 < δ) :
    average period (terminal δ hδ unitVector) = 0 := by
  let J := EulerCylinderSmoothOrbit.sobolev period 3 (terminal δ hδ unitVector)
    (terminal_orbit_contDiff δ hδ unitVector)
  have hval : value period J = terminal δ hδ unitVector :=
    EulerCylinderSmoothOrbit.sobolev_value period 3 (terminal δ hδ unitVector)
      (terminal_orbit_contDiff δ hδ unitVector)
  have hrep : (value period J : LiftDomain period → Space) =ᵐ[liftMeasure period]
      field δ unitVector := by
    rw [hval]
    exact terminal_ae δ hδ unitVector
  have havg := (average_eq_zero_iff period J (field δ unitVector)
    (compactField δ hδ unitVector).continuous hrep).2 (field_integral_zero δ unitVector)
  rwa [hval] at havg

theorem terminal_average_zero {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] (δ : ℝ) (hδ : 0 < δ) (ξ : U) :
    average period (terminal δ hδ ξ) = 0 := by
  let L : Space →L[ℝ] U := (toSpanSingleton ℝ ξ).comp scalarProject
  have hunit : scalarProject unitVector = 1 := by
    simpa only [scalarEmbed,toSpanSingleton_apply,one_smul] using project_embed 1
  have hL : L unitVector = ξ := by
    change scalarProject unitVector • ξ = ξ
    rw [hunit,one_smul]
  rw [← hL,terminal_map δ hδ unitVector L,
    average_intertwines period (EulerCylinderConstantMap.map period L)
      (fun s u => map_translation period L (0,s) u),terminal_vector_average δ hδ,map_zero]

theorem terminal_supported {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) (S : Set Space) (hS : MeasurableSet S)
    (hs : tsupport innerCutoff ⊆ S) : terminal δ hδ ξ ∈ Supported period U S hS := by
  apply (mem_supportedSpace_ae (liftMeasure period) (spatialSet period S)
    (spatialSet_measurable period S hS) _).2
  filter_upwards [terminal_ae δ hδ ξ] with x hx hn
  rw [hx]
  apply field_zero_outside δ ξ x
  exact fun hh => hn (hs hh)

theorem terminal_reflection {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) :
    reflection period (terminal δ hδ ξ) = -terminal δ hδ ξ := by
  simpa only [neg_one_smul] using reflection_of_representative period
    (terminal δ hδ ξ) (field δ ξ) (terminal_ae δ hδ ξ) (-1)
    (fun x => by simpa only [neg_one_smul] using field_odd δ ξ x)

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-!
True mixed L² derivative bounds for compact smooth cylinder data. One
fixed compact support set supplies the L² mass factor at every order.
The conversion to fixed-Hq word sums is performed once on the initial
datum, before any same-radius inverse estimate is applied.
-/

noncomputable section

namespace EulerCylinderCompact

open Set MeasureTheory ContinuousLinearMap EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerMetricTransport EulerLiftedWeakDerivative
  EulerLpDerivative EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

universe u

variable (P : ℝ) [Fact (0 < P)]

def supportMass (K : Set (LiftDomain P)) (hK : IsCompact K) : ℝ :=
  ‖(indicatorConstLp 2 hK.isClosed.measurableSet hK.measure_ne_top (1 : ℝ) :
    Lp ℝ 2 (liftMeasure P))‖

namespace CompactField

variable {P} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fact (0 < P)] in
theorem derivative_support (A : CompactField P V) : tsupport A.derivative.field ⊆ tsupport A.field := by
  apply closure_minimal _ (isClosed_tsupport A.field)
  intro x hx
  by_contra hn
  exact hx (fieldFDeriv_zero_outside P A.field x hn)

theorem toLp_norm_le (A : CompactField P V) (K : Set (LiftDomain P)) (hK : IsCompact K)
    (hs : tsupport A.field ⊆ K) (C : ℝ) (hb : ∀ x, ‖A.field x‖ ≤ C) :
    ‖A.toLp‖ ≤ C*supportMass P K hK := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [A.toLp_ae,
    (indicatorConstLp_coeFn (p := 2) (μ := liftMeasure P)
      (hs := hK.isClosed.measurableSet) (hμs := hK.measure_ne_top) (c := (1 : ℝ)))] with x ha hk
  rw [ha,hk]
  by_cases hx : x ∈ K
  · simpa only [Set.indicator_of_mem hx,norm_one,mul_one] using hb x
  · have hz : A.field x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    simp only [Set.indicator_of_notMem hx,hz,norm_zero,mul_zero,le_refl]

private theorem norm_iteratedFDeriv_translation_aux (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : CompactField P V)
      (K : Set (LiftDomain P)) (hK : IsCompact K) (_hs : tsupport A.field ⊆ K)
      (C : ℝ) (_hb : ∀ x, ‖iteratedFDeriv ℝ n (localFieldLift P A.field x) 0‖ ≤ C)
      (a : LiftTangent),
      ‖iteratedFDeriv ℝ n (fun b : LiftTangent => translate P b A.toLp) a‖ ≤ C*supportMass P K hK := by
  induction n with
  | zero =>
    intro V _ _ A K hK hs C hb a
    rw [norm_iteratedFDeriv_zero,LinearIsometry.norm_map]
    apply A.toLp_norm_le K hK hs C
    intro x
    simpa only [norm_iteratedFDeriv_zero,localFieldLift,Prod.fst_zero,Prod.snd_zero,
      AddCircle.coe_zero,add_zero] using hb x
  | succ n ih =>
    intro V _ _ A K hK hs C hb a
    rw [← norm_iteratedFDeriv_fderiv,A.translation_fderiv]
    have hl := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := LiftTangent)
      (F := CylinderL2 P (LiftTangent →L[ℝ] V)) (G := LiftTangent →L[ℝ] CylinderL2 P V)
      (derivativeBundling (liftMeasure P))
      (A.derivative.translation_contDiff.contDiffAt (x := a)) (n := n) ENat.LEInfty.out
    have hi := ih (LiftTangent →L[ℝ] V) A.derivative K hK
      (A.derivative_support.trans hs) C (fun x => by
        change ‖iteratedFDeriv ℝ n (localFieldLift P (fieldFDeriv P A.field) x) 0‖ ≤ C
        rw [localFieldLift_fieldFDeriv,norm_iteratedFDeriv_fderiv]
        exact hb x) a
    exact hl.trans ((mul_le_mul_of_nonneg_right
      (derivativeBundling_norm_le_one (P := LiftTangent) (V := V) (liftMeasure P)) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hi))

theorem norm_iteratedFDeriv_translation_le (A : CompactField P V)
    (K : Set (LiftDomain P)) (hK : IsCompact K) (hs : tsupport A.field ⊆ K)
    (n : ℕ) (C : ℝ) (hb : ∀ x, ‖iteratedFDeriv ℝ n (localFieldLift P A.field x) 0‖ ≤ C)
    (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent => translate P b A.toLp) a‖ ≤ C*supportMass P K hK :=
  norm_iteratedFDeriv_translation_aux n V A K hK hs C hb a

theorem translation_gevrey (A : CompactField P V)
    (K : Set (LiftDomain P)) (hK : IsCompact K) (hs : tsupport A.field ⊆ K)
    (R C : ℝ) (hb : ∀ n x, ‖iteratedFDeriv ℝ n (localFieldLift P A.field x) 0‖ ≤ C*majorant R 0 n)
    (n : ℕ) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent => translate P b A.toLp) a‖ ≤
      (C*supportMass P K hK)*majorant R 0 n :=
  (A.norm_iteratedFDeriv_translation_le K hK hs n (C*majorant R 0 n) (hb n) a).trans_eq (by ring)

theorem translation_block_bound {ι : Type*} [Fintype ι]
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (A : CompactField P V) (K : Set (LiftDomain P)) (hK : IsCompact K) (hs : tsupport A.field ⊆ K)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n (localFieldLift P A.field x) 0‖ ≤ C*majorant R 0 n)
    (n : ℕ) (a : LiftTangent) :
    block directions q (fun b : LiftTangent => translate P b A.toLp) n a ≤
      sobolevCoefficientAmplitude ι q R (C*supportMass P K hK)*
        majorant (sobolevCoefficientRadius ι R) 0 n := by
  have hm : 0 ≤ supportMass P K hK := norm_nonneg _
  have hi := coefficientBlock_of_tensor_bound directions hd q
    (fun b : LiftTangent => translate P b A.toLp) A.translation_contDiff
    R (C*supportMass P K hK) hR (mul_nonneg hC hm) (A.translation_gevrey K hK hs R C hb) n a
  have hpow : (1 : ℝ) ≤ (2 : ℝ)^q := one_le_pow₀ (by norm_num)
  have hl : block directions q (fun b : LiftTangent => translate P b A.toLp) n a ≤
      coefficientBlock directions q (fun b : LiftTangent => translate P b A.toLp) n a := by
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hpow (block_nonneg directions q _ n a))
  exact hl.trans hi

end CompactField
end EulerCylinderCompact
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Actual mixed L² and fixed-Hq bounds for χ₁(y) fδ(θ) ξT.  All constants
are explicit: the only support factor is the fixed L² mass of the cutoff
support cylinder.  The one-time conversion from tensor jets to words
precedes the fixed-radius linear solves.
-/

noncomputable section

namespace EulerPacketTerminalDatum

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerSpatialCutoffs EulerPeriodicProfile EulerGevreyCutoff
  EulerCylinderCompact EulerLpCylinderTranslation EulerGevrey EulerGevreyFunctions
  EulerParameterWordGevrey EulerOperatorGevreyCalculus
open scoped ContDiff

def jetRadius (δ : ℝ) : ℝ := 64 + 40 * (δ^2)⁻¹

def scalarJetCost (δ : ℝ) : ℝ := 3 * (9 / rawBump 0)^3 * (100 * (δ^2)⁻¹)

theorem jetRadius_nonneg (δ : ℝ) : 0 ≤ jetRadius δ := by
  unfold jetRadius
  positivity

theorem scalarJetCost_nonneg (δ : ℝ) : 0 ≤ scalarJetCost δ := by
  have := rawBump_pos_zero
  unfold scalarJetCost
  positivity

private theorem cutoffLift_bound (y : Space) (n : ℕ) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent => innerCutoff (y+b.1)) a‖ ≤
      (9 / rawBump 0)^3 * majorant 64 0 n := by
  let L : LiftTangent →L[ℝ] Space := ContinuousLinearMap.fst ℝ Space ℝ
  have hf : ContDiff ℝ ∞ (fun z : Space => innerCutoff (y+z)) :=
    innerCutoff_contDiff.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ n ((fun z : Space => innerCutoff (y+z)) ∘ L) a‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf a ENat.LEInfty.out]
  rw [iteratedFDeriv_comp_add_left]
  have hn := (iteratedFDeriv ℝ n (fun z : Space => innerCutoff (y+z)) (L a)).norm_compContinuousLinearMap_le
    (fun _ => L)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,iteratedFDeriv_comp_add_left] at hn
  have hp : ‖L‖^n ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg L) (norm_fst_le ℝ Space ℝ) n
  exact hn.trans ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
    (by simpa only [mul_one] using innerCutoff_gevrey n (y+L a)))

theorem scalarField_jet_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (n : ℕ) (x : LiftDomain period) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (localFieldLift period (scalarField δ) x) a‖ ≤
      scalarJetCost δ * majorant (jetRadius δ) 0 n := by
  rcases x with ⟨y,θ⟩
  obtain ⟨s,hs⟩ := QuotientAddGroup.mk_surjective θ
  rw [← hs,local_scalarField]
  have hc : 0 ≤ (9 / rawBump 0)^3 := by have := rawBump_pos_zero; positivity
  have hp : 0 ≤ 100*(δ^2)⁻¹ := by positivity
  have hR₁ : (64 : ℝ) ≤ jetRadius δ := le_add_of_nonneg_right (by positivity)
  have hR₂ : 40*(δ^2)⁻¹ ≤ jetRadius δ := by unfold jetRadius; linarith
  have hb₁ (k : ℕ) (b : LiftTangent) :=
    (cutoffLift_bound y k b).trans (mul_le_mul_of_nonneg_left
      (majorant_radius_mono 64 (jetRadius δ) (by norm_num) hR₁ 0 k) hc)
  have hb₂ (k : ℕ) (b : LiftTangent) :
      ‖iteratedFDeriv ℝ k (fun z : LiftTangent => profile δ (s+z.2)) b‖ ≤
        (100*(δ^2)⁻¹) * majorant (jetRadius δ) 0 k := by
    have hh := affine_composition_bound (profile δ) (profile_contDiff δ hδ)
      (ContinuousLinearMap.snd ℝ Space ℝ) s (40*(δ^2)⁻¹) (100*(δ^2)⁻¹) 1
      (by positivity) hp (by norm_num) (norm_snd_le ℝ Space ℝ)
      (profile_gevrey δ hδ hδ1) k b
    simp only [mul_one,add_comm _ s] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (majorant_radius_mono _ (jetRadius δ) (by positivity) hR₂ 0 k) hp)
  exact product_bound _ _
    (innerCutoff_contDiff.comp (contDiff_const.add contDiff_fst))
    ((profile_contDiff δ hδ).comp (contDiff_const.add contDiff_snd))
    (jetRadius δ) ((9/rawBump 0)^3) (100*(δ^2)⁻¹)
    (jetRadius_nonneg δ) hc hp hb₁ hb₂ n a

theorem field_jet_bound {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
    (n : ℕ) (x : LiftDomain period) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (localFieldLift period (field δ ξ) x) a‖ ≤
      (scalarJetCost δ * ‖ξ‖) * majorant (jetRadius δ) 0 n := by
  let L : ℝ →L[ℝ] U := toSpanSingleton ℝ ξ
  have hn := L.norm_iteratedFDeriv_comp_left
    ((scalarField_smooth δ hδ x).contDiffAt (x := a)) (n := n) ENat.LEInfty.out
  change ‖iteratedFDeriv ℝ n (L ∘ localFieldLift period (scalarField δ) x) a‖ ≤ _
  exact hn.trans ((mul_le_mul_of_nonneg_left (scalarField_jet_bound δ hδ hδ1 n x a)
    (norm_nonneg L)).trans_eq (by simp only [L,norm_toSpanSingleton]; ring))

def terminalMass : ℝ := supportMass period supportSet supportSet_compact

theorem terminalMass_nonneg : 0 ≤ terminalMass := norm_nonneg _

theorem terminal_jet_bound {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U) (n : ℕ) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent => translate period b (terminal δ hδ ξ)) a‖ ≤
      (scalarJetCost δ * ‖ξ‖ * terminalMass) * majorant (jetRadius δ) 0 n :=
  (compactField δ hδ ξ).translation_gevrey supportSet supportSet_compact (field_support δ ξ)
    (jetRadius δ) (scalarJetCost δ * ‖ξ‖) (fun k x => field_jet_bound δ hδ hδ1 ξ k x 0) n a

def wordRadius (ι : Type*) [Fintype ι] (δ : ℝ) : ℝ :=
  sobolevCoefficientRadius ι (jetRadius δ)

def wordCost (ι : Type*) [Fintype ι] (q : ℕ) (δ : ℝ) : ℝ :=
  sobolevCoefficientAmplitude ι q (jetRadius δ) (scalarJetCost δ * terminalMass)

theorem terminal_block_bound {ι U : Type*} [Fintype ι]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b : LiftTangent => translate period b (terminal δ hδ ξ)) n a ≤
      sobolevCoefficientAmplitude ι q (jetRadius δ) (scalarJetCost δ * ‖ξ‖ * terminalMass) *
        majorant (wordRadius ι δ) 0 n :=
  (compactField δ hδ ξ).translation_block_bound directions hd q supportSet supportSet_compact
    (field_support δ ξ) (jetRadius δ) (scalarJetCost δ * ‖ξ‖)
    (jetRadius_nonneg δ) (mul_nonneg (scalarJetCost_nonneg δ) (norm_nonneg ξ))
    (fun k x => field_jet_bound δ hδ hδ1 ξ k x 0) n a

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! The manuscript's literal compact wave is an admissible terminal coordinate field. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerParameterWordGevrey EulerGevrey EulerOperatorGevreyCalculus
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support)

def initialData : InitialData period D where
  value := ⟨terminal δ hδ ξ,terminal_supported δ hδ ξ D.support D.support_measurable hs⟩
  orbit := terminal_orbit_contDiff δ hδ ξ
  mean_zero := terminal_average_zero δ hδ ξ

theorem initialData_value : ((initialData D δ hδ ξ hs).value : CylinderL2 period U) =
    terminal δ hδ ξ := rfl

theorem initialData_bound {ι : Type*} [Fintype ι]
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hδ1 : δ ≤ 1) (n : ℕ) :
    block directions q (fun b => translate period b
      ((initialData D δ hδ ξ hs).value : CylinderL2 period U)) n 0 ≤
      sobolevCoefficientAmplitude ι q (jetRadius δ) (scalarJetCost δ * ‖ξ‖ * terminalMass) *
        majorant (wordRadius ι δ) 0 n :=
  terminal_block_bound directions hd q δ hδ hδ1 ξ n 0

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! A common-radius envelope for the literal compact terminal wave. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerParameterWordGevrey EulerGevrey EulerOperatorGevreyCalculus

variable {ι : Type*} [Fintype ι]

theorem wordRadius_nonneg (δ : ℝ) : 0 ≤ wordRadius ι δ :=
  sobolevCoefficientRadius_nonneg (jetRadius δ) (jetRadius_nonneg δ)

theorem wordCost_nonneg (q : ℕ) (δ : ℝ) : 0 ≤ wordCost ι q δ :=
  sobolevCoefficientAmplitude_nonneg q (jetRadius δ) (scalarJetCost δ * terminalMass)
    (jetRadius_nonneg δ) (mul_nonneg (scalarJetCost_nonneg δ) terminalMass_nonneg)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support)
  (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ) (hδ1 : δ ≤ 1)

include hd hδ1

theorem initialData_word_bound (n : ℕ) :
    block directions q (fun a => translate period a
      ((initialData D δ hδ ξ hs).value : CylinderL2 period U)) n 0 ≤
      (wordCost ι q δ*‖ξ‖)*majorant (wordRadius ι δ) 0 n := by
  apply (initialData_bound D δ hδ ξ hs directions hd q hδ1 n).trans_eq
  unfold wordCost sobolevCoefficientAmplitude
  ring

theorem initialData_common_radius (R : ℝ) (hR : wordRadius ι δ ≤ R) (n : ℕ) :
    block directions q (fun a => translate period a
      ((initialData D δ hδ ξ hs).value : CylinderL2 period U)) n 0 ≤
      (wordCost ι q δ*‖ξ‖)*majorant R 0 n :=
  (initialData_word_bound D δ hδ ξ hs directions hd q hδ1 n).trans
    (mul_le_mul_of_nonneg_left (majorant_radius_mono _ R (wordRadius_nonneg δ) hR 0 n)
      (mul_nonneg (wordCost_nonneg q δ) (norm_nonneg ξ)))

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual primary closes the first packet grade.  Its terminal scalar
amplitude is canceled against the actual time profile, and only fixed source
costs are absorbed into the radius. -/

noncomputable section

namespace EulerTransversePacketPrimary.Budget

open Set EulerSmoothLimit EulerTransversePacketProvider EulerPacketCylinderField
  EulerPacketProfileRecursion EulerPacketShiftArithmetic EulerContinuousTimeWeight
  EulerParameterWordGevrey EulerGevrey EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerPacketTimeProfile EulerCylinderSobolev

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  {L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6}
  (H : Budget L) (N : EulerTransversePacketJoin.NormalBudget D 6 L.R) (C : ℝ)

/-- C bounds the unmultiplied terminal datum.  No guard involves the scalar
amplitude α, and the original radius is retained. -/
structure GradeGuards : Prop where
  terminal_nonneg : 0 ≤ C
  common : H.commonCost*C ≤ L.R
  corrector : H.correctorAmplitude (P := P) N*C ≤ L.R
  correctorTime : H.correctorTimeAmplitude (P := P) N*C ≤ L.R
  pressureGradient : 3*H.pressureAmplitude (P := P) N*C ≤ L.R

variable (W : GradeGuards (P := P) H N C) (Y : InitialData P D) (α : ℝ) (hα : 0 < α)
  (hYb : ∀ n, block standardDirection 6 (fun a => translate P a (Y.value : CylinderL2 P U)) n 0 ≤
    (α*C)*majorant L.R 0 n)

include W hYb hα

theorem grade_fields :
    ((vectorField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) ∧
    ((vectorDerivativeField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) ∧
    ((correctorField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) ∧
    ((correctorDerivativeField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) ∧
    ((scalarGradientField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) := by
  have ha := mul_nonneg hα.le W.terminal_nonneg
  have hv : ((vectorField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((H.commonCost*C)*α) 3 := by
    intro n
    simpa only [Field.normalized_path,vectorField,Nat.zero_add,mul_assoc,mul_left_comm,mul_comm] using H.velocity_common_bound Y _ ha 0 hYb n
  have ht : ((vectorDerivativeField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((H.commonCost*C)*α) 3 := by
    intro n
    simpa only [Field.normalized_path,vectorDerivativeField,Nat.zero_add,mul_assoc,mul_left_comm,mul_comm] using H.derivative_common_bound Y _ ha 0 hYb n
  have hc : ((correctorField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((H.correctorAmplitude (P := P) N*C)*α) 4 := by
    intro n
    simpa only [Field.normalized_path,correctorField,Nat.zero_add,mul_assoc,mul_left_comm,mul_comm] using H.corrector_bound N Y _ ha 0 hYb n
  have hct : ((correctorDerivativeField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((H.correctorTimeAmplitude (P := P) N*C)*α) 4 := by
    intro n
    simpa only [Field.normalized_path,correctorDerivativeField,Nat.zero_add,mul_assoc,mul_left_comm,mul_comm] using H.corrector_time_bound N Y _ ha 0 hYb n
  have hp : ((scalarGradientField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((3*H.pressureAmplitude (P := P) N*C)*α) 4 := by
    intro n
    simpa only [Field.normalized_path,Nat.zero_add,mul_assoc,mul_left_comm,mul_comm] using H.pressure_gradient_bound N Y _ ha 0 hYb n
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (hv.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
      L.radius_bounds.1 (mul_nonneg H.commonCost_nonneg W.terminal_nonneg) W.common (by norm_num [highShift])
  · exact (ht.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
      L.radius_bounds.1 (mul_nonneg H.commonCost_nonneg W.terminal_nonneg) W.common (by norm_num [highShift])
  · exact (hc.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
      L.radius_bounds.1 (mul_nonneg (H.correctorAmplitude_nonneg N) W.terminal_nonneg)
      W.corrector (by norm_num [highShift])
  · exact (hct.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
      L.radius_bounds.1 (mul_nonneg (H.correctorTimeAmplitude_nonneg N) W.terminal_nonneg)
      W.correctorTime (by norm_num [highShift])
  · exact (hp.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
      L.radius_bounds.1 (mul_nonneg (mul_nonneg (by norm_num) (H.pressureAmplitude_nonneg N)) W.terminal_nonneg)
      W.pressureGradient (by norm_num [highShift])

theorem profile_budget (O : Operators) (hcorrector : O.curlCorrector = D.curlCorrector P)
    (S : Scales (Icc (0 : ℝ) D.T)) (hgrowth : S.growth = α • L.fullProfile) :
    ProfileBudget (profileRegularity τ hτ hτT B Y O hcorrector) S L.R 1 := by
  obtain ⟨hv,ht,hc,hct,hp⟩ := H.grade_fields N C W Y α hα hYb
  have he : S.high 1 = α • L.fullProfile := by
    apply ContinuousMap.ext
    intro t
    rw [S.high_one,hgrowth]
  have hz := Field.wordBound_normalized_of_zero (Field.zero P D.T)
    (fun _ _ _ => rfl) D.T_pos.le (S.mean 1) (S.mean_pos 1) 6 L.R (meanShift 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Field.normalized_wordBound_congr (vectorField τ hτ hτT B Y) D.T_pos.le
      (S.high 1) (α • L.fullProfile) (S.high_pos 1)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα) he 6 (highShift 1) L.R 1 hv
  · exact Field.normalized_wordBound_congr (vectorDerivativeField τ hτ hτT B Y) D.T_pos.le
      (S.high 1) (α • L.fullProfile) (S.high_pos 1)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα) he 6 (highShift 1) L.R 1 ht
  · exact hz.mono_amplitude (zero_le_one.trans L.radius_bounds.1) zero_le_one
  · exact hz.mono_amplitude (zero_le_one.trans L.radius_bounds.1) zero_le_one
  · exact Field.normalized_wordBound_congr (correctorField τ hτ hτT B Y) D.T_pos.le
      (S.high 1) (α • L.fullProfile) (S.high_pos 1)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα) he 6 (highShift 1) L.R 1 hc
  · exact Field.normalized_wordBound_congr (correctorDerivativeField τ hτ hτT B Y) D.T_pos.le
      (S.high 1) (α • L.fullProfile) (S.high_pos 1)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα) he 6 (highShift 1) L.R 1 hct
  · exact Field.normalized_wordBound_congr (scalarGradientField τ hτ hτT B Y) D.T_pos.le
      (S.high 1) (α • L.fullProfile) (S.high_pos 1)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα) he 6 (highShift 1) L.R 1 hp

end EulerTransversePacketPrimary.Budget

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerParameterWordGevrey EulerGevrey EulerPacketCylinderField EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerCylinderSobolev

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  {L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6}
  (H : EulerTransversePacketPrimary.Budget L)
  (N : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (hR : wordRadius (Fin 4) δ ≤ L.R)
  (W : EulerTransversePacketPrimary.Budget.GradeGuards (P := period) H N (wordCost (Fin 4) 6 δ*‖ξ‖))

include hδ1 hR hα

theorem scaled_initialData_bound (n : ℕ) :
    block standardDirection 6 (fun a => translate period a
      ((initialData D δ hδ (α • ξ) hs).value : CylinderL2 period U)) n 0 ≤
      (α*(wordCost (Fin 4) 6 δ*‖ξ‖))*majorant L.R 0 n := by
  have hh := initialData_common_radius D δ hδ (α • ξ) hs standardDirection
    (fun i => by cases i using Fin.cases <;> simp [Prod.norm_def]) 6 hδ1 L.R hR n
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hα,mul_assoc,mul_left_comm,mul_comm] using hh

include W in
/-- The literal α χ₁ fδ ξT terminal datum supplies the required primary
profile budget, with every terminal jet estimate discharged. -/
theorem primary_profile_budget (O : Operators) (hcorrector : O.curlCorrector = D.curlCorrector period)
    (S : Scales (Icc (0 : ℝ) D.T)) (hgrowth : S.growth = α • L.fullProfile) :
    ProfileBudget (EulerTransversePacketPrimary.profileRegularity τ hτ hτT B
      (initialData D δ hδ (α • ξ) hs) O hcorrector) S L.R 1 :=
  H.profile_budget N _ W (initialData D δ hδ (α • ξ) hs) α hα
    (scaled_initialData_bound (L := L) δ hδ hδ1 ξ hs α hα hR) O hcorrector S hgrowth

end EulerPacketTerminalDatum
end
end EulerChunkUnit


