-- Prove2me | Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
-- name    : LeanNct_Auto_RealToErgodic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:23:47.604014+00:00
-- url     : https://prove2.me/theorems/a29ac2c4-67e5-55d1-982c-3b794008b54f
-- title:
--   Real To Ergodic
-- statement:
--   Definitions and structural lemmas for Real To Ergodic, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
public import Theorems.hex_cd.hex_74.Thm_Auto_aux_weightedCauchySchwarz_square_bound
attribute [local simp] Auto.aux_packLpCMLM_apply


set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
noncomputable def aux_rte_twistedAverage {n : ℕ} (χ : ℝ → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ ∫ s : ℝ, χ s * ∏ i,
    f i (x + s • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
noncomputable def aux_rte_twistedAverageAtScale {n : ℕ} (t : ℝ) (χ : ℝ → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  aux_rte_twistedAverage (fun s ↦ t⁻¹ * χ (t⁻¹ * s)) f
structure aux_ErgodicSystem (X : Type*) [MeasurableSpace X] (μ : Measure X)
    (n : ℕ) where
  transformation : Fin n → X → X
  measurePreserving : ∀ i, MeasurePreserving (transformation i) μ μ
  commutes : ∀ i j, Function.Commute (transformation i) (transformation j)
noncomputable def aux_ergodicAverage {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (S : aux_ErgodicSystem X μ n) (N : ℕ)
    (f : Fin n → X → ℂ) : X → ℂ :=
  fun x ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
    ∏ i, f i ((S.transformation i)^[m] x)
theorem aux_ergodicProduct_memLp_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (hn : 0 < n)
    (S : aux_ErgodicSystem X μ n) (m : ℕ) (f : Fin n → X → ℂ)
    (hf : ∀ i, MemLp (f i) (2 * n) μ) :
    MemLp (fun x ↦ ∏ i, f i ((S.transformation i)^[m] x)) 2 μ := by
  have hprod := MemLp.prod' (s := Finset.univ)
    (f := fun i x ↦ f i ((S.transformation i)^[m] x))
    (p := fun _ : Fin n ↦ (2 * n : ℝ≥0∞))
    (fun i _ ↦ (hf i).comp_measurePreserving ((S.measurePreserving i).iterate m))
  have hsum : (∑ _ : Fin n, ((2 * n : ℝ≥0∞))⁻¹)⁻¹ = 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.mul_inv (Or.inl hn0) (Or.inl hntop), inv_inv]
    calc
      (n : ℝ≥0∞)⁻¹ * (2 * n) = 2 * ((n : ℝ≥0∞)⁻¹ * n) := by ac_rfl
      _ = 2 := by rw [ENNReal.inv_mul_cancel hn0 hntop, mul_one]
  rwa [hsum] at hprod
theorem aux_ergodicAverage_memLp_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n N : ℕ} (hn : 0 < n)
    (S : aux_ErgodicSystem X μ n) (f : Fin n → X → ℂ)
    (hf : ∀ i, MemLp (f i) (2 * n) μ) :
    MemLp (aux_ergodicAverage S N f) 2 μ := by
  unfold aux_ergodicAverage
  change MemLp ((N : ℂ)⁻¹ • fun x ↦ ∑ m ∈ Finset.range N,
    ∏ i, f i ((S.transformation i)^[m] x)) 2 μ
  apply MemLp.const_smul
  apply memLp_finsetSum (Finset.range N)
  intro m _
  exact aux_ergodicProduct_memLp_two hn S m f hf
noncomputable def aux_ergodicAverageLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (hn : 0 < n)
    (S : aux_ErgodicSystem X μ n) (f : Fin n → X → ℂ)
    (hf : ∀ i, MemLp (f i) (2 * n) μ) (N : ℕ) :
    Lp ℂ 2 μ :=
  (aux_ergodicAverage_memLp_two hn S f hf).toLp (aux_ergodicAverage S N f)
noncomputable def aux_naturalVariationSeminorm {B : Type*} [SeminormedAddCommGroup B]
    (a : ℕ → B) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (J : ℕ) (N : {u : Fin (J + 1) → ℕ // StrictMono u ∧ ∀ j, 0 < u j}),
    (∑ j : Fin J,
      (‖a (N.1 j.succ) - a (N.1 j.castSucc)‖₊ : ℝ≥0∞) ^ r) ^ r⁻¹
abbrev ergodicAverage {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (S : aux_ErgodicSystem X μ n) (N : ℕ)
    (f : Fin n → X → ℂ) : X → ℂ :=
  aux_ergodicAverage S N f
abbrev ergodicAverage_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n N : ℕ} (hn : 0 < n) (S : aux_ErgodicSystem X μ n)
    (f : Fin n → X → ℂ) (hf : ∀ i, MemLp (f i) (2 * n) μ) :=
  aux_ergodicAverage_memLp_two (N := N) hn S f hf
abbrev naturalVariationSeminorm {B : Type*} [SeminormedAddCommGroup B]
    (a : ℕ → B) (r : ℝ) : ℝ≥0∞ :=
  aux_naturalVariationSeminorm a r
noncomputable abbrev _root_.Auto.rteTwistedAverage {n : ℕ} (χ : ℝ → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :=
  Auto.aux_rte_twistedAverage χ f
noncomputable abbrev _root_.Auto.rteTwistedAverageAtScale {n : ℕ} (t : ℝ) (χ : ℝ → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :=
  Auto.aux_rte_twistedAverageAtScale t χ f
noncomputable def aux_realErgodicAverage {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (S : aux_ErgodicSystem X μ n) (N : ℕ)
    (f : Fin n → X → ℝ) : X → ℝ :=
  fun x ↦ (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N,
    ∏ i, f i ((S.transformation i)^[m] x)
noncomputable def aux_realErgodicJumpEnergy {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n J : ℕ} (S : aux_ErgodicSystem X μ n)
    (N : Fin (J + 1) → ℕ) (f : Fin n → X → ℝ) : ℝ≥0∞ :=
  ∑ j : Fin J, eLpNorm
    (fun x ↦ aux_realErgodicAverage S (N j.succ) f x -
      aux_realErgodicAverage S (N j.castSucc) f x) 2 μ ^ 2
noncomputable def aux_ergodicJumpEnergy {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n J : ℕ} (S : aux_ErgodicSystem X μ n)
    (N : Fin (J + 1) → ℕ) (f : Fin n → X → ℂ) : ℝ≥0∞ :=
  ∑ j : Fin J, eLpNorm
    (fun x ↦ aux_ergodicAverage S (N j.succ) f x -
      aux_ergodicAverage S (N j.castSucc) f x) 2 μ ^ 2
@[ext]
structure Indexed (J : ℕ) where
  val : Fin J
instance (J : ℕ) : Fintype (Indexed J) :=
  Fintype.ofEquiv (Fin J)
    { toFun := fun j ↦ ⟨j⟩
      invFun := fun j ↦ j.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
def indexedEquiv (J : ℕ) : Indexed J ≃ Fin J :=
  { toFun := fun j ↦ j.val
    invFun := fun j ↦ ⟨j⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
noncomputable def decreasingSort {J : ℕ} (d : Fin J → ℝ) : Fin J → Fin J := by
  let X := Indexed J
  let key : X → Lex (OrderDual ℝ × Fin J) := fun j ↦
    toLex (OrderDual.toDual (d j.val), j.val)
  have hkey : Function.Injective key := by
    intro x y hxy
    have hsecond : x.val = y.val := by
      have := congrArg (fun z : Lex (OrderDual ℝ × Fin J) ↦ (ofLex z).2) hxy
      exact this
    exact Indexed.ext hsecond
  let inst : LinearOrder X := LinearOrder.lift' key hkey
  let e := @Fintype.orderIsoFinOfCardEq X inst _ J (by
    simpa [X] using Fintype.card_congr (indexedEquiv J))
  exact fun i ↦ (e i).val
def doubledEndpoint {J k : ℕ} (N : Fin (J + 1) → ℕ)
    (e : Fin k → Fin J) (q : Fin (k * 2)) : ℕ :=
  N (if q.val % 2 = 0 then (e q.divNat).castSucc else (e q.divNat).succ)
def evenJumpPos {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin (k * 2 - 1) :=
  ⟨2 * i.val, by omega⟩
def evenJumpStart {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin (k * 2) :=
  Fin.cast (by omega) (evenJumpPos hk i).castSucc
def evenJumpEnd {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin (k * 2) :=
  Fin.cast (by omega) (evenJumpPos hk i).succ
def allJumpStart {k : ℕ} (hk : 0 < k) (q : Fin (k * 2 - 1)) : Fin (k * 2) :=
  Fin.cast (by omega) q.castSucc
def allJumpEnd {k : ℕ} (hk : 0 < k) (q : Fin (k * 2 - 1)) : Fin (k * 2) :=
  Fin.cast (by omega) q.succ
noncomputable def sortedPrefix {J : ℕ} (d : Fin J → ℝ) (m : Fin J) :
    Finset (Fin J) :=
  (Finset.Iic m).image (decreasingSort d)
def prefixSum {n : ℕ} (b : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) : ℝ :=
  ∑ i : Fin k, b (Fin.castLE hk i)
def lowerBoundSet {n : ℕ} (S : ℝ) (lower : ℕ → ℝ) : Set (Fin n → ℝ) :=
  {y | (∑ i, y i) = S ∧ ∀ I : Finset (Fin n), I.Nonempty → lower I.card ≤ ∑ i ∈ I, y i}
def endpointWeight : (m : ℕ) → Fin m → ℕ
  | 0, i => Fin.elim0 i
  | 1, _ => 2
  | m + 2, i => Fin.cases (2 ^ (m + 1)) (endpointWeight (m + 1)) i
noncomputable def endpointReciprocalVector (m : ℕ) : Fin m → ℝ :=
  fun i ↦ (endpointWeight m i : ℝ) / (2 : ℝ) ^ (m + 1)
noncomputable def tailOf (m : ℕ) (I : Finset (Fin (m + 1))) : Finset (Fin m) :=
  I.preimage (Fin.succEmb m) (Fin.succ_injective m).injOn
def prefixWeight (m k : ℕ) (hk : k ≤ m) : ℕ :=
  ∑ i : Fin k, endpointWeight m (Fin.castLE hk i)
noncomputable def endpointPolytope (m : ℕ) : Set (Fin m → ℝ) :=
  convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin m) ↦
    fun i ↦ endpointReciprocalVector m (σ i))
abbrev rteRealVector (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def coordinatePerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    rteRealVector n ≃ₗᵢ[ℝ] rteRealVector n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π
noncomputable def coordinateAxis {n : ℕ} (i : Fin n) : rteRealVector n :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))
noncomputable def permutedSchwartz {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) :
    Fin n → SchwartzMap (rteRealVector n) ℝ :=
  fun i ↦ SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (coordinatePerm π).symm.toContinuousLinearEquiv (f (π.symm i))
noncomputable def endpointEnergy {n : ℕ} (J : ℕ) (t : Fin (J + 1) → ℝ)
    (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℝ) : ℝ≥0∞ :=
  ∑ j : Fin J, eLpNorm
      (fun x ↦ Auto.rteTwistedAverageAtScale (t j.succ) χ f x -
        Auto.rteTwistedAverageAtScale (t j.castSucc) χ f x)
      2 volume ^ 2
def mainEndpointExponent (n : ℕ) (i : Fin n) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (i.val + min (n - i.val) 2)
noncomputable def unitIntervalKernel : ℝ → ℝ :=
  (Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
noncomputable def scaleKernel (t : ℝ) (χ : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ t⁻¹ * χ (t⁻¹ * x)
def complexComponent {n : ℕ} {X : Type*} (ε : Fin n → Fin 2)
    (f : Fin n → X → ℂ) : Fin n → X → ℝ :=
  fun i x ↦ if ε i = 0 then (f i x).re else (f i x).im
def aux_complexComponentPhase {n : ℕ} (ε : Fin n → Fin 2) : ℂ :=
  ∏ i, if ε i = 0 then 1 else Complex.I
noncomputable def complexTwistedAverage {n : ℕ} (χ : ℝ → ℝ)
    (f : Fin n → rteRealVector n → ℂ) : rteRealVector n → ℂ :=
  fun x ↦ ∫ s : ℝ, (χ s : ℂ) * ∏ i,
    f i (x + s • coordinateAxis i)
noncomputable def complexTwistedAverageAtScale {n : ℕ} (t : ℝ) (χ : ℝ → ℝ)
    (f : Fin n → rteRealVector n → ℂ) : rteRealVector n → ℂ :=
  complexTwistedAverage (scaleKernel t χ) f
noncomputable def complexEndpointEnergy {n : ℕ} (J : ℕ)
    (t : Fin (J + 1) → ℝ) (χ : ℝ → ℝ)
    (f : Fin n → rteRealVector n → ℂ) : ℝ≥0∞ :=
  ∑ j : Fin J, eLpNorm
    (fun x ↦ complexTwistedAverageAtScale (t j.succ) χ f x -
      complexTwistedAverageAtScale (t j.castSucc) χ f x)
    2 volume ^ 2
noncomputable def jumpGrowth (n J : ℕ) : ℝ :=
  (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))
noncomputable def C_interpolated_real_variable_estimate (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ 666
namespace RawStability
theorem aux_axis_shear_measurePreserving {n : ℕ} {ν : Measure ℝ} [SFinite ν]
    (i : Fin n) :
    MeasurePreserving
      (fun xs : rteRealVector n × ℝ => (xs.1 + xs.2 • coordinateAxis i, xs.2))
      ((volume : Measure (rteRealVector n)).prod ν)
      ((volume : Measure (rteRealVector n)).prod ν) := by
  let a : ℝ → rteRealVector n := fun s => s • coordinateAxis i
  let G : ℝ → rteRealVector n → rteRealVector n := fun s x => x + a s
  have hGmeas : Measurable (Function.uncurry G) := by
    dsimp [G, a]
    fun_prop
  have hGmap : ∀ᵐ s : ℝ ∂ν, Measure.map (G s) volume = volume := by
    filter_upwards [] with s
    exact (measurePreserving_add_right (volume : Measure (rteRealVector n)) (a s)).map_eq
  have hskew : MeasurePreserving
      (fun sx : ℝ × rteRealVector n => (sx.1, G sx.1 sx.2))
      (ν.prod volume) (ν.prod volume) :=
    MeasurePreserving.skew_product (MeasurePreserving.id ν) hGmeas hGmap
  have hswap1 : MeasurePreserving (Prod.swap : rteRealVector n × ℝ → ℝ × rteRealVector n)
      ((volume : Measure (rteRealVector n)).prod ν) (ν.prod volume) :=
    Measure.measurePreserving_swap
  have hswap2 : MeasurePreserving (Prod.swap : ℝ × rteRealVector n → rteRealVector n × ℝ)
      (ν.prod volume) ((volume : Measure (rteRealVector n)).prod ν) :=
    Measure.measurePreserving_swap
  convert hswap2.comp (hskew.comp hswap1) using 1; rfl
theorem aux_kernel_integral_memLp
    {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure S} [SFinite μ] [SFinite ν] [IsFiniteMeasure ν]
    (K : X × S → ℂ) (hK : MemLp K 2 (μ.prod ν)) :
    MemLp (fun x : X => ∫ s : S, K (x, s) ∂ν) 2 μ := by
  let A : X → ℂ := fun x => ∫ s : S, K (x, s) ∂ν
  let B : X → ℝ := fun x => ∫ s : S, ‖K (x, s)‖ ^ (2 : ℝ) ∂ν
  let C : ℝ := ∫ s : S, (1 : ℝ) ^ (2 : ℝ) ∂ν
  have hAmeas : AEStronglyMeasurable A μ := by
    simpa only [A] using hK.aestronglyMeasurable.integral_prod_right'
  have hKsq : Integrable (fun z : X × S => ‖K z‖ ^ (2 : ℝ)) (μ.prod ν) := by
    rw [← memLp_one_iff_integrable]
    simpa using hK.norm_rpow (by norm_num) (by norm_num)
  have hB : Integrable B μ := by
    simpa only [B] using hKsq.integral_prod_left
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    exact integral_nonneg fun _ => Real.rpow_nonneg (by norm_num) _
  have hBnonneg (x : X) : 0 ≤ B x := by
    dsimp [B]
    exact integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hpoint : ∀ᵐ x ∂μ, ‖A x‖ ^ 2 ≤ C * B x := by
    filter_upwards [hK.aestronglyMeasurable.prodMk_left, hKsq.prod_right_ae] with x hxmeas hxsq
    have hx : MemLp (fun s : S => K (x, s)) 2 ν :=
      (memLp_two_iff_integrable_sq_norm hxmeas).mpr (by
        simpa only [Real.rpow_two] using hxsq)
    have hnorm : ‖A x‖ ≤ ∫ s : S, ‖K (x, s)‖ ∂ν := by
      dsimp [A]
      exact norm_integral_le_of_norm_le (hx.integrable (by norm_num)).norm
        (Filter.Eventually.of_forall fun s => le_rfl)
    have hholder := integral_mul_norm_le_Lp_mul_Lq
      (μ := ν) (f := fun _ : S => (1 : ℂ)) (g := fun s : S => K (x, s))
      Real.HolderConjugate.two_two (memLp_const (1 : ℂ)) (by simpa using hx)
    have hholder' : ∫ s : S, ‖K (x, s)‖ ∂ν ≤ Real.sqrt C * Real.sqrt (B x) := by
      simpa only [C, B, norm_one, one_mul, Real.sqrt_eq_rpow, one_div] using hholder
    have hsq : |‖A x‖| ^ 2 ≤ C * B x :=
      Auto.aux_weightedCauchySchwarz_square_bound
        hCnonneg (hBnonneg x) (by simpa [abs_of_nonneg (norm_nonneg _)] using hnorm.trans hholder')
    simpa only [abs_of_nonneg (norm_nonneg _)] using hsq
  apply (memLp_two_iff_integrable_sq_norm hAmeas).mpr
  refine (hB.const_mul C).mono' (hAmeas.norm.pow 2) ?_
  filter_upwards [hpoint] with x hx
  change |‖A x‖ ^ 2| ≤ C * B x
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hx
theorem aux_kernel_integral_sq_norm_le
    {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure S} [SFinite μ] [SFinite ν] [IsFiniteMeasure ν]
    (K : X × S → ℂ) (hK : MemLp K 2 (μ.prod ν)) :
    (∫ x : X, ‖∫ s : S, K (x, s) ∂ν‖ ^ 2 ∂μ) ≤
      ν.real Set.univ * ∫ z : X × S, ‖K z‖ ^ (2 : ℝ) ∂μ.prod ν := by
  let A : X → ℂ := fun x => ∫ s : S, K (x, s) ∂ν
  let B : X → ℝ := fun x => ∫ s : S, ‖K (x, s)‖ ^ (2 : ℝ) ∂ν
  let C : ℝ := ∫ s : S, (1 : ℝ) ^ (2 : ℝ) ∂ν
  have hA : MemLp A 2 μ := aux_kernel_integral_memLp K hK
  have hA2 : Integrable (fun x : X => ‖A x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA
  have hKsq : Integrable (fun z : X × S => ‖K z‖ ^ (2 : ℝ)) (μ.prod ν) := by
    rw [← memLp_one_iff_integrable]
    simpa using hK.norm_rpow (by norm_num) (by norm_num)
  have hB : Integrable B μ := by
    simpa only [B] using hKsq.integral_prod_left
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    exact integral_nonneg fun _ => Real.rpow_nonneg (by norm_num) _
  have hBnonneg (x : X) : 0 ≤ B x := by
    dsimp [B]
    exact integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hpoint : ∀ᵐ x ∂μ, ‖A x‖ ^ 2 ≤ C * B x := by
    filter_upwards [hK.aestronglyMeasurable.prodMk_left, hKsq.prod_right_ae] with x hxmeas hxsq
    have hx : MemLp (fun s : S => K (x, s)) 2 ν :=
      (memLp_two_iff_integrable_sq_norm hxmeas).mpr (by
        simpa only [Real.rpow_two] using hxsq)
    have hnorm : ‖A x‖ ≤ ∫ s : S, ‖K (x, s)‖ ∂ν := by
      dsimp [A]
      exact norm_integral_le_of_norm_le (hx.integrable (by norm_num)).norm
        (Filter.Eventually.of_forall fun s => le_rfl)
    have hholder := integral_mul_norm_le_Lp_mul_Lq
      (μ := ν) (f := fun _ : S => (1 : ℂ)) (g := fun s : S => K (x, s))
      Real.HolderConjugate.two_two (memLp_const (1 : ℂ)) (by simpa using hx)
    have hholder' : ∫ s : S, ‖K (x, s)‖ ∂ν ≤ Real.sqrt C * Real.sqrt (B x) := by
      simpa only [C, B, norm_one, one_mul, Real.sqrt_eq_rpow, one_div] using hholder
    have hsq : |‖A x‖| ^ 2 ≤ C * B x :=
      Auto.aux_weightedCauchySchwarz_square_bound
        hCnonneg (hBnonneg x) (by simpa [abs_of_nonneg (norm_nonneg _)] using hnorm.trans hholder')
    simpa only [abs_of_nonneg (norm_nonneg _)] using hsq
  change (∫ x : X, ‖A x‖ ^ 2 ∂μ) ≤ _
  calc
    (∫ x : X, ‖A x‖ ^ 2 ∂μ) ≤ ∫ x : X, C * B x ∂μ :=
      integral_mono_ae hA2 (hB.const_mul C) hpoint
    _ = C * ∫ x : X, B x ∂μ := integral_const_mul C B
    _ = C * ∫ z : X × S, ‖K z‖ ^ (2 : ℝ) ∂μ.prod ν := by
      congr 1
      simpa only [B] using (integral_prod (fun z : X × S => ‖K z‖ ^ (2 : ℝ)) hKsq).symm
    _ = ν.real Set.univ * ∫ z : X × S, ‖K z‖ ^ (2 : ℝ) ∂μ.prod ν := by
      congr 1
      dsimp [C]
      simp
theorem aux_kernel_toLp_norm_le_of_sq_integral_bound
    {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure S} [SFinite μ] [SFinite ν] [IsFiniteMeasure ν]
    (K : X × S → ℂ) (hK : MemLp K 2 (μ.prod ν))
    (D : ℝ) (hD : 0 ≤ D)
    (hbound : ν.real Set.univ * ∫ z : X × S, ‖K z‖ ^ (2 : ℝ) ∂μ.prod ν ≤ D ^ 2) :
    ‖(aux_kernel_integral_memLp K hK).toLp
      (fun x : X => ∫ s : S, K (x, s) ∂ν)‖ ≤ D := by
  let A : X → ℂ := fun x => ∫ s : S, K (x, s) ∂ν
  let hA : MemLp A 2 μ := aux_kernel_integral_memLp K hK
  have hA_sq : (∫ x : X, ‖A x‖ ^ 2 ∂μ) ≤ D ^ 2 := by
    calc
      (∫ x : X, ‖A x‖ ^ 2 ∂μ) ≤
          ν.real Set.univ * ∫ z : X × S, ‖K z‖ ^ (2 : ℝ) ∂μ.prod ν :=
        aux_kernel_integral_sq_norm_le K hK
      _ ≤ D ^ 2 := hbound
  rw [Lp.norm_toLp]
  rw [toReal_eLpNorm hA.aestronglyMeasurable]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hA.aestronglyMeasurable]
  change (∫ x : X, ‖A x‖ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹) ≤ D
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_iff).mpr ⟨hD, by simpa only [Real.rpow_two] using hA_sq⟩
theorem aux_compact_translated_product_memLp
    {n : ℕ} (p : Fin n → ℝ≥0∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (f : Fin n → rteRealVector n → ℂ) (hf : ∀ i, MemLp (f i) (p i) volume)
    {ν : Measure ℝ} [SFinite ν] [IsFiniteMeasure ν] :
    MemLp
      (fun xs : rteRealVector n × ℝ => ∏ i, f i (xs.1 + xs.2 • coordinateAxis i))
      2 ((volume : Measure (rteRealVector n)).prod ν) := by
  have hfactor (i : Fin n) : MemLp
      (fun xs : rteRealVector n × ℝ => f i (xs.1 + xs.2 • coordinateAxis i))
      (p i) ((volume : Measure (rteRealVector n)).prod ν) := by
    have hbase : MemLp (fun xs : rteRealVector n × ℝ => f i xs.1) (p i)
        ((volume : Measure (rteRealVector n)).prod ν) :=
      (hf i).comp_fst ν
    change MemLp
      ((fun xs : rteRealVector n × ℝ => f i xs.1) ∘
        fun xs : rteRealVector n × ℝ => (xs.1 + xs.2 • coordinateAxis i, xs.2))
      (p i) ((volume : Measure (rteRealVector n)).prod ν)
    exact hbase.comp_measurePreserving (aux_axis_shear_measurePreserving (ν := ν) i)
  have hprod : MemLp
      (fun xs : rteRealVector n × ℝ => ∏ i, f i (xs.1 + xs.2 • coordinateAxis i))
      (∑ i, (p i)⁻¹)⁻¹ ((volume : Measure (rteRealVector n)).prod ν) := by
    simpa only [Finset.prod_fn] using
      (MemLp.prod' (s := Finset.univ) (f := fun i (xs : rteRealVector n × ℝ) =>
        f i (xs.1 + xs.2 • coordinateAxis i)) (p := p)
        (fun i _ => hfactor i))
  rw [hsum] at hprod
  simpa using hprod
theorem aux_shear_factor_lintegral
    {n : ℕ} {ν : Measure ℝ} [SFinite ν]
    (f : rteRealVector n → ℂ) (hf : Measurable f) (i : Fin n) (r : ℝ) :
    (∫⁻ xs : rteRealVector n × ℝ,
      ‖f (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ r ∂(volume : Measure (rteRealVector n)).prod ν) =
      ν Set.univ * ∫⁻ x : rteRealVector n, ‖f x‖ₑ ^ r ∂volume := by
  let F : rteRealVector n × ℝ → ENNReal := fun xs ↦ ‖f xs.1‖ₑ ^ r
  have hF : Measurable F := by
    exact ENNReal.continuous_rpow_const.measurable.comp (hf.enorm.comp measurable_fst)
  calc
    (∫⁻ xs : rteRealVector n × ℝ,
      ‖f (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ r ∂(volume : Measure (rteRealVector n)).prod ν) =
        ∫⁻ xs : rteRealVector n × ℝ,
          F (xs.1 + xs.2 • coordinateAxis i, xs.2)
            ∂(volume : Measure (rteRealVector n)).prod ν := by
            rfl
    _ = ∫⁻ xs : rteRealVector n × ℝ, F xs ∂(volume : Measure (rteRealVector n)).prod ν :=
      (aux_axis_shear_measurePreserving (ν := ν) i).lintegral_comp hF
    _ = ν Set.univ * ∫⁻ x : rteRealVector n, ‖f x‖ₑ ^ r ∂volume := by
      change (∫⁻ xs : rteRealVector n × ℝ,
        ‖f xs.1‖ₑ ^ r ∂(volume : Measure (rteRealVector n)).prod ν) = _
      have hprod := lintegral_prod_mul
        (μ := (volume : Measure (rteRealVector n))) (ν := ν)
        (f := fun x : rteRealVector n ↦ ‖f x‖ₑ ^ r) (g := fun _ : ℝ ↦ (1 : ENNReal))
        (ENNReal.continuous_rpow_const.measurable.comp hf.enorm).aemeasurable aemeasurable_const
      simpa [mul_comm] using hprod
theorem aux_enorm_finprod {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    ‖∏ i, a i‖ₑ = ∏ i, ‖a i‖ₑ := by
  rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    exact ofReal_norm (a i)
  · intro i _
    exact norm_nonneg _
theorem aux_eLpNorm_sq_eq_lintegral_rpow
    {X E : Type*} [MeasurableSpace X] [TopologicalSpace E] [ENorm E]
    (μ : Measure X) (F : X → E) (p : ENNReal)
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLpNorm F p μ ^ 2 =
      (∫⁻ x, ‖F x‖ₑ ^ p.toReal ∂μ) ^ (2 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
  rw [← ENNReal.rpow_natCast]
  rw [← ENNReal.rpow_mul]
  have hexp : (1 / p.toReal) * (↑(2 : ℕ) : ℝ) = 2 / p.toReal := by ring
  rw [hexp]
theorem aux_prod_rpow_eq_rpow_sum_of_nonneg
    {ι : Type*} (s : Finset ι) (B : ENNReal) (q : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) :
    ∏ i ∈ s, B ^ q i = B ^ (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ih (fun i hi ↦ hq i (Finset.mem_insert_of_mem hi))]
    exact (ENNReal.rpow_add_of_nonneg (q a) (∑ i ∈ s, q i)
      (hq a (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg fun i hi ↦ hq i (Finset.mem_insert_of_mem hi))).symm
theorem aux_prod_mul_rpow_eq_mul_prod_rpow
    {ι : Type*} (s : Finset ι) (B : ENNReal) (I : ι → ENNReal)
    (q : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hqsum : ∑ i ∈ s, q i = 1) :
    ∏ i ∈ s, (B * I i) ^ q i = B * ∏ i ∈ s, I i ^ q i := by
  calc
    ∏ i ∈ s, (B * I i) ^ q i = ∏ i ∈ s, (B ^ q i * I i ^ q i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [ENNReal.mul_rpow_of_nonneg _ _ (hq i hi)]
    _ = (∏ i ∈ s, B ^ q i) * ∏ i ∈ s, I i ^ q i := Finset.prod_mul_distrib
    _ = B * ∏ i ∈ s, I i ^ q i := by
      rw [aux_prod_rpow_eq_rpow_sum_of_nonneg s B q hq, hqsum, ENNReal.rpow_one]
theorem aux_joint_translated_product_lintegral_sq_le
    {n : ℕ} (p : Fin n → ENNReal)
    (hp0 : ∀ i, p i ≠ 0) (hptop : ∀ i, p i ≠ ∞)
    (hqsum : ∑ i, 2 / (p i).toReal = 1)
    (f : ∀ i, Lp ℂ (p i) (volume : Measure (rteRealVector n)))
    {ν : Measure ℝ} [SFinite ν] [IsFiniteMeasure ν] :
    (∫⁻ xs : rteRealVector n × ℝ,
      ‖∏ i, f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (2 : ℕ)
        ∂(volume : Measure (rteRealVector n)).prod ν) ≤
      ν Set.univ * ∏ i, eLpNorm (f i : rteRealVector n → ℂ) (p i) volume ^ 2 := by
  classical
  let q : Fin n → ℝ := fun i ↦ 2 / (p i).toReal
  have hq_nonneg : ∀ i, 0 ≤ q i := by
    intro i
    dsimp [q]
    positivity
  have hfactor_meas (i : Fin n) : Measurable (fun xs : rteRealVector n × ℝ ↦
      ‖f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (p i).toReal) := by
    exact ENNReal.continuous_rpow_const.measurable.comp
      ((Lp.stronglyMeasurable (f i)).measurable.enorm.comp
        (measurable_fst.add (measurable_snd.smul measurable_const)))
  have hfactor_lintegral (i : Fin n) :
      (∫⁻ xs : rteRealVector n × ℝ,
        ‖f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (p i).toReal
          ∂(volume : Measure (rteRealVector n)).prod ν) =
        ν Set.univ * ∫⁻ x : rteRealVector n, ‖f i x‖ₑ ^ (p i).toReal ∂volume :=
    aux_shear_factor_lintegral (f i) (Lp.stronglyMeasurable (f i)).measurable i (p i).toReal
  have hholder :
      (∫⁻ xs : rteRealVector n × ℝ,
        ∏ i, (‖f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (p i).toReal) ^ q i
          ∂(volume : Measure (rteRealVector n)).prod ν) ≤
        ∏ i, (∫⁻ xs : rteRealVector n × ℝ,
          ‖f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (p i).toReal
            ∂(volume : Measure (rteRealVector n)).prod ν) ^ q i := by
    apply ENNReal.lintegral_prod_norm_pow_le Finset.univ
    · intro i _
      exact (hfactor_meas i).aemeasurable
    · simpa only [q] using hqsum
    · intro i _
      exact hq_nonneg i
  have hpoint (xs : rteRealVector n × ℝ) :
      ‖∏ i, f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (2 : ℕ) =
        ∏ i, (‖f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (p i).toReal) ^ q i := by
    calc
      ‖∏ i, f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (2 : ℕ) =
          (∏ i, ‖f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ) ^ (2 : ℝ) := by
        rw [aux_enorm_finprod]
        norm_num [ENNReal.rpow_natCast]
      _ = ∏ i, ‖f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (2 : ℝ) := by
        simpa only using (ENNReal.prod_rpow_of_nonneg (s := Finset.univ)
          (f := fun i ↦ ‖f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ)
          (show (0 : ℝ) ≤ 2 by norm_num)).symm
      _ = ∏ i, (‖f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (p i).toReal) ^ q i := by
        apply Finset.prod_congr rfl
        intro i _
        symm
        rw [← ENNReal.rpow_mul]
        congr 1
        dsimp [q]
        field_simp [ne_of_gt (ENNReal.toReal_pos (hp0 i) (hptop i))]
  calc
    (∫⁻ xs : rteRealVector n × ℝ,
      ‖∏ i, f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (2 : ℕ)
        ∂(volume : Measure (rteRealVector n)).prod ν) =
        ∫⁻ xs : rteRealVector n × ℝ,
          ∏ i, (‖f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (p i).toReal) ^ q i
            ∂(volume : Measure (rteRealVector n)).prod ν := by
      apply lintegral_congr
      intro xs
      exact hpoint xs
    _ ≤ ∏ i, (∫⁻ xs : rteRealVector n × ℝ,
          ‖f i (xs.1 + xs.2 • coordinateAxis i)‖ₑ ^ (p i).toReal
            ∂(volume : Measure (rteRealVector n)).prod ν) ^ q i := hholder
    _ = ∏ i, (ν Set.univ * ∫⁻ x : rteRealVector n,
          ‖f i x‖ₑ ^ (p i).toReal ∂volume) ^ q i := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hfactor_lintegral i]
    _ = ν Set.univ * ∏ i,
        (∫⁻ x : rteRealVector n, ‖f i x‖ₑ ^ (p i).toReal ∂volume) ^ q i := by
      rw [aux_prod_mul_rpow_eq_mul_prod_rpow Finset.univ (ν Set.univ)
        (fun i ↦ ∫⁻ x : rteRealVector n, ‖f i x‖ₑ ^ (p i).toReal ∂volume) q
        (fun i _ ↦ hq_nonneg i) (by simpa only [q] using hqsum)]
    _ = ν Set.univ * ∏ i, eLpNorm (f i : rteRealVector n → ℂ) (p i) volume ^ 2 := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      symm
      exact aux_eLpNorm_sq_eq_lintegral_rpow volume (f i) (p i) (hp0 i) (hptop i)
theorem aux_eLpNorm_two_sq_nat {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ENorm E] (μ : Measure α) (f : α → E) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  rw [show (2 : ENNReal).toReal = 2 by norm_num]
  rw [← ENNReal.rpow_natCast]
  rw [← ENNReal.rpow_mul]
  norm_num
theorem aux_joint_translated_product_integral_sq_le
    {n : ℕ} (p : Fin n → ENNReal)
    (hp0 : ∀ i, p i ≠ 0) (hptop : ∀ i, p i ≠ ∞)
    (hqsum : ∑ i, 2 / (p i).toReal = 1)
    (f : ∀ i, Lp ℂ (p i) (volume : Measure (rteRealVector n)))
    {ν : Measure ℝ} [SFinite ν] [IsFiniteMeasure ν]
    (hP : MemLp (fun xs : rteRealVector n × ℝ ↦
      ∏ i, f i (xs.1 + xs.2 • coordinateAxis i)) 2
        ((volume : Measure (rteRealVector n)).prod ν)) :
    (∫ xs : rteRealVector n × ℝ,
      ‖∏ i, f i (xs.1 + xs.2 • coordinateAxis i)‖ ^ 2
        ∂(volume : Measure (rteRealVector n)).prod ν) ≤
      ν.real Set.univ * ∏ i, ‖f i‖ ^ 2 := by
  let P : rteRealVector n × ℝ → ℂ := fun xs ↦
    ∏ i, f i (xs.1 + xs.2 • coordinateAxis i)
  have hlin := aux_joint_translated_product_lintegral_sq_le p hp0 hptop hqsum f (ν := ν)
  have hleft_top : (∫⁻ xs : rteRealVector n × ℝ, ‖P xs‖ₑ ^ (2 : ℕ)
      ∂(volume : Measure (rteRealVector n)).prod ν) ≠ ∞ := by
    rw [← aux_eLpNorm_two_sq_nat ((volume : Measure (rteRealVector n)).prod ν) P]
    exact ENNReal.pow_ne_top hP.eLpNorm_ne_top
  have hright_top : ν Set.univ * ∏ i,
      eLpNorm (f i : rteRealVector n → ℂ) (p i) volume ^ 2 ≠ ∞ := by
    apply ENNReal.mul_ne_top (measure_ne_top ν Set.univ)
    apply ENNReal.prod_ne_top
    intro i _
    exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top (f i))
  have hreal := (ENNReal.toReal_le_toReal hleft_top hright_top).mpr (by
    simpa only [P] using hlin)
  have hleft :
      (∫ xs : rteRealVector n × ℝ, ‖P xs‖ ^ 2
        ∂(volume : Measure (rteRealVector n)).prod ν) =
        (∫⁻ xs : rteRealVector n × ℝ, ‖P xs‖ₑ ^ (2 : ℕ)
          ∂(volume : Measure (rteRealVector n)).prod ν).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae]
    · congr 1
      apply lintegral_congr
      intro xs
      rw [ENNReal.ofReal_pow (norm_nonneg _) 2]
      rw [ofReal_norm]
    · exact Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
    · exact (hP.aestronglyMeasurable.norm.pow 2)
  rw [hleft]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_pow,
    Lp.norm_def, Measure.real] using hreal
theorem aux_real_holder_sum_of_ennreal_reciprocal_sum
    {n : ℕ} (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (_hp_top : ∀ i, p i ≠ ∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹) :
    ∑ i, 2 / (p i).toReal = 1 := by
  have hp0 (i : Fin n) : p i ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have hinv_top (i : Fin n) : (p i)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (hp0 i)
  have hreal : ∑ i, ((p i)⁻¹).toReal = 1 / 2 := by
    have h := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_sum (fun i _ ↦ hinv_top i)] at h
    simpa using h
  calc
    ∑ i, 2 / (p i).toReal = 2 * ∑ i, ((p i)⁻¹).toReal := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.toReal_inv]
      ring
    _ = 1 := by rw [hreal]; norm_num
theorem aux_scaleKernel_unitInterval_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (scaleKernel t unitIntervalKernel) volume := by
  have hunit : Integrable unitIntervalKernel volume := by
    unfold unitIntervalKernel
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  let m : ℝ → ℝ := fun x => t⁻¹ * x
  have hcomp : Integrable (unitIntervalKernel ∘ m) volume := by
    change Integrable (fun x => unitIntervalKernel (t⁻¹ * x)) volume
    exact hunit.comp_mul_left' (inv_ne_zero ht.ne')
  change Integrable (fun x => t⁻¹ * unitIntervalKernel (t⁻¹ * x)) volume
  simpa [m] using hcomp.const_mul t⁻¹
theorem aux_scaleKernel_unitInterval_nonneg {t : ℝ} (ht : 0 < t) :
    ∀ s : ℝ, 0 ≤ scaleKernel t unitIntervalKernel s := by
  intro s
  unfold scaleKernel unitIntervalKernel
  by_cases hs : t⁻¹ * s ∈ Icc (0 : ℝ) 1
  · simp [hs, inv_nonneg.mpr ht.le]
  · simp [hs]
theorem aux_complexTwistedAverage_memLp_of_nonneg
    {n : ℕ} (p : Fin n → ℝ≥0∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (h : ℝ → ℝ) (hh : Integrable h volume) (h_nonneg : ∀ s, 0 ≤ h s)
    (f : Fin n → rteRealVector n → ℂ) (hf : ∀ i, MemLp (f i) (p i) volume) :
    MemLp (complexTwistedAverage h f) 2 volume := by
  let ν : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (h s)
  let : IsFiniteMeasure ν := by
    dsimp [ν]
    exact isFiniteMeasure_withDensity_ofReal hh.hasFiniteIntegral
  let P : rteRealVector n × ℝ → ℂ := fun xs => ∏ i,
    f i (xs.1 + xs.2 • coordinateAxis i)
  have hP : MemLp P 2 ((volume : Measure (rteRealVector n)).prod ν) := by
    exact aux_compact_translated_product_memLp p hsum f hf
  have hA : MemLp (fun x : rteRealVector n => ∫ s : ℝ, P (x, s) ∂ν) 2 volume :=
    aux_kernel_integral_memLp P hP
  have hdensity_meas : AEMeasurable (fun s => ENNReal.ofReal (h s)) volume :=
    (hh.aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have hdensity_top : ∀ᵐ s : ℝ ∂volume, ENNReal.ofReal (h s) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hraw : complexTwistedAverage h f =
      (fun x : rteRealVector n => ∫ s : ℝ, P (x, s) ∂ν) := by
    funext x
    change (∫ s : ℝ, (h s : ℂ) * ∏ i,
      f i (x + s • coordinateAxis i)) = ∫ s : ℝ, P (x, s) ∂ν
    rw [integral_withDensity_eq_integral_toReal_smul₀ hdensity_meas hdensity_top]
    apply integral_congr_ae
    filter_upwards [] with s
    dsimp [P]
    rw [ENNReal.toReal_ofReal (h_nonneg s)]
  rw [hraw]
  exact hA
theorem aux_complexTwistedAverage_eq_weighted
    {n : ℕ} (h : ℝ → ℝ) (hh : Integrable h volume)
    (h_nonneg : ∀ s, 0 ≤ h s) (f : Fin n → rteRealVector n → ℂ) :
    complexTwistedAverage h f =
      (fun x : rteRealVector n => ∫ s : ℝ,
        ∏ i, f i (x + s • coordinateAxis i) ∂
          (volume.withDensity fun s => ENNReal.ofReal (h s))) := by
  have hdensity_meas : AEMeasurable (fun s => ENNReal.ofReal (h s)) volume :=
    (hh.aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have hdensity_top : ∀ᵐ s : ℝ ∂volume, ENNReal.ofReal (h s) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  funext x
  change (∫ s : ℝ, (h s : ℂ) * ∏ i, f i (x + s • coordinateAxis i)) = ∫ s : ℝ,
      ∏ i, f i (x + s • coordinateAxis i) ∂
        (volume.withDensity fun s => ENNReal.ofReal (h s))
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdensity_meas hdensity_top]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [ENNReal.toReal_ofReal (h_nonneg s)]
  change (h s : ℂ) * ∏ i, f i (x + s • coordinateAxis i) =
    (h s : ℂ) * ∏ i, f i (x + s • coordinateAxis i)
  rfl
theorem aux_complexTwistedAverage_congr_ae
    {n : ℕ} (h : ℝ → ℝ) (hh : Integrable h volume)
    (h_nonneg : ∀ s, 0 ≤ h s)
    (f g : Fin n → rteRealVector n → ℂ)
    (hfg : ∀ i, f i =ᵐ[volume] g i) :
    complexTwistedAverage h f =ᵐ[volume] complexTwistedAverage h g := by
  let ν : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (h s)
  have hfactor (i : Fin n) :
      (fun xs : rteRealVector n × ℝ => f i (xs.1 + xs.2 • coordinateAxis i)) =ᵐ[
        (volume : Measure (rteRealVector n)).prod ν]
      (fun xs : rteRealVector n × ℝ => g i (xs.1 + xs.2 • coordinateAxis i)) := by
    have hfst :
        (fun xs : rteRealVector n × ℝ => f i xs.1) =ᵐ[
          (volume : Measure (rteRealVector n)).prod ν]
        (fun xs : rteRealVector n × ℝ => g i xs.1) := by
      exact Measure.quasiMeasurePreserving_fst.ae_eq_comp (hfg i)
    have hshear :=
      (aux_axis_shear_measurePreserving (ν := ν) i).quasiMeasurePreserving.ae_eq_comp hfst
    simpa only [Function.comp_def] using hshear
  have hprod :
      (fun xs : rteRealVector n × ℝ => ∏ i, f i (xs.1 + xs.2 • coordinateAxis i)) =ᵐ[
        (volume : Measure (rteRealVector n)).prod ν]
      (fun xs : rteRealVector n × ℝ => ∏ i, g i (xs.1 + xs.2 • coordinateAxis i)) := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      filter_upwards [hfactor i, ih] with xs hxi hxs
      simp only [Finset.prod_insert his, hxi, hxs]
  rw [aux_complexTwistedAverage_eq_weighted h hh h_nonneg f,
    aux_complexTwistedAverage_eq_weighted h hh h_nonneg g]
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hx
  exact integral_congr_ae hx
theorem aux_prod_update_add {n : ℕ} (f : Fin n → ℂ) (i : Fin n) (a b : ℂ) :
    (∏ j, Function.update f i (a + b) j) =
      (∏ j, Function.update f i a j) + ∏ j, Function.update f i b j := by
  classical
  have hprod (c : ℂ) :
      (∏ j, Function.update f i c j) = (∏ j ∈ Finset.univ.erase i, f j) * c := by
    rw [← Finset.prod_erase_mul Finset.univ (Function.update f i c) (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [Function.update_apply]
      simp only [Finset.mem_erase] at hj
      simp [hj.1]
    · simp
  rw [hprod, hprod, hprod, mul_add]
theorem aux_prod_update_smul {n : ℕ} (f : Fin n → ℂ) (i : Fin n) (c a : ℂ) :
    (∏ j, Function.update f i (c • a) j) =
      c • ∏ j, Function.update f i a j := by
  classical
  have hprod (d : ℂ) :
      (∏ j, Function.update f i d j) = (∏ j ∈ Finset.univ.erase i, f j) * d := by
    rw [← Finset.prod_erase_mul Finset.univ (Function.update f i d) (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [Function.update_apply]
      simp only [Finset.mem_erase] at hj
      simp [hj.1]
    · simp
  rw [hprod, hprod]
  change _ = c * _
  ring
theorem aux_joint_prod_update_add {n : ℕ}
    (f : Fin n → rteRealVector n → ℂ) (i : Fin n)
    (a b : rteRealVector n → ℂ) (x : rteRealVector n) (s : ℝ) :
    (∏ j, Function.update f i (a + b) j (x + s • coordinateAxis j)) =
      (∏ j, Function.update f i a j (x + s • coordinateAxis j)) +
        ∏ j, Function.update f i b j (x + s • coordinateAxis j) := by
  classical
  let g : Fin n → ℂ := fun j => f j (x + s • coordinateAxis j)
  have hupdate (u : rteRealVector n → ℂ) :
      (∏ j, Function.update f i u j (x + s • coordinateAxis j)) =
        ∏ j, Function.update g i (u (x + s • coordinateAxis i)) j := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hji : j = i
    · subst j
      simp [g]
    · simp [hji, g]
  rw [hupdate (a + b), hupdate a, hupdate b]
  simpa only [Pi.add_apply] using
    (aux_prod_update_add g i
      (a (x + s • coordinateAxis i)) (b (x + s • coordinateAxis i)))
theorem aux_joint_prod_update_smul {n : ℕ}
    (f : Fin n → rteRealVector n → ℂ) (i : Fin n)
    (c : ℂ) (a : rteRealVector n → ℂ) (x : rteRealVector n) (s : ℝ) :
    (∏ j, Function.update f i (c • a) j (x + s • coordinateAxis j)) =
      c • ∏ j, Function.update f i a j (x + s • coordinateAxis j) := by
  classical
  let g : Fin n → ℂ := fun j => f j (x + s • coordinateAxis j)
  have hupdate (u : rteRealVector n → ℂ) :
      (∏ j, Function.update f i u j (x + s • coordinateAxis j)) =
        ∏ j, Function.update g i (u (x + s • coordinateAxis i)) j := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hji : j = i
    · subst j
      simp [g]
    · simp [hji, g]
  rw [hupdate (c • a), hupdate a]
  simpa only [Pi.smul_apply] using
    (aux_prod_update_smul g i c (a (x + s • coordinateAxis i)))
theorem aux_memLp_two_fiber_ae
    {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure S} [SFinite μ] [SFinite ν] [IsFiniteMeasure ν]
    (K : X × S → ℂ) (hK : MemLp K 2 (μ.prod ν)) :
    ∀ᵐ x : X ∂μ, MemLp (fun s : S => K (x, s)) 2 ν := by
  have hKsq : Integrable (fun z : X × S => ‖K z‖ ^ (2 : ℝ)) (μ.prod ν) := by
    rw [← memLp_one_iff_integrable]
    simpa using hK.norm_rpow (by norm_num) (by norm_num)
  filter_upwards [hK.aestronglyMeasurable.prodMk_left, hKsq.prod_right_ae] with x hxmeas hxsq
  exact (memLp_two_iff_integrable_sq_norm hxmeas).mpr (by
    simpa only [Real.rpow_two] using hxsq)
theorem aux_complexTwistedAverage_update_add_ae
    {n : ℕ} (p : Fin n → ℝ≥0∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (h : ℝ → ℝ) (hh : Integrable h volume) (h_nonneg : ∀ s, 0 ≤ h s)
    (f : Fin n → rteRealVector n → ℂ) (i : Fin n)
    (a b : rteRealVector n → ℂ)
    (hf : ∀ j, MemLp (f j) (p j) volume)
    (ha : MemLp a (p i) volume) (hb : MemLp b (p i) volume) :
    complexTwistedAverage h (Function.update f i (a + b)) =ᵐ[volume]
      complexTwistedAverage h (Function.update f i a) +
        complexTwistedAverage h (Function.update f i b) := by
  let ν : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (h s)
  let : IsFiniteMeasure ν := by
    dsimp [ν]
    exact isFiniteMeasure_withDensity_ofReal hh.hasFiniteIntegral
  have hupdate (u : rteRealVector n → ℂ) (hu : MemLp u (p i) volume) (j : Fin n) :
      MemLp (Function.update f i u j) (p j) volume := by
    by_cases hji : j = i
    · subst j
      simpa using hu
    · simpa [Function.update_apply, hji] using hf j
  let Psum : rteRealVector n × ℝ → ℂ := fun xs => ∏ j,
    Function.update f i (a + b) j (xs.1 + xs.2 • coordinateAxis j)
  let Pa : rteRealVector n × ℝ → ℂ := fun xs => ∏ j,
    Function.update f i a j (xs.1 + xs.2 • coordinateAxis j)
  let Pb : rteRealVector n × ℝ → ℂ := fun xs => ∏ j,
    Function.update f i b j (xs.1 + xs.2 • coordinateAxis j)
  have hPsum : MemLp Psum 2 ((volume : Measure (rteRealVector n)).prod ν) := by
    exact aux_compact_translated_product_memLp p hsum (Function.update f i (a + b))
      (hupdate (a + b) (ha.add hb))
  have hPa : MemLp Pa 2 ((volume : Measure (rteRealVector n)).prod ν) := by
    exact aux_compact_translated_product_memLp p hsum (Function.update f i a)
      (hupdate a ha)
  have hPb : MemLp Pb 2 ((volume : Measure (rteRealVector n)).prod ν) := by
    exact aux_compact_translated_product_memLp p hsum (Function.update f i b)
      (hupdate b hb)
  rw [aux_complexTwistedAverage_eq_weighted h hh h_nonneg,
    aux_complexTwistedAverage_eq_weighted h hh h_nonneg,
    aux_complexTwistedAverage_eq_weighted h hh h_nonneg]
  change (fun x : rteRealVector n => ∫ s : ℝ, Psum (x, s) ∂ν) =ᵐ[volume]
    (fun x : rteRealVector n => ∫ s : ℝ, Pa (x, s) ∂ν) +
      fun x : rteRealVector n => ∫ s : ℝ, Pb (x, s) ∂ν
  filter_upwards [aux_memLp_two_fiber_ae Psum hPsum,
    aux_memLp_two_fiber_ae Pa hPa, aux_memLp_two_fiber_ae Pb hPb] with x hxsum hxa hxb
  rw [Pi.add_apply]
  have hpoint : (fun s : ℝ => Psum (x, s)) =
      (fun s : ℝ => Pa (x, s) + Pb (x, s)) := by
    funext s
    exact aux_joint_prod_update_add f i a b x s
  rw [hpoint, MeasureTheory.integral_add (hxa.integrable (by norm_num))
    (hxb.integrable (by norm_num))]
theorem aux_complexTwistedAverage_update_smul_ae
    {n : ℕ} (p : Fin n → ℝ≥0∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (h : ℝ → ℝ) (hh : Integrable h volume) (h_nonneg : ∀ s, 0 ≤ h s)
    (f : Fin n → rteRealVector n → ℂ) (i : Fin n)
    (c : ℂ) (a : rteRealVector n → ℂ)
    (hf : ∀ j, MemLp (f j) (p j) volume)
    (ha : MemLp a (p i) volume) :
    complexTwistedAverage h (Function.update f i (c • a)) =ᵐ[volume]
      c • complexTwistedAverage h (Function.update f i a) := by
  let ν : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (h s)
  let : IsFiniteMeasure ν := by
    dsimp [ν]
    exact isFiniteMeasure_withDensity_ofReal hh.hasFiniteIntegral
  have hupdate (u : rteRealVector n → ℂ) (hu : MemLp u (p i) volume) (j : Fin n) :
      MemLp (Function.update f i u j) (p j) volume := by
    by_cases hji : j = i
    · subst j
      simpa using hu
    · simpa [Function.update_apply, hji] using hf j
  let Pc : rteRealVector n × ℝ → ℂ := fun xs => ∏ j,
    Function.update f i (c • a) j (xs.1 + xs.2 • coordinateAxis j)
  let Pa : rteRealVector n × ℝ → ℂ := fun xs => ∏ j,
    Function.update f i a j (xs.1 + xs.2 • coordinateAxis j)
  have hPc : MemLp Pc 2 ((volume : Measure (rteRealVector n)).prod ν) := by
    exact aux_compact_translated_product_memLp p hsum (Function.update f i (c • a))
      (hupdate (c • a) (ha.const_smul c))
  have hPa : MemLp Pa 2 ((volume : Measure (rteRealVector n)).prod ν) := by
    exact aux_compact_translated_product_memLp p hsum (Function.update f i a)
      (hupdate a ha)
  rw [aux_complexTwistedAverage_eq_weighted h hh h_nonneg,
    aux_complexTwistedAverage_eq_weighted h hh h_nonneg]
  change (fun x : rteRealVector n => ∫ s : ℝ, Pc (x, s) ∂ν) =ᵐ[volume]
    c • fun x : rteRealVector n => ∫ s : ℝ, Pa (x, s) ∂ν
  filter_upwards [aux_memLp_two_fiber_ae Pc hPc,
    aux_memLp_two_fiber_ae Pa hPa] with x hxc hxa
  rw [Pi.smul_apply]
  have hpoint : (fun s : ℝ => Pc (x, s)) = c • (fun s : ℝ => Pa (x, s)) := by
    funext s
    exact aux_joint_prod_update_smul f i c a x s
  rw [hpoint]
  change (∫ s : ℝ, c • Pa (x, s) ∂ν) = c • ∫ s : ℝ, Pa (x, s) ∂ν
  rw [MeasureTheory.integral_smul]
theorem aux_complexTwistedAverage_lp_update_repr_ae
    {n : ℕ} (p : Fin n → ℝ≥0∞)
    (h : ℝ → ℝ) (hh : Integrable h volume) (h_nonneg : ∀ s, 0 ≤ h s)
    (m : ∀ i, Lp ℂ (p i) volume) (i : Fin n) (u : Lp ℂ (p i) volume) :
    complexTwistedAverage h (fun j x => Function.update m i u j x) =ᵐ[volume]
      complexTwistedAverage h
        (Function.update (fun j x => m j x) i (fun x => u x)) := by
  apply aux_complexTwistedAverage_congr_ae h hh h_nonneg
  intro j
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji]
theorem aux_complexTwistedAverage_lp_update_add_ae
    {n : ℕ} (p : Fin n → ℝ≥0∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (h : ℝ → ℝ) (hh : Integrable h volume) (h_nonneg : ∀ s, 0 ≤ h s)
    (m : ∀ i, Lp ℂ (p i) volume) (i : Fin n)
    (x y : Lp ℂ (p i) volume) :
    complexTwistedAverage h (fun j z => Function.update m i (x + y) j z) =ᵐ[volume]
      complexTwistedAverage h (fun j z => Function.update m i x j z) +
        complexTwistedAverage h (fun j z => Function.update m i y j z) := by
  let f : Fin n → rteRealVector n → ℂ := fun j z => m j z
  have hsumrepr := aux_complexTwistedAverage_lp_update_repr_ae p h hh h_nonneg m i (x + y)
  have hxrepr := aux_complexTwistedAverage_lp_update_repr_ae p h hh h_nonneg m i x
  have hyrepr := aux_complexTwistedAverage_lp_update_repr_ae p h hh h_nonneg m i y
  have hconvert : complexTwistedAverage h
      (Function.update f i (fun z => (x + y) z)) =ᵐ[volume]
      complexTwistedAverage h
        (Function.update f i ((fun z => x z) + fun z => y z)) := by
    apply aux_complexTwistedAverage_congr_ae h hh h_nonneg
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using Lp.coeFn_add x y
    · simp [hji]
  have hadd := aux_complexTwistedAverage_update_add_ae p hsum h hh h_nonneg f i
    (fun z => x z) (fun z => y z) (fun j => Lp.memLp (m j))
      (Lp.memLp x) (Lp.memLp y)
  exact hsumrepr.trans (hconvert.trans (hadd.trans (hxrepr.symm.add hyrepr.symm)))
theorem aux_complexTwistedAverage_lp_update_smul_ae
    {n : ℕ} (p : Fin n → ℝ≥0∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (h : ℝ → ℝ) (hh : Integrable h volume) (h_nonneg : ∀ s, 0 ≤ h s)
    (m : ∀ i, Lp ℂ (p i) volume) (i : Fin n)
    (c : ℂ) (x : Lp ℂ (p i) volume) :
    complexTwistedAverage h (fun j z => Function.update m i (c • x) j z) =ᵐ[volume]
      c • complexTwistedAverage h (fun j z => Function.update m i x j z) := by
  let f : Fin n → rteRealVector n → ℂ := fun j z => m j z
  have hcrepr := aux_complexTwistedAverage_lp_update_repr_ae p h hh h_nonneg m i (c • x)
  have hxrepr := aux_complexTwistedAverage_lp_update_repr_ae p h hh h_nonneg m i x
  have hconvert : complexTwistedAverage h
      (Function.update f i (fun z => (c • x) z)) =ᵐ[volume]
      complexTwistedAverage h
        (Function.update f i (c • fun z => x z)) := by
    apply aux_complexTwistedAverage_congr_ae h hh h_nonneg
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using Lp.coeFn_smul c x
    · simp [hji]
  have hsmul := aux_complexTwistedAverage_update_smul_ae p hsum h hh h_nonneg f i c
    (fun z => x z) (fun j => Lp.memLp (m j)) (Lp.memLp x)
  exact hcrepr.trans (hconvert.trans (hsmul.trans (hxrepr.symm.const_smul c)))
noncomputable def aux_rawAverageLpMultilinearMap
    {n : ℕ} (p : Fin n → ℝ≥0∞) [∀ i, Fact (1 ≤ p i)]
    (hsum : ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (h : ℝ → ℝ) (hh : Integrable h volume) (h_nonneg : ∀ s, 0 ≤ h s) :
    MultilinearMap ℂ (fun i => Lp ℂ (p i) (volume : Measure (rteRealVector n)))
      (Lp ℂ 2 (volume : Measure (rteRealVector n))) := by
  classical
  let R : (∀ i, Lp ℂ (p i) (volume : Measure (rteRealVector n))) →
      Lp ℂ 2 (volume : Measure (rteRealVector n)) := fun m =>
    (aux_complexTwistedAverage_memLp_of_nonneg p hsum h hh h_nonneg
      (fun i x => m i x) (fun i => Lp.memLp (m i))).toLp
      (complexTwistedAverage h (fun i x => m i x))
  refine MultilinearMap.mk' R ?_ ?_
  · intro m i x y
    have hsumMem : MemLp
        (complexTwistedAverage h (fun j z => Function.update m i (x + y) j z)) 2 volume :=
      aux_complexTwistedAverage_memLp_of_nonneg p hsum h hh h_nonneg _
        (fun j => by
          by_cases hji : j = i
          · subst j
            have hxy : MemLp (fun z => (x + y : Lp ℂ (p i) volume) z) (p i) volume :=
              ((Lp.memLp x).add (Lp.memLp y)).ae_eq (Lp.coeFn_add x y).symm
            simpa only [Function.update_self] using hxy
          · simpa [Function.update_apply, hji] using Lp.memLp (m j))
    have hxMem : MemLp
        (complexTwistedAverage h (fun j z => Function.update m i x j z)) 2 volume :=
      aux_complexTwistedAverage_memLp_of_nonneg p hsum h hh h_nonneg _
        (fun j => by
          by_cases hji : j = i
          · subst j
            simpa using Lp.memLp x
          · simpa [Function.update_apply, hji] using Lp.memLp (m j))
    have hyMem : MemLp
        (complexTwistedAverage h (fun j z => Function.update m i y j z)) 2 volume :=
      aux_complexTwistedAverage_memLp_of_nonneg p hsum h hh h_nonneg _
        (fun j => by
          by_cases hji : j = i
          · subst j
            simpa using Lp.memLp y
          · simpa [Function.update_apply, hji] using Lp.memLp (m j))
    have hraw := aux_complexTwistedAverage_lp_update_add_ae p hsum h hh h_nonneg m i x y
    dsimp [R]
    calc
      (hsumMem.toLp _) = (hxMem.add hyMem).toLp _ :=
        MemLp.toLp_congr hsumMem (hxMem.add hyMem) hraw
      _ = hxMem.toLp _ + hyMem.toLp _ := MemLp.toLp_add hxMem hyMem
  · intro m i c x
    have hcMem : MemLp
        (complexTwistedAverage h (fun j z => Function.update m i (c • x) j z)) 2 volume :=
      aux_complexTwistedAverage_memLp_of_nonneg p hsum h hh h_nonneg _
        (fun j => by
          by_cases hji : j = i
          · subst j
            have hcx : MemLp (fun z => (c • x : Lp ℂ (p i) volume) z) (p i) volume :=
              ((Lp.memLp x).const_smul c).ae_eq (Lp.coeFn_smul c x).symm
            simpa only [Function.update_self] using hcx
          · simpa [Function.update_apply, hji] using Lp.memLp (m j))
    have hxMem : MemLp
        (complexTwistedAverage h (fun j z => Function.update m i x j z)) 2 volume :=
      aux_complexTwistedAverage_memLp_of_nonneg p hsum h hh h_nonneg _
        (fun j => by
          by_cases hji : j = i
          · subst j
            simpa using Lp.memLp x
          · simpa [Function.update_apply, hji] using Lp.memLp (m j))
    have hraw := aux_complexTwistedAverage_lp_update_smul_ae p hsum h hh h_nonneg m i c x
    dsimp [R]
    calc
      hcMem.toLp _ = (hxMem.const_smul c).toLp _ :=
        MemLp.toLp_congr hcMem (hxMem.const_smul c) hraw
      _ = c • hxMem.toLp _ := MemLp.toLp_const_smul c hxMem
noncomputable def aux_rawAverageLpCMLM
    {n : ℕ} (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (h : ℝ → ℝ) (hh : Integrable h volume) (h_nonneg : ∀ s, 0 ≤ h s) :
    ContinuousMultilinearMap ℂ
      (fun i ↦ Lp ℂ (p i) (volume : Measure (rteRealVector n)))
      (Lp ℂ 2 (volume : Measure (rteRealVector n))) := by
  let ν : Measure ℝ := volume.withDensity fun s ↦ ENNReal.ofReal (h s)
  letI : IsFiniteMeasure ν := by
    dsimp [ν]
    exact isFiniteMeasure_withDensity_ofReal hh.hasFiniteIntegral
  refine MultilinearMap.mkContinuous
    (aux_rawAverageLpMultilinearMap p hsum h hh h_nonneg) (ν.real Set.univ) ?_
  intro m
  let P : rteRealVector n × ℝ → ℂ := fun xs ↦
    ∏ i, m i (xs.1 + xs.2 • coordinateAxis i)
  have hp0 : ∀ i, p i ≠ 0 := fun i ↦
    ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have hqsum : ∑ i, 2 / (p i).toReal = 1 :=
    aux_real_holder_sum_of_ennreal_reciprocal_sum p hp_top hsum
  have hP : MemLp P 2 ((volume : Measure (rteRealVector n)).prod ν) := by
    exact aux_compact_translated_product_memLp p hsum (fun i x ↦ m i x)
      (fun i ↦ Lp.memLp (m i))
  have hPbound :
      (∫ xs : rteRealVector n × ℝ, ‖P xs‖ ^ 2
        ∂(volume : Measure (rteRealVector n)).prod ν) ≤
        ν.real Set.univ * ∏ i, ‖m i‖ ^ 2 := by
    exact aux_joint_translated_product_integral_sq_le p hp0 hp_top hqsum m hP
  have hDnonneg : 0 ≤ ν.real Set.univ * ∏ i, ‖m i‖ := by positivity
  have hDsquare : ν.real Set.univ *
      (∫ xs : rteRealVector n × ℝ, ‖P xs‖ ^ 2
        ∂(volume : Measure (rteRealVector n)).prod ν) ≤
      (ν.real Set.univ * ∏ i, ‖m i‖) ^ 2 := by
    calc
      ν.real Set.univ *
          (∫ xs : rteRealVector n × ℝ, ‖P xs‖ ^ 2
            ∂(volume : Measure (rteRealVector n)).prod ν) ≤
          ν.real Set.univ * (ν.real Set.univ * ∏ i, ‖m i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hPbound (by positivity)
      _ = (ν.real Set.univ * ∏ i, ‖m i‖) ^ 2 := by
        rw [mul_pow, ← Finset.prod_pow]
        ring
  have hnorm := aux_kernel_toLp_norm_le_of_sq_integral_bound P hP
    (ν.real Set.univ * ∏ i, ‖m i‖) hDnonneg (by
      simpa only [Real.rpow_two] using hDsquare)
  have hraw : complexTwistedAverage h (fun i x ↦ m i x) =
      (fun x : rteRealVector n ↦ ∫ s : ℝ, P (x, s) ∂ν) := by
    simpa only [P, ν] using
      (aux_complexTwistedAverage_eq_weighted h hh h_nonneg (fun i x ↦ m i x))
  have hmem : MemLp (complexTwistedAverage h (fun i x ↦ m i x)) 2 volume :=
    aux_complexTwistedAverage_memLp_of_nonneg p hsum h hh h_nonneg _
      (fun i ↦ Lp.memLp (m i))
  change ‖hmem.toLp (complexTwistedAverage h (fun i x ↦ m i x))‖ ≤ _
  calc
    ‖hmem.toLp (complexTwistedAverage h (fun i x ↦ m i x))‖ =
        ‖(aux_kernel_integral_memLp P hP).toLp
          (fun x : rteRealVector n ↦ ∫ s : ℝ, P (x, s) ∂ν)‖ := by
      congr 1
      exact MemLp.toLp_congr hmem (aux_kernel_integral_memLp P hP)
        (Filter.Eventually.of_forall fun x ↦ congrFun hraw x)
    _ ≤ ν.real Set.univ * ∏ i, ‖m i‖ := hnorm
noncomputable def aux_packDifferenceCMLM
    {J : ℕ} {ι Y : Type*} {X : ι → Type*} [Fintype ι]
    [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    [∀ i, SeminormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (B : Fin (J + 1) → ContinuousMultilinearMap ℂ X (Lp ℂ 2 μ)) :
    ContinuousMultilinearMap ℂ X
      (Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod μ)) :=
  Auto.aux_packLpCMLM (fun j ↦ B j.succ - B j.castSucc)
noncomputable def aux_averageAtScaleLpCMLM
    {n J : ℕ} (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k) (k : Fin (J + 1)) :
    ContinuousMultilinearMap ℂ
      (fun i ↦ Lp ℂ (p i) (volume : Measure (rteRealVector n)))
      (Lp ℂ 2 (volume : Measure (rteRealVector n))) :=
  aux_rawAverageLpCMLM p hp_top hsum (scaleKernel (t k) unitIntervalKernel)
    (aux_scaleKernel_unitInterval_integrable (htpos k))
    (aux_scaleKernel_unitInterval_nonneg (htpos k))
noncomputable def aux_endpointLpCMLM
    {n J : ℕ} (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k) :
    ContinuousMultilinearMap ℂ
      (fun i ↦ Lp ℂ (p i) (volume : Measure (rteRealVector n)))
      (Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))) :=
  aux_packDifferenceCMLM
    (fun k ↦ aux_averageAtScaleLpCMLM p hp_top hsum t htpos k)
end RawStability
def aux_rv_complexComponentPhase {n : ℕ} (ε : Fin n → Fin 2) : ℂ :=
  ∏ i, if ε i = 0 then 1 else Complex.I
noncomputable def aux_rv_complexComponentSchwartz {n : ℕ}
    (ε : Fin n → Fin 2) (f : Fin n → SchwartzMap (rteRealVector n) ℂ) :
    Fin n → SchwartzMap (rteRealVector n) ℝ :=
  fun i ↦ if ε i = 0 then
    SchwartzMap.postcompCLM Complex.reCLM (f i)
  else SchwartzMap.postcompCLM Complex.imCLM (f i)
def ctSystem {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (S : aux_ErgodicSystem X μ n) : Auto.ErgodicSystem X μ n :=
  { transformation := S.transformation
    measurePreserving := S.measurePreserving
    commutes := S.commutes }
def aux_realVariableJumpBound {n : ℕ} (p : Fin n → ℝ≥0∞)
    (C : ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ (J : ℕ), 0 < J → ∀ (t : Fin (J + 1) → ℝ),
    StrictMono t → (∀ j, 0 < t j) →
      ∀ f : Fin n → rteRealVector n → ℝ,
        (∀ i, MemLp (f i) (p i) volume) →
          endpointEnergy J t unitIntervalKernel f ≤
            ENNReal.ofReal C * ENNReal.ofReal (g J) *
              ∏ i, eLpNorm (f i) (p i) volume ^ 2
def aux_realErgodicJumpBound {n : ℕ} (p : Fin n → ℝ≥0∞)
    (C : ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X)
    (S : aux_ErgodicSystem X μ n) (J : ℕ) (_hJ : 0 < J)
    (N : Fin (J + 1) → ℕ) (_hN : StrictMono N) (_hNpos : ∀ j, 0 < N j)
    (f : Fin n → X → ℝ), (∀ i, MemLp (f i) (p i) μ) →
      aux_realErgodicJumpEnergy S N f ≤
        ENNReal.ofReal C * ENNReal.ofReal (g J) *
          ∏ i, eLpNorm (f i) (p i) μ ^ 2
noncomputable def C_calderon_transference_external (n : ℕ)
    : ℝ :=
  Auto.calderonTransferenceConstant n
noncomputable def C_ergodic_jump_estimate_interpolation (n : ℕ)
    (_p : Fin n → ℝ≥0∞) : ℝ :=
  (2 : ℝ) ^ (2 * n) * C_calderon_transference_external n *
    C_interpolated_real_variable_estimate n
noncomputable def C_symmetric_ergodic_jump_estimate (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (8 * n + 672)
noncomputable def C_main_ergodic_theorem (n : ℕ) (r : ℝ) : ℝ :=
  if n = 2 then
    (2 : ℝ) ^ 344
  else
    (2 : ℝ) ^ (4 * n + 337) *
      ((r / (r - (2 : ℝ) ^ ((n : ℝ) - 1))) ^ r⁻¹)
end
end Auto


