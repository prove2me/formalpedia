-- Prove2me | Definitions.hex_e4.hex_50.Def_HeilGiraudinSampleLaw
-- name    : HeilGiraudinSampleLaw
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:37:58.925744+00:00
-- url     : https://prove2.me/theorems/e45074e9-4890-5e61-b91c-a48cea9c0072
-- title:
--   Heilbronn Giraudin module GiraudinSampleLaw
-- statement:
--   Module `GiraudinSampleLaw` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinSampleLaw.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_16.hex_65.Def_HeilGiraudinTripleCount
import Definitions.hex_fe.hex_c9.Def_HeilGiraudinProductMarginals
import Definitions.hex_95.hex_35.Def_HeilGiraudinMomentApplication
import Definitions.hex_98.hex_e0.Def_HeilGridBridge
import Definitions.hex_f4.hex_0e.Def_HeilGiraudinAlteration
import Definitions.hex_a6.hex_80.Def_HeilAreaSymmetry

/-! The actual §6.1 probability law: shared environments and independent labels, digits and lifts. -/
namespace Heilbronn.Giraudin

noncomputable section

open Matrix OAI.Problem355 OrbitSampling IntegerSampling ConditionalSamples LiftingProbability
open scoped BigOperators Matrix

attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 10000
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

abbrev Digits (r : ℕ) := Fin 1260 → Fin (giraudinRowWidth r)
abbrev SampleLabel (r : ℕ) [Fact r.Prime] := NonzeroGaloisField3 r × Digits r

private theorem uniform_sum_one (A : Type*) [Fintype A] [Nonempty A] :
    (∑ _ : A, 1 / (Fintype.card A : ℝ)) = 1 := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel hc

def latentWeight (r : ℕ) [Fact r.Prime] (_ : SampleLabel r) : ℝ :=
  1 / (Fintype.card (NonzeroGaloisField3 r) : ℝ) * (1 / (giraudinRowWidth r : ℝ)^1260)

lemma latentWeight_nonneg (r : ℕ) [Fact r.Prime] (d : SampleLabel r) : 0 ≤ latentWeight r d := by
  unfold latentWeight
  positivity

lemma latentWeight_sum (r : ℕ) [Fact r.Prime] : ∑ d, latentWeight r d = 1 := by
  have hM : 0 < giraudinRowWidth r := by
    have := (Fact.out : r.Prime).pos
    unfold giraudinRowWidth
    positivity
  let : Nonempty (Digits r) := ⟨fun _ => ⟨0, hM⟩⟩
  have hcard : (Fintype.card (Digits r) : ℝ) = (giraudinRowWidth r : ℝ)^1260 := by
    simp [Digits]
  simp only [latentWeight, Fintype.sum_prod_type, ← Finset.mul_sum]
  have hA := uniform_sum_one (NonzeroGaloisField3 r)
  have hD := uniform_sum_one (Digits r)
  have hD' : (∑ y : Digits r, 1 / (giraudinRowWidth r : ℝ)^1260) = 1 := by
    simpa only [hcard] using hD
  simp_rw [hD']
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (NonzeroGaloisField3 r) : ℝ) ≠ 0 := by positivity
  field_simp

/-- A single source column, obtained by evaluating any constant completion of its data. -/
def sourceColumn {r : ℕ} [Fact r.Prime] (b : ℕ) (d : SampleLabel r) :
    Fin 3 → ZMod (giraudinMainModulus r b) :=
  giraudinSampleResidues b (fun _ => d.1.val) (fun _ => d.2) 0

private theorem sourceDigits_local {r M : ℕ} [Fact r.Prime]
    (x y : Fin 3 → GaloisField r 3) (u v : Fin 3 → Fin 1260 → Fin M)
    (i j k : Fin 3) (t : ℕ) (hx : x j = y k) (hu : u j = v k) :
    giraudinSampleDigits x u i j t = giraudinSampleDigits y v i k t := by
  by_cases ht : t < 1260
  · have hh (s : Fin 3) : sourcePositionPolynomialMatrix r x s j =
        sourcePositionPolynomialMatrix r y s k := by
      simp [sourcePositionPolynomialMatrix, hx, row2OptionTerm]
    simp [giraudinSampleDigits, sourceThirdDigit, ht, positiveSourceDigits, hh, hu]
  · simp [giraudinSampleDigits, ht]

lemma sourceColumn_assemble {r : ℕ} [Fact r.Prime] (b : ℕ)
    (d : Fin 3 → SampleLabel r) :
    (fun j => sourceColumn b (d j)) =
      giraudinSampleResidues b (fun j => (d j).1) (fun j => (d j).2) := by
  funext j i
  unfold sourceColumn giraudinSampleResidues
  simp only [giraudinSampleIntegerMatrix]
  have hs : giraudinJoinFirst ((fun k => (d k).2) 0)
      (fun k => (fun l => (d l).2) k.succ) = fun k => (d k).2 :=
    giraudinJoinFirst_of_split (fun k => (d k).2)
  rw [hs]
  have hc : giraudinJoinFirst (d j).2 (fun _ => (d j).2) = fun _ => (d j).2 := by
    funext k t
    simp [giraudinJoinFirst]
  rw [hc]
  simp only [integerDigitEvaluationMatrix, Matrix.of_apply]
  congr 1

abbrev Environment {q h : ℕ} [Fact q.Prime] (aux : AuxiliarySampling.Law q (2 * h)) :=
  MainGroup h × aux.Outcome

def sharedSlabWeight {q h : ℕ} [Fact q.Prime] (aux : AuxiliarySampling.Law q (2 * h))
    (θ : Environment aux) : ℝ := (1 / (Nat.card (MainGroup h) : ℝ)) * aux.weight θ.2

lemma sharedSlabWeight_nonneg {q h : ℕ} [Fact q.Prime]
    (aux : AuxiliarySampling.Law q (2 * h)) (θ : Environment aux) : 0 ≤ sharedSlabWeight aux θ := by
  unfold sharedSlabWeight
  have := aux.weight_nonneg θ.2
  positivity

lemma sharedSlabWeight_sum {q h : ℕ} [Fact q.Prime] [NeZero h]
    (aux : AuxiliarySampling.Law q (2 * h)) : ∑ θ, sharedSlabWeight aux θ = 1 := by
  simp only [Fintype.sum_prod_type, sharedSlabWeight, ← Finset.mul_sum,
    Nat.card_eq_fintype_card, aux.weight_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hc : (Fintype.card (MainGroup h) : ℝ) ≠ 0 := by positivity
  field_simp

def sampleColumnMass {r b q L : ℕ} [Fact r.Prime] [Fact q.Prime]
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    (θ : Environment aux) (z : SampleBox (L * (giraudinMainModulus r b * q))) : ℝ :=
  mixtureWeight (latentWeight r) (fun d => columnLaw (giraudinMainModulus r b) q L _
    (θ.1 • sourceColumn b d) (aux.sets θ.2) aux.size) z

theorem sampleColumnMass_nonneg {r b q L : ℕ} [Fact r.Prime] [Fact q.Prime]
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    (θ : Environment aux) (z : SampleBox (L * (giraudinMainModulus r b * q))) :
    0 ≤ sampleColumnMass aux θ z :=
  mixtureWeight_nonneg _ _ (latentWeight_nonneg r) (fun _d => columnLaw_nonneg _ _ _ _ _ _ _) z

theorem sampleColumnMass_le {r b q L : ℕ} [Fact r.Prime] [Fact q.Prime]
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    (θ : Environment aux) (z : SampleBox (L * (giraudinMainModulus r b * q))) :
    sampleColumnMass aux θ z ≤ 1 / (L : ℝ) ^ 3 := by
  unfold sampleColumnMass
  apply OAI.Problem355.IntegerSamplingPairs.mixture_mass_le
    (latentWeight r) _ _ (latentWeight_nonneg r) (latentWeight_sum r)
  intro d x
  change LiftingProbability.conditionalColumnMass
    (residue (giraudinMainModulus r b)) (residue q)
    (θ.1 • sourceColumn b d) (aux.sets θ.2) aux.size L x ≤ _
  exact OAI.Problem355.IntegerSamplingPairs.conditionalColumnMass_le
    (residue (giraudinMainModulus r b)) (residue q)
    (θ.1 • sourceColumn b d) (aux.sets θ.2) aux.size L aux.size_pos x

theorem sampleColumn_pair_collision_bound {r b q L : ℕ}
    [Fact r.Prime] [Fact q.Prime] [NeZero (giraudinMainModulus r b)]
    (hL : 0 < L) (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    (θ : Environment aux) :
    (∑ z : Fin 2 → SampleBox (L * (giraudinMainModulus r b * q)),
      productWeight (sampleColumnMass aux θ) z *
        (if project (z 0) = project (z 1) then 1 else 0)) ≤
      8 * ((giraudinMainModulus r b * q : ℕ) : ℝ)^6 /
        ((L * (giraudinMainModulus r b * q) : ℕ) : ℝ)^3 := by
  apply OAI.Problem355.IntegerSamplingPairs.box_finTwo_collision_le
    (L * (giraudinMainModulus r b * q)) (giraudinMainModulus r b * q) L
    (Nat.mul_pos (NeZero.pos _) (Fact.out : q.Prime).pos) hL
    (by simp [Nat.mul_comm])
    (sampleColumnMass aux θ)
    (fun z => sampleColumnMass_nonneg aux θ z)
    (fun z => sampleColumnMass_le aux θ z)

theorem shared_pair_projection_collision_bound {r b q L : ℕ}
    [Fact r.Prime] [Fact q.Prime] [NeZero (giraudinMainModulus r b)]
    (hL : 0 < L) (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b)) :
    let h := giraudinMainModulus r b
    let N := L * (h * q)
    ∑ θ : Environment aux, sharedSlabWeight aux θ *
      ∑ z : Fin 2 → SampleBox N,
        productWeight (sampleColumnMass aux θ) z *
          (if project (z 0) = project (z 1) then 1 else 0) ≤
      8 * ((h * q : ℕ) : ℝ)^6 / (N : ℝ)^3 := by
  classical
  dsimp only
  let h := giraudinMainModulus r b
  let N := L * (h * q)
  apply OAI.Problem355.ConditionalSamples.shared_environment_average_le
    (ρ := sharedSlabWeight aux) (μ := sampleColumnMass aux)
    (F := fun z : Fin 2 → SampleBox N =>
      if project (z 0) = project (z 1) then 1 else 0)
    (B := 8 * ((h * q : ℕ) : ℝ)^6 / (N : ℝ)^3)
    (sharedSlabWeight_nonneg aux) (sharedSlabWeight_sum aux)
  intro θ
  simpa only [mul_ite, mul_one, mul_zero] using
    (sampleColumn_pair_collision_bound hL aux θ)

theorem sampleColumnMass_sum {r b q L : ℕ} [Fact r.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r b)] (hc : (giraudinMainModulus r b).Coprime q) (hL : 0 < L)
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b)) (θ : Environment aux) :
    ∑ z : SampleBox (L * (giraudinMainModulus r b * q)), sampleColumnMass aux θ z = 1 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  exact sum_mixtureWeight _ _ (latentWeight_sum r) (fun _ =>
    sum_columnLaw _ _ _ hc hL _ _ _ _ aux.size_pos (aux.sets_card θ.2))

/-- The full product sampling law on any finite index set is normalized. -/
theorem shared_sample_law_sum {r b q L : ℕ} [Fact r.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r b)]
    (hc : (giraudinMainModulus r b).Coprime q) (hL : 0 < L)
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    {I : Type*} [Fintype I] [DecidableEq I] :
    let h := giraudinMainModulus r b
    let N := L * (h * q)
    ∑ z : Environment aux × (I → SampleBox N),
      sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z = 1 := by
  classical
  dsimp only
  apply OAI.Problem355.ConditionalSamples.sum_sharedWeight
  · exact sharedSlabWeight_sum aux
  · intro θ
    exact sampleColumnMass_sum hc hL aux θ

theorem arbitrary_pair_collision_bound {r b q L : ℕ} [Fact r.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r b)] (hc : (giraudinMainModulus r b).Coprime q)
    (hL : 0 < L) (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    {I : Type*} [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j) :
    let h := giraudinMainModulus r b
    let N := L * (h * q)
    (∑ z : Environment aux × (I → SampleBox N),
      sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
        (if project (z.2 i) = project (z.2 j) then 1 else 0)) ≤
      8 * ((h * q : ℕ) : ℝ)^6 / (N : ℝ)^3 := by
  classical
  dsimp only
  let h := giraudinMainModulus r b
  let N := L * (h * q)
  have hμ : ∀ θ : Environment aux,
      ∑ z : SampleBox N, sampleColumnMass aux θ z = 1 :=
    fun θ => sampleColumnMass_sum hc hL aux θ
  have hmarg := OAI.Problem355.ConditionalSamples.shared_pair_marginal
    (sharedSlabWeight aux) (sampleColumnMass aux) hμ hij
    (fun _ x y => if project x = project y then 1 else 0)
  have hbridge :
      (∑ z : Environment aux × (Fin 2 → SampleBox N),
        sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
          (if project (z.2 0) = project (z.2 1) then 1 else 0)) =
      ∑ θ : Environment aux, sharedSlabWeight aux θ *
        ∑ z : Fin 2 → SampleBox N,
          productWeight (sampleColumnMass aux θ) z *
            (if project (z 0) = project (z 1) then 1 else 0) := by
    simp only [sharedWeight, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro θ _
    apply Finset.sum_congr rfl
    intro y _
    calc
      (∑ x : Fin 2 → SampleBox N,
          (sharedSlabWeight aux (θ, y) * productWeight (sampleColumnMass aux (θ, y)) x) *
          (if project (x 0) = project (x 1) then 1 else 0)) =
        ∑ x : Fin 2 → SampleBox N, sharedSlabWeight aux (θ, y) *
          (productWeight (sampleColumnMass aux (θ, y)) x *
            (if project (x 0) = project (x 1) then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = sharedSlabWeight aux (θ, y) *
          ∑ z : Fin 2 → SampleBox N, productWeight (sampleColumnMass aux (θ, y)) z *
            (if project (z 0) = project (z 1) then 1 else 0) := by
          rw [← Finset.mul_sum]
  calc
    _ = ∑ z : Environment aux × (Fin 2 → SampleBox N),
        sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
          (if project (z.2 0) = project (z.2 1) then 1 else 0) := hmarg
    _ = _ := hbridge
    _ ≤ 8 * ((h * q : ℕ) : ℝ)^6 / (N : ℝ)^3 :=
      shared_pair_projection_collision_bound hL aux

/-- The coordinate pair bounds imply the exact edge-marginal hypothesis of
finite alteration for every two-element subset. -/
theorem sample_law_collision_edge_bound {r b q L : ℕ}
    [Fact r.Prime] [Fact q.Prime] [NeZero (giraudinMainModulus r b)]
    (hc : (giraudinMainModulus r b).Coprime q) (hL : 0 < L)
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    {I : Type*} [Fintype I] [DecidableEq I] (S e : Finset I)
    (he : e ∈ S.powersetCard 2) :
    let h := giraudinMainModulus r b
    let N := L * (h * q)
    (∑ z : Environment aux × (I → SampleBox N),
      if e ∈ Heilbronn.Giraudin.Alteration.collisionEdges S
        (fun i => project (z.2 i)) then
        sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z else 0) ≤
      8 * ((h * q : ℕ) : ℝ)^6 / (N : ℝ)^3 := by
  classical
  dsimp only
  refine Heilbronn.Giraudin.Alteration.collision_edge_probability_le
    Finset.univ (sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux))
    S (fun z i => project (z.2 i)) e
    (8 * ((giraudinMainModulus r b * q : ℕ) : ℝ)^6 /
      (((L * (giraudinMainModulus r b * q) : ℕ) : ℝ)^3)) he ?_
  intro i hi j hj hij
  simpa only [mul_ite, mul_one, mul_zero] using
    (arbitrary_pair_collision_bound hc hL aux i j hij)

/-- Gluing separate digit and label draws into the three independent latent draws. -/
private def splitLabels (r : ℕ) [Fact r.Prime] : (Fin 3 → SampleLabel r) ≃
    (Fin 3 → NonzeroGaloisField3 r) × (Fin 3 → Digits r) where
  toFun d := (fun i => (d i).1, fun i => (d i).2)
  invFun z := fun i => (z.1 i, z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private def labelVectors (A : Type*) : (Fin 3 → A) ≃ A × A × A where
  toFun f := (f 0, f 1, f 2)
  invFun z := ![z.1, z.2.1, z.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv z := rfl

private theorem product_latentWeight {r : ℕ} [Fact r.Prime] (d : Fin 3 → SampleLabel r) :
    productWeight (latentWeight r) d = (1 / (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3) *
      (1 / (giraudinRowWidth r : ℝ)^3780) := by
  simp only [productWeight, Finset.prod_const, latentWeight, Finset.card_univ, Fintype.card_fin]
  rw [mul_pow, div_pow, div_pow, ← pow_mul]
  simp

private theorem actual_moment_via_latent {r b : ℕ} [Fact r.Prime] [Fact b.Prime]
    (hr : 5 ≤ r) (hlo : giraudinPrimeSearchBound r < b) (hhi : b ≤ 2 * giraudinPrimeSearchBound r) :
    (∑ d : Fin 3 → SampleLabel r,
      productWeight (latentWeight r) d *
        (if giraudinShortDetEvent b (fun i => (d i).1.val) (fun i => (d i).2) then
          sampleDivisorWeight (B₂ := b) (fun i => (d i).1.val) (fun i => (d i).2) else 0)) ≤ 33 / (r : ℝ)^3 := by
  simp_rw [product_latentWeight, mul_ite, mul_zero]
  have hlabel :
      (∑ d : Fin 3 → SampleLabel r,
        if giraudinShortDetEvent b (fun i => (d i).1.val) (fun i => (d i).2) then
          (1 / (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3) *
            (1 / (giraudinRowWidth r : ℝ)^3780) *
            sampleDivisorWeight (B₂ := b) (fun i => (d i).1.val) (fun i => (d i).2)
        else 0) =
      ∑ z : (Fin 3 → NonzeroGaloisField3 r) × (Fin 3 → Digits r),
        if giraudinShortDetEvent b (fun i => (z.1 i).val) z.2 then
          (1 / (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3) *
            (1 / (giraudinRowWidth r : ℝ)^3780) *
            sampleDivisorWeight (B₂ := b) (fun i => (z.1 i).val) z.2
        else 0 := by
    apply Fintype.sum_equiv (splitLabels r)
    intro d
    rfl
  rw [hlabel, Fintype.sum_prod_type]
  have hm := giraudin_actual_short_det_divisor_moment_le (q := b) hr hlo hhi
  have hs (z : Fin 3 → NonzeroGaloisField3 r) :
      (∑ u : Fin 3 → Digits r,
        if giraudinShortDetEvent b (fun i => (z i).val) u then
          (1 / (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3) *
            (1 / (giraudinRowWidth r : ℝ)^3780) *
            sampleDivisorWeight (B₂ := b) (fun i => (z i).val) u else 0) =
      (1 / (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3) *
        giraudinShortDetMoment (q := b) (M := giraudinRowWidth r) b (fun i => (z i).val) := by
    calc
      _ = ∑ u : Fin 3 → Digits r,
          (1 / (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3) *
            (if giraudinShortDetEvent b (fun i => (z i).val) u then
              (1 / (giraudinRowWidth r : ℝ)^3780) *
                sampleDivisorWeight (B₂ := b) (fun i => (z i).val) u else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        split_ifs <;> ring
      _ = (1 / (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3) *
          ∑ u : Fin 3 → Digits r,
            (if giraudinShortDetEvent b (fun i => (z i).val) u then
              (1 / (giraudinRowWidth r : ℝ)^3780) *
                sampleDivisorWeight (B₂ := b) (fun i => (z i).val) u else 0) := by
        rw [← Finset.mul_sum]

      _ = _ := by
        congr 1
  simp_rw [hs]
  rw [Fintype.sum_equiv (labelVectors (NonzeroGaloisField3 r)) _
    (fun z => (1 / (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3) *
      giraudinShortDetMoment (q := b) (M := giraudinRowWidth r) b
        ![(z.1 : GaloisField r 3), (z.2.1 : GaloisField r 3), (z.2.2 : GaloisField r 3)])]
  · simp only [Fintype.sum_prod_type]
    simpa [div_eq_mul_inv, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using hm
  · intro z
    have hv : (fun i => (z i : GaloisField r 3)) =
        ![((labelVectors (NonzeroGaloisField3 r) z).1 : GaloisField r 3),
          ((labelVectors (NonzeroGaloisField3 r) z).2.1 : GaloisField r 3),
          ((labelVectors (NonzeroGaloisField3 r) z).2.2 : GaloisField r 3)] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]

/-- Determinant failure under the mixture law on three samples. -/
def badLift {r b N : ℕ} (z : Fin 3 → SampleBox N) : Prop :=
  distinctProjection N z ∧ |(integralMatrix z).det| ≤ sampleCutoff r b

/-- If three sampled projective points are distinct, a small-area event forces
its integer determinant into the bad-lift window. -/
theorem small_area_implies_badLift {r b N : ℕ} (hN : 0 < N)
    (z : Fin 3 → SampleBox N)
    (hdistinct : distinctProjection N z)
    (harea : OAI.Problem355.triangleArea (project (z 0)) (project (z 1))
      (project (z 2)) < (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3)) :
    badLift (r := r) (b := b) z := by
  have hcut : 0 ≤ sampleCutoff r b := by
    unfold sampleCutoff
    exact Int.ediv_nonneg (by positivity) (by norm_num)
  refine ⟨hdistinct, ?_⟩
  by_contra hdet
  have hcut_lt : sampleCutoff r b < |(integralMatrix z).det| := by omega
  let u : Grid.Column := OAI.Problem355.IntegerSamplingPairs.boxColumn (z 0)
  let v : Grid.Column := OAI.Problem355.IntegerSamplingPairs.boxColumn (z 1)
  let w : Grid.Column := OAI.Problem355.IntegerSamplingPairs.boxColumn (z 2)
  have hu : OAI.Problem355.Homogeneous.InBox (N : ℝ) (Grid.castColumn u) := by
    change 0 ≤ (u 0 : ℝ) ∧ (u 0 : ℝ) < N ∧ 0 ≤ (u 1 : ℝ) ∧
      (u 1 : ℝ) < N ∧ N ≤ (u 2 : ℝ) ∧ (u 2 : ℝ) < 2 * N
    exact_mod_cast OAI.Problem355.IntegerSamplingPairs.boxColumn_inBox (z 0)
  have hv : OAI.Problem355.Homogeneous.InBox (N : ℝ) (Grid.castColumn v) := by
    change 0 ≤ (v 0 : ℝ) ∧ (v 0 : ℝ) < N ∧ 0 ≤ (v 1 : ℝ) ∧
      (v 1 : ℝ) < N ∧ N ≤ (v 2 : ℝ) ∧ (v 2 : ℝ) < 2 * N
    exact_mod_cast OAI.Problem355.IntegerSamplingPairs.boxColumn_inBox (z 1)
  have hw : OAI.Problem355.Homogeneous.InBox (N : ℝ) (Grid.castColumn w) := by
    change 0 ≤ (w 0 : ℝ) ∧ (w 0 : ℝ) < N ∧ 0 ≤ (w 1 : ℝ) ∧
      (w 1 : ℝ) < N ∧ N ≤ (w 2 : ℝ) ∧ (w 2 : ℝ) < 2 * N
    exact_mod_cast OAI.Problem355.IntegerSamplingPairs.boxColumn_inBox (z 2)
  have hmatrix : Grid.columns u v w = integralMatrix z := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have harea' := Grid.project_area_lower (show 0 < (N : ℤ) by exact_mod_cast hN)
    (show 0 ≤ sampleCutoff r b by exact_mod_cast hcut) hu hv hw
    (show sampleCutoff r b ≤ |(Grid.columns u v w).det| by rw [hmatrix]; exact le_of_lt hcut_lt)
  have hproject (i : Fin 3) : Grid.project
      (OAI.Problem355.IntegerSamplingPairs.boxColumn (z i)) = project (z i) :=
    OAI.Problem355.IntegerSamplingPairs.project_boxColumn (z i)
  rw [show Grid.project u = project (z 0) by exact hproject 0,
    show Grid.project v = project (z 1) by exact hproject 1,
    show Grid.project w = project (z 2) by exact hproject 2] at harea'
  simp only [Int.cast_natCast] at harea'
  nlinarith [harea, harea']

/-- Average the conditional estimate exactly over the shared law and the independent latent variables. -/
theorem triple_sample_bound {r b q L : ℕ} [Fact r.Prime] [Fact b.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r b)] (hr : 5 ≤ r) (hrb : r < b)
    (hlo : giraudinPrimeSearchBound r < b) (hhi : b ≤ 2 * giraudinPrimeSearchBound r)
    (hL : 0 < L) (hparam : giraudinMainModulus r b ^ 6 < q)
    (hwidth : 2 * sampleCutoff r b < (giraudinMainModulus r b : ℤ)) (hτq : sampleCutoff r b < (q : ℤ))
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b)) :
    let h := giraudinMainModulus r b
    let N := L * (h * q)
    (∑ z : Environment aux × (Fin 3 → SampleBox N),
      sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
        (if badLift (r := r) (b := b) z.2 then 1 else 0)) ≤
      (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
        (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) / ((N : ℝ)^3 * (r : ℝ)^3) := by
  classical
  dsimp only
  let h := giraudinMainModulus r b
  let N := L * (h * q)
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let F : (Fin 3 → SampleBox N) → ℝ := fun z => if badLift (r := r) (b := b) z then 1 else 0
  let ρ := sharedSlabWeight aux
  let p := latentWeight r
  let ν (θ : Environment aux) (d : SampleLabel r) :=
    columnLaw h q L (samplingShift N) (θ.1 • sourceColumn b d) (aux.sets θ.2) aux.size
  let C := (slabCountConstant / (21 / 64 : ℝ)^2) * (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) / (N : ℝ)^3
  have hC : 0 ≤ C := by
    dsimp [C]
    have := slabCountConstant_nonneg
    positivity
  have hM : 0 < giraudinRowWidth r := by
    have := (Fact.out : r.Prime).pos
    unfold giraudinRowWidth
    positivity
  have hexpand : ∀ θ, (∑ z, productWeight (sampleColumnMass aux θ) z * F z) =
      ∑ d, productWeight p d * ∑ z, (∏ i, ν θ (d i) (z i)) * F z :=
    fun θ => expectation_productWeight_mixture p (ν θ) F
  have havg (d : Fin 3 → SampleLabel r) :
      (∑ θ : Environment aux, ρ θ * ∑ z, (∏ i, ν θ (d i) (z i)) * F z) ≤
        C * (if giraudinShortDetEvent b (fun i => (d i).1.val) (fun i => (d i).2) then
          sampleDivisorWeight (B₂ := b) (fun i => (d i).1.val) (fun i => (d i).2) else 0) := by
    let x : Fin 3 → GaloisField r 3 := fun i => (d i).1.val
    let u : Fin 3 → Digits r := fun i => (d i).2
    let S := (distinctTriples N).filter (fun z => |(integralMatrix z).det| ≤ sampleCutoff r b)
    have hfilter (θ : Environment aux) : (∑ z, (∏ i, ν θ (d i) (z i)) * F z) =
        ∑ z ∈ S, ∏ i, ν θ (d i) (z i) := by
      rw [show S = Finset.univ.filter (badLift (r := r) (b := b)) from by
        ext z; simp [S, badLift, mem_distinctTriples]]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : badLift (r := r) (b := b) z <;> simp [F, hz]
    simp_rw [hfilter, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcond := conditional_sample_triple hrb hL hM hparam hwidth hτq
      x (d 0).1.property u aux
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun z _ => ?_))) hcond
    have hcols := sourceColumn_assemble b d
    have hν (θ : Environment aux) (i : Fin 3) : ν θ (d i) (z i) =
        columnLaw h q L _ ((θ.1 • giraudinSampleResidues b x u) i) (aux.sets θ.2) aux.size (z i) := by
      change columnLaw h q L _ ((θ.1 • (fun j => sourceColumn b (d j))) i) _ _ _ = _
      rw [hcols]
    simp_rw [hν]
    rw [Fintype.sum_prod_type]
    simp only [ρ, sharedSlabWeight, mul_assoc, ← Finset.mul_sum]
    rw [Finset.mul_sum]
    exact sl_averaged_columns_eq_liftedMass h q L (samplingShift N)
      (giraudinSampleResidues b x u) aux.weight aux.sets aux.size z
  have houter :
      (∑ z : Environment aux × (Fin 3 → SampleBox N),
        sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
          (if badLift (r := r) (b := b) z.2 then 1 else 0)) =
      ∑ θ : Environment aux, ρ θ *
        ∑ z : Fin 3 → SampleBox N, productWeight (sampleColumnMass aux θ) z * F z := by
    simp only [Fintype.sum_prod_type, sharedWeight]
    apply Finset.sum_congr rfl
    intro θ _
    apply Finset.sum_congr rfl
    intro y _
    calc
      (∑ z : Fin 3 → SampleBox N,
          sharedSlabWeight aux (θ, y) * productWeight (sampleColumnMass aux (θ, y)) z *
            (if badLift (r := r) (b := b) z then 1 else 0)) =
        ∑ z : Fin 3 → SampleBox N,
          sharedSlabWeight aux (θ, y) *
            (productWeight (sampleColumnMass aux (θ, y)) z * F z) := by
          apply Finset.sum_congr rfl
          intro z _
          dsimp [F]
          ring
      _ = sharedSlabWeight aux (θ, y) *
          ∑ z : Fin 3 → SampleBox N,
            productWeight (sampleColumnMass aux (θ, y)) z * F z := by
          rw [← Finset.mul_sum]
  rw [houter]
  have hmixture :
      (∑ θ : Environment aux, ρ θ *
        ∑ z : Fin 3 → SampleBox N, productWeight (sampleColumnMass aux θ) z * F z) =
      ∑ θ : Environment aux, ρ θ *
        ∑ d, productWeight p d * ∑ z, (∏ i, ν θ (d i) (z i)) * F z := by
    apply Finset.sum_congr rfl
    intro θ _
    rw [hexpand θ]
  rw [hmixture]
  have hreorder : (∑ θ : Environment aux, ρ θ *
      ∑ d, productWeight p d * ∑ z, (∏ i, ν θ (d i) (z i)) * F z) =
      ∑ d, productWeight p d * ∑ θ : Environment aux,
        ρ θ * ∑ z, (∏ i, ν θ (d i) (z i)) * F z := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro θ _
    ring
  change _ ≤ _
  rw [hreorder]
  refine (Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (havg d)
    (productWeight_nonneg _ (latentWeight_nonneg r) _))).trans ?_
  calc
    _ = C * ∑ d : Fin 3 → SampleLabel r, productWeight p d *
        (if giraudinShortDetEvent b (fun i => (d i).1.val) (fun i => (d i).2) then
          sampleDivisorWeight (B₂ := b) (fun i => (d i).1.val) (fun i => (d i).2) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ C * (33 / (r : ℝ)^3) := mul_le_mul_of_nonneg_left (actual_moment_via_latent hr hlo hhi) hC
    _ = _ := by dsimp [C]; ring

theorem arbitrary_bad_lift_triple_bound {r b q L : ℕ}
    [Fact r.Prime] [Fact b.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r b)] (hr : 5 ≤ r) (hrb : r < b)
    (hlo : giraudinPrimeSearchBound r < b) (hhi : b ≤ 2 * giraudinPrimeSearchBound r)
    (hL : 0 < L) (hparam : giraudinMainModulus r b ^ 6 < q)
    (hwidth : 2 * sampleCutoff r b < (giraudinMainModulus r b : ℤ))
    (hτq : sampleCutoff r b < (q : ℤ))
    (hc : (giraudinMainModulus r b).Coprime q)
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    {I : Type*} [Fintype I] [DecidableEq I] (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let h := giraudinMainModulus r b
    let N := L * (h * q)
    (∑ z : Environment aux × (I → SampleBox N),
      sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
        (if badLift (r := r) (b := b) (N := N)
          ![z.2 i, z.2 j, z.2 k] then 1 else 0)) ≤
      (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
        (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) / ((N : ℝ)^3 * (r : ℝ)^3) := by
  classical
  dsimp only
  have hμ : ∀ θ : Environment aux,
      ∑ z : SampleBox (L * (giraudinMainModulus r b * q)), sampleColumnMass aux θ z = 1 :=
    fun θ => sampleColumnMass_sum hc hL aux θ
  have hmarg := OAI.Problem355.ConditionalSamples.shared_triple_marginal
    (sharedSlabWeight aux) (sampleColumnMass aux) hμ hij hik hjk
    (fun _ x y z => if badLift (r := r) (b := b) (N := L * (giraudinMainModulus r b * q))
      ![x, y, z] then 1 else 0)
  rw [hmarg]
  have hvec (z : Fin 3 → SampleBox (L * (giraudinMainModulus r b * q))) :
      badLift (r := r) (b := b) z =
        badLift (r := r) (b := b) ![z 0, z 1, z 2] := by
    congr 1
    funext t
    fin_cases t <;> rfl
  calc
    _ = ∑ z : Environment aux × (Fin 3 → SampleBox (L * (giraudinMainModulus r b * q))),
        sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
          (if badLift (r := r) (b := b) z.2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [← hvec z.2]
    _ ≤ _ := triple_sample_bound hr hrb hlo hhi hL hparam hwidth hτq aux

/-- Bound the alteration bad-triple probability by the determinant obstruction
and the three possible projection collisions. -/
theorem arbitrary_small_area_triple_bound {r b q L : ℕ}
    [Fact r.Prime] [Fact b.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r b)] (hr : 5 ≤ r) (hrb : r < b)
    (hlo : giraudinPrimeSearchBound r < b) (hhi : b ≤ 2 * giraudinPrimeSearchBound r)
    (hL : 0 < L) (hparam : giraudinMainModulus r b ^ 6 < q)
    (hwidth : 2 * sampleCutoff r b < (giraudinMainModulus r b : ℤ))
    (hτq : sampleCutoff r b < (q : ℤ))
    (hc : (giraudinMainModulus r b).Coprime q)
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    {I : Type*} [Fintype I] [DecidableEq I] (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let h := giraudinMainModulus r b
    let N := L * (h * q)
    (∑ z : Environment aux × (I → SampleBox N),
      sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
        (if OAI.Problem355.triangleArea (project (z.2 i)) (project (z.2 j))
          (project (z.2 k)) < (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3) then 1 else 0)) ≤
      (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
        (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) / ((N : ℝ)^3 * (r : ℝ)^3) +
      24 * ((h * q : ℕ) : ℝ)^6 / (N : ℝ)^3 := by
  classical
  dsimp only
  let B := (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
    (Real.log (2 * ((L * (giraudinMainModulus r b * q) : ℕ) : ℝ)))^2 *
      (giraudinMainModulus r b : ℝ) /
      (((L * (giraudinMainModulus r b * q) : ℕ) : ℝ)^3 * (r : ℝ)^3)
  let P := 8 * ((giraudinMainModulus r b * q : ℕ) : ℝ)^6 /
      ((L * (giraudinMainModulus r b * q) : ℕ) : ℝ)^3
  let N := L * (giraudinMainModulus r b * q)
  let h := giraudinMainModulus r b
  let event (z : Environment aux × (I → SampleBox N)) :=
    OAI.Problem355.triangleArea (project (z.2 i)) (project (z.2 j))
      (project (z.2 k)) < (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3)
  let c₁ (z : Environment aux × (I → SampleBox N)) := project (z.2 i) = project (z.2 j)
  let c₂ (z : Environment aux × (I → SampleBox N)) := project (z.2 i) = project (z.2 k)
  let c₃ (z : Environment aux × (I → SampleBox N)) := project (z.2 j) = project (z.2 k)
  let bad (z : Environment aux × (I → SampleBox N)) :=
    badLift (r := r) (b := b) ![z.2 i, z.2 j, z.2 k]
  have hN : 0 < N := Nat.mul_pos hL (Nat.mul_pos (NeZero.pos h)
    (Fact.out : q.Prime).pos)
  have hdom (z : Environment aux × (I → SampleBox N)) :
      (if event z then (1 : ℝ) else 0) ≤
        (if c₁ z then 1 else 0) + (if c₂ z then 1 else 0) +
          (if c₃ z then 1 else 0) + (if bad z then 1 else 0) := by
    by_cases h₁ : c₁ z
    · simp [c₁, h₁]; split_ifs <;> norm_num
    · by_cases h₂ : c₂ z
      · simp [c₁, c₂, h₁, h₂]; split_ifs <;> norm_num
      · by_cases h₃ : c₃ z
        · simp [c₁, c₂, c₃, h₁, h₂, h₃]; split_ifs <;> norm_num
        · by_cases he : event z
          · have h₁' : ¬project (z.2 j) = project (z.2 i) := by
              intro heq
              exact h₁ heq.symm
            have h₂' : ¬project (z.2 k) = project (z.2 i) := by
              intro heq
              exact h₂ heq.symm
            have h₃' : ¬project (z.2 k) = project (z.2 j) := by
              intro heq
              exact h₃ heq.symm
            have hd : distinctProjection N ![z.2 i, z.2 j, z.2 k] := by
              intro a b hab
              fin_cases a <;> fin_cases b <;>
                simp_all [c₁, c₂, c₃]
            have hb := small_area_implies_badLift hN ![z.2 i, z.2 j, z.2 k] hd he
            simp [event, c₁, c₂, c₃, bad, h₁, h₂, h₃, he, hb]
          · simp [event, c₁, c₂, c₃, bad, h₁, h₂, h₃, he]
            positivity
  have hweight (z : Environment aux × (I → SampleBox N)) :
      0 ≤ sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z :=
    OAI.Problem355.ConditionalSamples.sharedWeight_nonneg
      (sharedSlabWeight aux) (sampleColumnMass aux)
      (sharedSlabWeight_nonneg aux) (sampleColumnMass_nonneg aux) z
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hdom z) (hweight z)
  have hp₁ := arbitrary_pair_collision_bound hc hL aux i j hij
  have hp₂ := arbitrary_pair_collision_bound hc hL aux i k hik
  have hp₃ := arbitrary_pair_collision_bound hc hL aux j k hjk
  have ht := arbitrary_bad_lift_triple_bound hr hrb hlo hhi hL hparam hwidth hτq hc aux i j k hij hik hjk
  change _ ≤ P at hp₁
  change _ ≤ P at hp₂
  change _ ≤ P at hp₃
  change _ ≤ B at ht
  dsimp only [event, c₁, c₂, c₃, bad] at hsum
  dsimp [B, P, N, h] at hp₁ hp₂ hp₃ ht
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hsum2 :
      (∑ z : Environment aux × (I → SampleBox N),
        sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
          (if OAI.Problem355.triangleArea (project (z.2 i)) (project (z.2 j))
            (project (z.2 k)) < (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3)
            then 1 else 0)) ≤ P + P + P + B := by
    dsimp [P, B, N, h]
    calc
      _ ≤ _ := hsum
      _ ≤ _ := by nlinarith [hp₁, hp₂, hp₃, ht]
  calc
    _ ≤ P + P + P + B := hsum2
    _ = _ := by dsimp [B, P, N, h]; ring

/-- A small-area coordinate event with pairwise distinct projected points is
charged only to the determinant obstruction; projection collisions do not add
an extra term to its probability. -/
theorem arbitrary_distinct_small_area_triple_bound {r b q L : ℕ}
    [Fact r.Prime] [Fact b.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r b)] (hr : 5 ≤ r) (hrb : r < b)
    (hlo : giraudinPrimeSearchBound r < b) (hhi : b ≤ 2 * giraudinPrimeSearchBound r)
    (hL : 0 < L) (hparam : giraudinMainModulus r b ^ 6 < q)
    (hwidth : 2 * sampleCutoff r b < (giraudinMainModulus r b : ℤ))
    (hτq : sampleCutoff r b < (q : ℤ))
    (hc : (giraudinMainModulus r b).Coprime q)
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    {I : Type*} [Fintype I] [DecidableEq I] (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let h := giraudinMainModulus r b
    let N := L * (h * q)
    (∑ z : Environment aux × (I → SampleBox N),
      sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
        (if OAI.Problem355.triangleArea (project (z.2 i)) (project (z.2 j))
          (project (z.2 k)) < (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3) ∧
          project (z.2 i) ≠ project (z.2 j) ∧
          project (z.2 i) ≠ project (z.2 k) ∧
          project (z.2 j) ≠ project (z.2 k) then 1 else 0)) ≤
      (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
        (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) / ((N : ℝ)^3 * (r : ℝ)^3) := by
  classical
  dsimp only
  let h := giraudinMainModulus r b
  let N := L * (h * q)
  have hbad := arbitrary_bad_lift_triple_bound hr hrb hlo hhi hL
    hparam hwidth hτq hc aux i j k hij hik hjk
  have hnonneg (z : Environment aux × (I → SampleBox N)) :
      0 ≤ sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z :=
    OAI.Problem355.ConditionalSamples.sharedWeight_nonneg
      (sharedSlabWeight aux) (sampleColumnMass aux)
      (sharedSlabWeight_nonneg aux) (sampleColumnMass_nonneg aux) z
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (show
      (if OAI.Problem355.triangleArea (project (z.2 i)) (project (z.2 j))
          (project (z.2 k)) < (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3) ∧
          project (z.2 i) ≠ project (z.2 j) ∧
          project (z.2 i) ≠ project (z.2 k) ∧
          project (z.2 j) ≠ project (z.2 k) then (1 : ℝ) else 0) ≤
        if badLift (r := r) (b := b) (N := N) ![z.2 i, z.2 j, z.2 k]
          then 1 else 0 from by
        by_cases he : OAI.Problem355.triangleArea (project (z.2 i))
            (project (z.2 j)) (project (z.2 k)) <
              (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3) ∧
            project (z.2 i) ≠ project (z.2 j) ∧
            project (z.2 i) ≠ project (z.2 k) ∧
            project (z.2 j) ≠ project (z.2 k)
        · have hd : distinctProjection N ![z.2 i, z.2 j, z.2 k] := by
            intro a b hab
            have hji : project (z.2 j) ≠ project (z.2 i) :=
              fun heq => he.2.1 heq.symm
            have hki : project (z.2 k) ≠ project (z.2 i) :=
              fun heq => he.2.2.1 heq.symm
            have hkj : project (z.2 k) ≠ project (z.2 j) :=
              fun heq => he.2.2.2 heq.symm
            fin_cases a <;> fin_cases b <;> simp_all
          have hb := small_area_implies_badLift
            (r := r) (b := b) (N := N)
            (Nat.mul_pos hL (Nat.mul_pos (NeZero.pos h) (Fact.out : q.Prime).pos))
            ![z.2 i, z.2 j, z.2 k] hd he.1
          simp [he, hb]
        · by_cases hb : badLift (r := r) (b := b) (N := N)
              ![z.2 i, z.2 j, z.2 k] <;> simp [he, hb]) (hnonneg z)
  dsimp [N, h] at hbad
  calc
    _ ≤ ∑ z : Environment aux × (I → SampleBox N),
      sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
        (if badLift (r := r) (b := b) (N := N) ![z.2 i, z.2 j, z.2 k]
          then 1 else 0) := by simpa [N, h] using hsum
    _ ≤ _ := hbad

/-- Convert the uniform coordinate-triple estimate to the exact bad-edge
marginal required by alteration. -/
theorem sample_law_badTriple_edge_bound {r b q L : ℕ}
    [Fact r.Prime] [Fact b.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r b)] (hr : 5 ≤ r) (hrb : r < b)
    (hlo : giraudinPrimeSearchBound r < b) (hhi : b ≤ 2 * giraudinPrimeSearchBound r)
    (hL : 0 < L) (hparam : giraudinMainModulus r b ^ 6 < q)
    (hwidth : 2 * sampleCutoff r b < (giraudinMainModulus r b : ℤ))
    (hτq : sampleCutoff r b < (q : ℤ))
    (hc : (giraudinMainModulus r b).Coprime q)
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    {I : Type*} [Fintype I] [DecidableEq I]
    (S e : Finset I) (he : e ∈ S.powersetCard 3) :
    let h := giraudinMainModulus r b
    let N := L * (h * q)
    (∑ z : Environment aux × (I → SampleBox N),
      sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
        (if e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S (fun i => project (z.2 i))
          (fun x y z => OAI.Problem355.triangleArea x y z <
            (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3)) then 1 else 0)) ≤
      (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
        (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) / ((N : ℝ)^3 * (r : ℝ)^3) +
      24 * ((h * q : ℕ) : ℝ)^6 / (N : ℝ)^3 := by
  classical
  dsimp only
  let h := giraudinMainModulus r b
  let N := L * (h * q)
  let δ := (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3)
  let B := (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
    (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) / ((N : ℝ)^3 * (r : ℝ)^3) +
    24 * ((h * q : ℕ) : ℝ)^6 / (N : ℝ)^3
  have hcoord : (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      (∑ z : Environment aux × (I → SampleBox N),
        if OAI.Problem355.triangleArea (project (z.2 i)) (project (z.2 j))
          (project (z.2 k)) < δ then sharedWeight (sharedSlabWeight aux)
            (sampleColumnMass aux) z else 0) ≤ B) := by
    intro i hi j hj k hk hij hik hjk
    simpa [δ, B, N, h] using
      (arbitrary_small_area_triple_bound hr hrb hlo hhi hL hparam hwidth hτq hc aux
        i j k hij hik hjk)
  have hsum :
      (∑ z : Environment aux × (I → SampleBox N),
        sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
          (if e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S
            (fun i => project (z.2 i))
            (fun x y z => OAI.Problem355.triangleArea x y z < δ) then 1 else 0)) =
      ∑ z : Environment aux × (I → SampleBox N),
        if e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S
          (fun i => project (z.2 i))
          (fun x y z => OAI.Problem355.triangleArea x y z < δ)
        then sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z else 0 := by
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> ring
  rw [hsum]
  simpa [B, δ, N, h] using
    (badTriple_edge_probability_le Finset.univ (sharedWeight (sharedSlabWeight aux)
      (sampleColumnMass aux)) S (fun z i => project (z.2 i)) e δ B he hcoord)

#print axioms small_area_implies_badLift
#print axioms shared_sample_law_sum
#print axioms sample_law_collision_edge_bound
#print axioms arbitrary_small_area_triple_bound
#print axioms arbitrary_distinct_small_area_triple_bound
#print axioms sample_law_badTriple_edge_bound

/-- Edge-level marginal for the collision-free bad-triple predicate. This
avoids charging triple events with repeated projected points. -/
theorem sample_law_badTriple_edge_bound_distinct {r b q L : ℕ}
    [Fact r.Prime] [Fact b.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r b)] (hr : 5 ≤ r) (hrb : r < b)
    (hlo : giraudinPrimeSearchBound r < b) (hhi : b ≤ 2 * giraudinPrimeSearchBound r)
    (hL : 0 < L) (hparam : giraudinMainModulus r b ^ 6 < q)
    (hwidth : 2 * sampleCutoff r b < (giraudinMainModulus r b : ℤ))
    (hτq : sampleCutoff r b < (q : ℤ))
    (hc : (giraudinMainModulus r b).Coprime q)
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    {I : Type*} [Fintype I] [DecidableEq I]
    (S e : Finset I) (he : e ∈ S.powersetCard 3) :
    let h := giraudinMainModulus r b
    let N := L * (h * q)
    (∑ z : Environment aux × (I → SampleBox N),
      sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
        (if e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S
          (fun i => project (z.2 i))
          (fun x y z => OAI.Problem355.triangleArea x y z <
            (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3) ∧
            x ≠ y ∧ x ≠ z ∧ y ≠ z) then 1 else 0)) ≤
      (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
        (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) / ((N : ℝ)^3 * (r : ℝ)^3) := by
  classical
  dsimp only
  let h := giraudinMainModulus r b
  let N := L * (h * q)
  let δ := (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3)
  let B := (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
    (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) / ((N : ℝ)^3 * (r : ℝ)^3)
  have hcoord : (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      (∑ z : Environment aux × (I → SampleBox N),
        if OAI.Problem355.triangleArea (project (z.2 i)) (project (z.2 j))
            (project (z.2 k)) < δ ∧
          project (z.2 i) ≠ project (z.2 j) ∧
          project (z.2 i) ≠ project (z.2 k) ∧
          project (z.2 j) ≠ project (z.2 k)
        then sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z else 0) ≤ B) := by
    intro i hi j hj k hk hij hik hjk
    simpa [δ, B, N, h] using
      (arbitrary_distinct_small_area_triple_bound hr hrb hlo hhi hL hparam
        hwidth hτq hc aux i j k hij hik hjk)
  have hsum :
      (∑ z : Environment aux × (I → SampleBox N),
        sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z *
          (if e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S
            (fun i => project (z.2 i))
            (fun x y z => OAI.Problem355.triangleArea x y z < δ ∧
              x ≠ y ∧ x ≠ z ∧ y ≠ z) then 1 else 0)) =
      ∑ z : Environment aux × (I → SampleBox N),
        if e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S
          (fun i => project (z.2 i))
          (fun x y z => OAI.Problem355.triangleArea x y z < δ ∧
            x ≠ y ∧ x ≠ z ∧ y ≠ z)
        then sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux) z else 0 := by
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> ring
  rw [hsum]
  simpa [B, δ, N, h] using
    (badTriple_edge_probability_le_distinct Finset.univ
      (sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux)) S
      (fun z i => project (z.2 i)) e δ B he hcoord)

#print axioms sample_law_badTriple_edge_bound_distinct

/-- Apply the checked sample-law marginals and finite alteration and finite alteration to obtain a
planar configuration whenever the explicit expected-deletion budget suffices. -/
theorem exists_sample_point_set_of_budget {r b q L : ℕ}
    [Fact r.Prime] [Fact b.Prime] [Fact q.Prime]
    [NeZero (giraudinMainModulus r b)] (hr : 5 ≤ r) (hrb : r < b)
    (hlo : giraudinPrimeSearchBound r < b) (hhi : b ≤ 2 * giraudinPrimeSearchBound r)
    (hL : 0 < L) (hparam : giraudinMainModulus r b ^ 6 < q)
    (hwidth : 2 * sampleCutoff r b < (giraudinMainModulus r b : ℤ))
    (hτq : sampleCutoff r b < (q : ℤ))
    (hc : (giraudinMainModulus r b).Coprime q)
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r b))
    {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (n : ℕ) (hn : n ≤ S.card)
    (hbudget : (Nat.choose S.card 2 : ℝ) *
        (8 * ((giraudinMainModulus r b * q : ℕ) : ℝ)^6 /
          ((L * (giraudinMainModulus r b * q) : ℕ) : ℝ)^3) +
      (Nat.choose S.card 3 : ℝ) *
        ((33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
          (Real.log (2 * ((L * (giraudinMainModulus r b * q) : ℕ) : ℝ)))^2 *
          (giraudinMainModulus r b : ℝ) /
          (((L * (giraudinMainModulus r b * q) : ℕ) : ℝ)^3 * (r : ℝ)^3)) <
      ((S.card - n + 1 : ℕ) : ℝ)) :
    ∃ _z : Environment aux ×
        (I → SampleBox (L * (giraudinMainModulus r b * q))),
      ∃ P : Finset OAI.Problem355.Point, P.card = n ∧
        OAI.Problem355.pointsInUnitSquare P ∧
        OAI.Problem355.triangleAreasAtLeast P
          ((sampleCutoff r b : ℝ) /
            (16 * ((L * (giraudinMainModulus r b * q) : ℕ) : ℝ)^3)) := by
  classical
  let h := giraudinMainModulus r b
  let N := L * (h * q)
  let outcomes : Finset (Environment aux × (I → SampleBox N)) := Finset.univ
  let weight : Environment aux × (I → SampleBox N) → ℝ :=
    sharedWeight (sharedSlabWeight aux) (sampleColumnMass aux)
  let f : (Environment aux × (I → SampleBox N)) → I → OAI.Problem355.Point :=
    fun z i => project (z.2 i)
  let p : ℝ := 8 * ((h * q : ℕ) : ℝ)^6 / (N : ℝ)^3
  let t : ℝ :=
    (33 * (slabCountConstant / (21 / 64 : ℝ)^2)) *
      (Real.log (2 * (N : ℝ)))^2 * (h : ℝ) / ((N : ℝ)^3 * (r : ℝ)^3)
  have hweight : ∀ z ∈ outcomes, 0 ≤ weight z := by
    intro z hz
    exact OAI.Problem355.ConditionalSamples.sharedWeight_nonneg
      (sharedSlabWeight aux) (sampleColumnMass aux)
      (sharedSlabWeight_nonneg aux) (sampleColumnMass_nonneg aux) z
  have hnorm : ∑ z ∈ outcomes, weight z = 1 := by
    simpa [outcomes, weight, h, N] using shared_sample_law_sum hc hL aux (I := I)
  have hpoint : ∀ z ∈ outcomes, ∀ i ∈ S, OAI.Problem355.pointInUnitSquare (f z i) := by
    intro z hz i hi
    change OAI.Problem355.pointInUnitSquare (project (z.2 i))
    rw [← OAI.Problem355.IntegerSamplingPairs.project_boxColumn]
    let u := OAI.Problem355.IntegerSamplingPairs.boxColumn (z.2 i)
    have hu := OAI.Problem355.IntegerSamplingPairs.boxColumn_inBox (z.2 i)
    have hu' : OAI.Problem355.Homogeneous.InBox (N : ℝ)
        (fun a => (u a : ℝ)) := by
      change 0 ≤ (u 0 : ℝ) ∧ (u 0 : ℝ) < N ∧ 0 ≤ (u 1 : ℝ) ∧
        (u 1 : ℝ) < N ∧ N ≤ (u 2 : ℝ) ∧ (u 2 : ℝ) < 2 * N
      exact_mod_cast hu
    have hNpos : (0 : ℝ) < N := by
      exact_mod_cast Nat.mul_pos hL (Nat.mul_pos (NeZero.pos _) (Fact.out : q.Prime).pos)
    change OAI.Problem355.pointInUnitSquare
      (OAI.Problem355.Homogeneous.project (fun a => (u a : ℝ)))
    exact OAI.Problem355.Homogeneous.project_in_unit_square hNpos hu'
  have hpair : ∀ e ∈ S.powersetCard 2,
      (∑ z ∈ outcomes, if e ∈ Heilbronn.Giraudin.Alteration.collisionEdges S (f z)
        then weight z else 0) ≤ p := by
    intro e he
    simpa [outcomes, weight, f, p, h, N] using
      (sample_law_collision_edge_bound hc hL aux S e he)
  have htriple : ∀ e ∈ S.powersetCard 3,
      (∑ z ∈ outcomes, if e ∈ Heilbronn.Giraudin.Alteration.badTripleEdges S (f z)
        (fun x y z => OAI.Problem355.triangleArea x y z <
          (sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3) ∧
          x ≠ y ∧ x ≠ z ∧ y ≠ z) then weight z else 0) ≤ t := by
    intro e he
    simpa [outcomes, weight, f, p, t, h, N] using
      (sample_law_badTriple_edge_bound_distinct hr hrb hlo hhi hL hparam hwidth hτq hc aux S e he)
  have hsmall : (Nat.choose S.card 2 : ℝ) * p +
      (Nat.choose S.card 3 : ℝ) * t < ((S.card - n + 1 : ℕ) : ℝ) := by
    simpa [p, t, h, N] using hbudget
  obtain ⟨z, hz, P, hcard, hsquare, harea⟩ :=
    Heilbronn.Giraudin.Alteration.exists_point_set_of_distinct_marginal_bounds
      outcomes weight S f n ((sampleCutoff r b : ℝ) / (16 * (N : ℝ)^3))
      hweight hnorm hn p t hpoint hpair htriple hsmall
  exact ⟨z, P, hcard, hsquare, harea⟩

#print axioms exists_sample_point_set_of_budget
#print axioms sampleColumnMass_le
#print axioms sampleColumn_pair_collision_bound
#print axioms shared_pair_projection_collision_bound
#print axioms arbitrary_pair_collision_bound
#print axioms arbitrary_bad_lift_triple_bound
#print axioms triple_sample_bound

end
/-- Choose the large auxiliary slab prime and instantiate the slab-law
construction at height twice the main modulus. -/
theorem exists_slab_sampling_law (h : ℕ) (hh : 10 ≤ h) :
    ∃ q, ∃ _ : Fact q.Prime, Nonempty
      (OAI.Problem355.AuxiliarySampling.Law q (2 * h)) := by
  obtain ⟨q, hq, hlarge, hupper, hcop, hdensity⟩ :=
    Heilbronn.Giraudin.exists_giraudin_slab_prime h hh
  exact ⟨q, ⟨hq⟩,
    @OAI.Problem355.AuxiliarySampling.nonempty_slab_law q (2 * h) ⟨hq⟩
      (by omega) hdensity⟩

#print axioms exists_slab_sampling_law

set_option exponentiation.threshold 10000

/-- Every Giraudin main modulus in the prime interval admits the large slab
sampling prime and law required by the conditional sample estimates. -/
theorem exists_giraudin_sampling_law {r b : ℕ} (hr : 5 ≤ r) (hrb : r < b) :
    ∃ q, ∃ _ : Fact q.Prime, Nonempty
      (OAI.Problem355.AuxiliarySampling.Law q
        (2 * giraudinMainModulus r b)) := by
  have hbase : 1 ≤ r * b := by nlinarith
  have hpow : 1 ≤ (r * b) ^ 1258 := Nat.one_le_pow _ _ hbase
  have hmod : 10 ≤ giraudinMainModulus r b := by
    unfold giraudinMainModulus
    rw [show 1259 = 1 + 1258 by norm_num, pow_add, pow_one]
    nlinarith [Nat.mul_le_mul_left (r * (r * b)) hpow]
  exact exists_slab_sampling_law (giraudinMainModulus r b) hmod

#print axioms exists_giraudin_sampling_law

end Heilbronn.Giraudin


