-- Prove2me | Definitions.hex_0d.hex_cd.Def_HeilGiraudinSlabLaw
-- name    : HeilGiraudinSlabLaw
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:22:08.337201+00:00
-- url     : https://prove2.me/theorems/0dcd5db9-ca75-57ea-b593-fef427322644
-- title:
--   Heilbronn Giraudin module GiraudinSlabLaw
-- statement:
--   Module `GiraudinSlabLaw` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinSlabLaw.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
import Definitions.hex_8f.hex_95.Def_HeilGiraudinAuxiliaryCap
import Definitions.hex_94.hex_1e.Def_HeilGiraudinAuxiliaryWeights
import Definitions.hex_71.hex_88.Def_HeilGiraudinLiftingProbability

/-! The §4 slab law. The conditional law from a cap is adapted from the local
OpenAI reference's `AuxiliarySamplingLaw`; here the cap fills a slab rather
than a box, yielding the stronger density required at the smaller `q`. -/
namespace OAI

open Heilbronn.Giraudin

noncomputable section

namespace Problem355.AuxiliarySampling
open scoped BigOperators

structure Law (q H : ℕ) [Fact q.Prime] where
  Outcome : Type
  outcomeFintype : Fintype Outcome
  weight : Outcome → ℝ
  sets : Outcome → Finset (Fin 3 → ZMod q)
  size : ℕ
  size_pos : 0 < size
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : @Finset.sum Outcome ℝ _ (@Finset.univ Outcome outcomeFintype) weight = 1
  sets_card : ∀ ω, (sets ω).card = size
  size_lower : q ^ 2 ≤ 2000 * H ^ 2 * size
  zero_not_mem : ∀ ω, (0 : Fin 3 → ZMod q) ∉ sets ω
  isCap : ∀ ω, AuxiliaryCap.IsCap (sets ω : Set (Fin 3 → ZMod q))
  short_relation : ∀ ω (p : Fin 3 → (Fin 3 → ZMod q)),
    (∀ i, p i ∈ sets ω) → Function.Injective p →
    ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
      (∑ i, (x i : ZMod q) • p i) ≠ 0
  weight_le_eight : ∀ p : Fin 3 → (Fin 3 → ZMod q),
    AffineIndependent (ZMod q) p →
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 8
  weight_le_four : ∀ (p : Fin 3 → (Fin 3 → ZMod q)) (i j : Fin 3), p i ≠ p j →
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 4 * ((q : ℝ) ^ 3 / size)
  weight_le_two : ∀ p : Fin 3 → (Fin 3 → ZMod q),
    @LiftingProbability.auxiliaryWeight Outcome (Fin 3 → ZMod q) outcomeFintype
      q size weight sets p ≤ 2 * ((q : ℝ) ^ 3 / size) ^ 2

attribute [instance] Law.outcomeFintype

private theorem affine_apply_inputShift {q : ℕ} [Fact q.Prime]
    (e : (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q))
    (x : Fin 3 → ZMod q) :
    e x = (AffineTripleOrbit.inputShiftEquiv e).1
      ((AffineTripleOrbit.inputShiftEquiv e).2 + x) := by
  have h := congrArg
    (fun f : (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q) => f x)
    (AffineTripleOrbit.inputShiftEquiv.symm_apply_apply e)
  exact h.symm.trans (AffineTripleOrbit.inputShiftEquiv_symm_apply
    (AffineTripleOrbit.inputShiftEquiv e).1 (AffineTripleOrbit.inputShiftEquiv e).2 x)

theorem nonempty_law_of_cap {q H w : ℕ} [Fact q.Prime]
    (hH : 1 ≤ H) (hHq : H < q)
    (S : Finset (Fin 3 → ZMod q)) (hS : S.Nonempty)
    (hcap : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    (hsize : q ^ 2 ≤ 2000 * H ^ 2 * S.card)
    (A : Finset (Fin 3 → ZMod q)) (hA : q ^ 3 ≤ 2 * A.card)
    (hallowed : ∀ a ∈ A, ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a 0 ∉ Auxiliary.integerWindow q (3 * H * w)) :
    Nonempty (Law q H) := by
  classical
  let Aff := (Fin 3 → ZMod q) ≃ᵃ[ZMod q] (Fin 3 → ZMod q)
  let : Finite Aff := Finite.of_injective
    (fun e : Aff => (e : (Fin 3 → ZMod q) → (Fin 3 → ZMod q)))
    DFunLike.coe_injective
  let : Fintype Aff := Fintype.ofFinite Aff
  let T : Finset Aff := AuxiliaryWeights.affineMapsWithInputShift A
  have hA' : Fintype.card (Fin 3 → ZMod q) ≤ 2 * A.card := by
    simpa using hA
  have hT : T.Nonempty := AuxiliaryWeights.affineMapsWithInputShift_nonempty A hA'
  have hTsize : Fintype.card Aff ≤ 2 * T.card :=
    AuxiliaryWeights.affineMapsWithInputShift_halfDensity A hA'
  let μ : T → ℝ := fun _ => (T.card : ℝ)⁻¹
  let V : T → Finset (Fin 3 → ZMod q) := fun e => S.image e.1
  have hV (e : T) : V e = AuxiliarySet.transformed S
      (AffineTripleOrbit.inputShiftEquiv e.1).2
      (AffineTripleOrbit.inputShiftEquiv e.1).1 := by
    ext y
    simp only [V, Finset.mem_image, AuxiliarySet.mem_transformed]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (affine_apply_inputShift e.1 x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, affine_apply_inputShift e.1 x⟩
  have hall (e : T) : ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * (AffineTripleOrbit.inputShiftEquiv e.1).2 0 ∉
        Auxiliary.integerWindow q (3 * H * w) := by
    apply hallowed
    exact (Finset.mem_filter.mp e.2).2
  have hprops (e : T) := AuxiliarySet.transformed_properties hH hHq hcap hbox
    (AffineTripleOrbit.inputShiftEquiv e.1).2 (hall e)
    (AffineTripleOrbit.inputShiftEquiv e.1).1
  have hW (p : Fin 3 → (Fin 3 → ZMod q)) :
      LiftingProbability.auxiliaryWeight q S.card μ V p =
        AuxiliaryWeights.affineInclusionWeight S T p := by
    rw [AuxiliaryWeights.affineInclusionWeight_eq_uniform_sum]
    simp only [LiftingProbability.auxiliaryWeight, LiftingProbability.inclusionMass,
      ZMod.card]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    simp only [LiftingProbability.TripleIn, μ, V, Finset.mem_image]
    split_ifs <;> simp_all
  refine ⟨{
    Outcome := T
    outcomeFintype := inferInstance
    weight := μ
    sets := V
    size := S.card
    size_pos := hS.card_pos
    weight_nonneg := ?_
    weight_sum := ?_
    sets_card := ?_
    size_lower := hsize
    zero_not_mem := ?_
    isCap := ?_
    short_relation := ?_
    weight_le_eight := ?_
    weight_le_four := ?_
    weight_le_two := ?_ }⟩
  · intro e
    dsimp [μ]
    positivity
  · simp only [μ, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hT.card_pos.ne')
  · intro e
    rw [hV]
    exact (hprops e).1
  · intro e
    rw [hV]
    exact (hprops e).2.1
  · intro e
    rw [hV]
    exact (hprops e).2.2.1
  · intro e p hp hinj x hx hne
    exact (hprops e).2.2.2 p (fun i => hV e ▸ hp i) hinj x hx hne
  · intro p hp
    rw [hW]
    exact AuxiliaryWeights.affineInclusionWeight_le_eight S hS T hT hTsize p hp
  · intro p i j hp
    rw [hW]
    simpa only [ZMod.card] using
      AuxiliaryWeights.affineInclusionWeight_le_four_of_ne S hS T hT hTsize p i j hp
  · intro p
    rw [hW]
    simpa only [ZMod.card] using
      AuxiliaryWeights.affineInclusionWeight_le_two S hS T hT hTsize p


/-- The quadratic graph with the first coordinate restricted to `[0,w)`. -/
def slabEmbedding {q w : ℕ} [Fact q.Prime] (hw : w ≤ q) (η : ZMod q) :
    Fin w × ZMod q ↪ (Fin 3 → ZMod q) where
  toFun xy := ![(xy.1.val : ZMod q), xy.2, AuxiliaryCap.quad η (xy.1.val : ZMod q) xy.2]
  inj' := by
    intro a b hab
    have h₀ : (a.1.val : ZMod q) = b.1.val := congrFun hab 0
    have h₁ : a.2 = b.2 := congrFun hab 1
    have hval := congrArg ZMod.val h₀
    rw [ZMod.val_natCast_of_lt (a.1.isLt.trans_le hw),
      ZMod.val_natCast_of_lt (b.1.isLt.trans_le hw)] at hval
    exact Prod.ext (Fin.ext hval) h₁

def slabFinset {q w : ℕ} [Fact q.Prime] (hw : w ≤ q) (η : ZMod q) : Finset (Fin 3 → ZMod q) :=
  Finset.univ.map (slabEmbedding hw η)

@[simp] theorem card_slabFinset {q w : ℕ} [Fact q.Prime] (hw : w ≤ q) (η : ZMod q) :
    (slabFinset hw η).card = w * q := by
  simp [slabFinset, Fintype.card_prod, ZMod.card]

lemma slab_first_lt {q w : ℕ} [Fact q.Prime] (hw : w ≤ q) (η : ZMod q)
    (p : Fin 3 → ZMod q) (hp : p ∈ slabFinset hw η) : (p 0).val < w := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
  change ((a.1.val : ZMod q)).val < w
  rw [ZMod.val_natCast_of_lt (a.1.isLt.trans_le hw)]
  exact a.1.isLt

lemma slab_isCap {q w : ℕ} [Fact q.Prime] (hw : w ≤ q) {η : ZMod q}
    (hη : ¬ IsSquare η) : AuxiliaryCap.IsCap (slabFinset hw η : Set (Fin 3 → ZMod q)) := by
  apply (AuxiliaryCap.isCap_graph hη).mono
  intro p hp
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
  rfl

/-- The actual §4 slab-cap distribution, with density `q³/s ≤ 2000 H² q`
(recorded after multiplying by the denominator). -/
theorem nonempty_slab_law {q H : ℕ} [Fact q.Prime]
    (hH : 1 ≤ H) (hq : 2000 * H ^ 2 ≤ q) : Nonempty (Law q H) := by
  classical
  let w := q / (1000 * H ^ 2)
  have hd : 0 < 1000 * H ^ 2 := by positivity
  have hdq : 1000 * H ^ 2 ≤ q := by omega
  have hwq : w ≤ q := Nat.div_le_self _ _
  have hwpos : 0 < w := Nat.div_pos hdq hd
  have hq2 : q ≠ 2 := by
    have hHsq : 1 ≤ H ^ 2 := by nlinarith
    omega
  have hchar : ringChar (ZMod q) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hq2
  obtain ⟨η, hη⟩ := FiniteField.exists_nonsquare hchar
  let S := slabFinset hwq η
  have hScard : S.card = w * q := card_slabFinset hwq η
  have hfloor : q ≤ 2000 * H ^ 2 * w := by
    calc
      q ≤ 2 * (1000 * H ^ 2) * w := AuxiliarySet.le_twice_mul_div hd hdq
      _ = 2000 * H ^ 2 * w := by ring
  have hc : q ^ 2 ≤ 2000 * H ^ 2 * S.card := by
    rw [hScard, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hfloor
  have hS : S.Nonempty := Finset.card_pos.mp (by
    rw [hScard]
    exact Nat.mul_pos hwpos (Fact.out : q.Prime).pos)
  let A := Auxiliary.vectorShifts (Auxiliary.allowedShifts
    (Auxiliary.positiveMultipliers q H) (Auxiliary.integerWindow q (3 * H * w)))
  have hw : 1000 * H ^ 2 * w ≤ q := Nat.mul_div_le _ _
  have hA : q ^ 3 ≤ 2 * A.card :=
    (Auxiliary.auxiliary_allowed_vector_card_gt_half q H w hH hq hw).le
  have hmult : 3 * H < q := Auxiliary.auxiliary_multiplier_range q H hH hq
  apply nonempty_law_of_cap hH (by omega) S hS (slab_isCap hwq hη)
    (slab_first_lt hwq η) hc A hA
  intro a ha n hn hnH
  have ha' := (Auxiliary.mem_vectorShifts_iff _ a).mp ha
  have ha'' := (Auxiliary.mem_allowedShifts_iff _ _
    (Auxiliary.positiveMultipliers_ne_zero q H hmult) (a 0)).mp ha'
  apply ha''
  exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, hnH⟩, rfl⟩

end Problem355.AuxiliarySampling
end
end OAI

#print axioms OAI.Problem355.AuxiliarySampling.nonempty_slab_law


