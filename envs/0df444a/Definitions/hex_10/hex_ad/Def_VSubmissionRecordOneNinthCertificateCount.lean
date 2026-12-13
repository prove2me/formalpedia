-- Prove2me | Definitions.hex_10.hex_ad.Def_VSubmissionRecordOneNinthCertificateCount
-- name    : VSubmissionRecordOneNinthCertificateCount
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:51:41.136985+00:00
-- url     : https://prove2.me/theorems/10adf2ce-c2b3-5d40-86c2-026ea5e8a584
-- title:
--   Van der Waerden module Submission.Record.OneNinthCertificateCount
-- statement:
--   Module `Submission.Record.OneNinthCertificateCount` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_dd.hex_6e.Def_VSubmissionRecordOneNinthCarry
import Definitions.hex_8a.hex_e3.Def_VSubmissionRecordRankedBandCounting
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Start-free literal certificates for repeated-key progressions (digit-rank
Lemma A*). No probability or richness hypotheses enter the count. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open scoped BigOperators

namespace CollisionCarryDescriptor

variable {Label : Type*} {k D : ℕ}

abbrev carrySpan (C : CollisionCarryDescriptor Label k D) :
    Submodule ℚ (Fin D → ℚ) :=
  Submodule.span ℚ (Set.range fun i : {i // i ∈ C.left} => fun v => (C.delta i.val v : ℚ))

theorem actualDigitCarrySpace_map_shiftOne (V : Submodule ℚ (Fin D → ℚ)) :
    (actualDigitCarrySpace V).map (DigitRank.shiftOne D) = DigitRank.shiftedCarrySpace V := by
  simp only [actualDigitCarrySpace, Submodule.map_sup, ← Submodule.map_comp,
    DigitRank.shiftedCarrySpace, DigitRank.shiftTwo_eq_shiftOne_sq]

/-- The manuscript pads the carry coordinates by an initial zero. In the
actual representative coordinates the two leading terms use `V + S₁ V`;
`splitDigitRank` instead measures its image under the truncated shift. The
kernel of that shift costs at most one digit in the certificate count. -/
theorem certificate_rank_bounds (C : CollisionCarryDescriptor Label k D) :
    C.splitDigitRank ≤ C.digitRank ∧ C.digitRank ≤ C.splitDigitRank + 1 ∧
      C.digitRank ≤ D := by
  let V := C.carrySpan
  refine ⟨digitRank_le_actualDigitCarrySpace_finrank V, ?_,
    (actualDigitCarrySpace_finrank_bounds V).2.2⟩
  by_cases hD : 0 < D
  · let W := actualDigitCarrySpace V
    let f : W →ₗ[ℚ] (Fin D → ℚ) := (DigitRank.shiftOne D).comp W.subtype
    let g : LinearMap.ker f →ₗ[ℚ] ℚ :=
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin D => ℚ) ⟨0, hD⟩).comp
        (W.subtype.comp (LinearMap.ker f).subtype)
    have hg : Function.Injective g := by
      intro x y heq
      have hx : DigitRank.shiftOne D x.val.val = 0 := LinearMap.mem_ker.mp x.property
      have hy : DigitRank.shiftOne D y.val.val = 0 := LinearMap.mem_ker.mp y.property
      apply Subtype.ext
      apply Subtype.ext
      funext i
      by_cases hi : i.val = 0
      · have hi' : i = (⟨0, hD⟩ : Fin D) := Fin.ext hi
        subst i
        exact heq
      · let j : Fin D := ⟨i.val - 1, by omega⟩
        have hji : j.val + 1 = i.val := by dsimp [j]; omega
        have hj : j.val + 1 < D := hji ▸ i.isLt
        have hj' : (⟨j.val + 1, hj⟩ : Fin D) = i := Fin.ext hji
        have hx' := congrFun hx j
        have hy' := congrFun hy j
        simpa [DigitRank.shiftOne_apply, hj, hj'] using hx'.trans hy'.symm
    have hker : Module.finrank ℚ (LinearMap.ker f) ≤ 1 := by
      rw [← LinearMap.finrank_range_of_inj hg]
      simpa using Submodule.finrank_le (LinearMap.range g)
    have hrange : LinearMap.range f = W.map (DigitRank.shiftOne D) := by
      ext z
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x.val, x.property, hx⟩
      · rintro ⟨x, hx, hz⟩
        exact ⟨⟨x, hx⟩, hz⟩
    have hnull := f.finrank_range_add_finrank_ker
    rw [hrange, actualDigitCarrySpace_map_shiftOne] at hnull
    change Module.finrank ℚ W ≤ Module.finrank ℚ (DigitRank.shiftedCarrySpace V) + 1
    omega
  · have := (actualDigitCarrySpace_finrank_bounds V).2.2
    change C.digitRank ≤ D at this
    omega

def digitLead (q : ℕ) (v e : Fin D → ℤ) : ℤ :=
  (q : ℤ) * (∑ i, v i * e i) + ∑ i, DigitRank.shiftOneInt D v i * e i

/-- A cell is determined by the leading digit contributions of all marked
classes, coded by one integer projection onto each descriptor basis form. -/
private noncomputable def certificateOffset (C : CollisionCarryDescriptor Label k D)
    (q : ℕ) (hleft : C.left.Nonempty) (e : Fin D → ℤ) (j : Fin k) : ℤ :=
  -2 * digitLead q (C.delta (C.canonicalLeftRepresentative hleft j).val) e

private noncomputable def digitProjection (C : CollisionCarryDescriptor Label k D)
    (e : Fin D → ℤ) (l : Fin C.digitRank) : ℤ :=
  ∑ i, C.descriptorDigitCarryBasis l i * e i

theorem certificateOffset_eq_of_projection_eq (C : CollisionCarryDescriptor Label k D)
    (q : ℕ) (hleft : C.left.Nonempty) (e f : Fin D → ℤ)
    (h : C.digitProjection e = C.digitProjection f) :
    C.certificateOffset q hleft e = C.certificateOffset q hleft f := by
  let S := Set.range fun l => fun i => (C.descriptorDigitCarryBasis l i : ℚ)
  have hdot : ∀ v ∈ Submodule.span ℚ S, (∑ i, v i * (e i : ℚ)) = ∑ i, v i * (f i : ℚ) := by
    apply DigitRank.dotProduct_eq_on_span
    rintro _ ⟨l, rfl⟩
    have hl := congrFun h l
    unfold digitProjection at hl
    dsimp only
    exact_mod_cast hl
  rw [show Submodule.span ℚ S = actualDigitCarrySpace C.carrySpan from
    C.descriptorDigitCarryBasis_spec.2.1] at hdot
  funext j
  let l := C.canonicalLeftRepresentative hleft j
  let v := C.delta l.val
  have hv : (fun i => (v i : ℚ)) ∈ C.carrySpan := Submodule.subset_span ⟨l, rfl⟩
  have h1 : (∑ i, v i * e i) = ∑ i, v i * f i := by
    exact_mod_cast hdot _ (Submodule.mem_sup_left hv)
  have hv' : (fun i => (DigitRank.shiftOneInt D v i : ℚ)) ∈
      C.carrySpan.map (DigitRank.shiftOne D) :=
    ⟨_, hv, DigitRank.shiftOne_cast_int v⟩
  have h2 : (∑ i, DigitRank.shiftOneInt D v i * e i) =
      ∑ i, DigitRank.shiftOneInt D v i * f i := by
    exact_mod_cast hdot _ (Submodule.mem_sup_right hv')
  change -2 * digitLead q v e = -2 * digitLead q v f
  simp only [digitLead, h1, h2]

theorem exists_certificateOffset_family (C : CollisionCarryDescriptor Label k D)
    (q : ℕ) (hleft : C.left.Nonempty)
    (hb : ∀ i ∈ C.left, ∀ v, |C.delta i v| ≤ (C.gap.val : ℤ)) :
    ∃ O : Finset (Fin k → ℤ),
      (∀ e : Fin D → ℤ, (∀ i, |e i| ≤ (q : ℤ)) → C.certificateOffset q hleft e ∈ O) ∧
      O.card ≤ (2 * D * C.gap.val * q + 1) ^ C.digitRank := by
  classical
  let E := Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(q : ℤ)) (q : ℤ))
  let P := E.image C.digitProjection
  let O := E.image (C.certificateOffset q hleft)
  let pick (z : Fin C.digitRank → ℤ) : Fin D → ℤ :=
    if hz : ∃ e ∈ E, C.digitProjection e = z then Classical.choose hz else 0
  have hOP : O.card ≤ P.card := by
    apply Finset.card_le_card_of_surjOn (fun z => C.certificateOffset q hleft (pick z))
    intro o ho
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ho
    refine ⟨C.digitProjection e, Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
    have hz : ∃ f ∈ E, C.digitProjection f = C.digitProjection e := ⟨e, he, rfl⟩
    exact C.certificateOffset_eq_of_projection_eq q hleft _ _ (by
      simpa [pick, hz] using (Classical.choose_spec hz).2)
  let B := D * C.gap.val * q
  let P' := Fintype.piFinset (fun _ : Fin C.digitRank => Finset.Icc (-(B : ℤ)) (B : ℤ))
  have hP : P ⊆ P' := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    apply Fintype.mem_piFinset.mpr
    intro l
    apply Finset.mem_Icc.mpr
    have hform (i : Fin D) : |C.descriptorDigitCarryBasis l i| ≤ (C.gap.val : ℤ) := by
      obtain ⟨j, hj | hj⟩ := C.descriptorDigitCarryBasis_spec.2.2 l
      · rw [hj]
        exact hb j j.property i
      · rw [hj]
        exact DigitRank.shiftOneInt_abs_le _ (hb j j.property) i
    have he' (i : Fin D) : |e i| ≤ (q : ℤ) :=
      abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp he i))
    have hd := DigitRank.integer_dot_product_abs_le _ e hform he'
    rw [abs_le] at hd
    simpa [digitProjection, B] using hd
  have hP' : P'.card = (2 * D * C.gap.val * q + 1) ^ C.digitRank := by
    have hint : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * D * C.gap.val * q + 1 := by
      rw [Int.card_Icc]
      have hn : 0 ≤ (B : ℤ) + 1 - -(B : ℤ) := by omega
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg hn]
      dsimp [B]
      ring
    simp [P', Fintype.card_piFinset, hint]
  refine ⟨O, ?_, hOP.trans ((Finset.card_le_card hP).trans hP'.le)⟩
  intro e he
  exact Finset.mem_image.mpr ⟨e, Fintype.mem_piFinset.mpr
    (fun i => Finset.mem_Icc.mpr (abs_le.mp (he i))), rfl⟩

theorem eval_descriptorTailForm (C : CollisionCarryDescriptor Label k D)
    (i : {i // i ∈ C.left}) (Y : Fin D → ℝ) :
    (C.descriptorTailForm i).eval
      (fun l => ∑ v, (C.descriptorDigitCarryBasis l v : ℝ) * Y v) =
      -2 * ∑ v, (C.delta i.val v : ℝ) * Y v := by
  have hc (j : Fin D) : ((C.delta i.val j : ℚ) : ℝ) =
      ∑ l, (C.descriptorDigitCarryCoefficients i l : ℝ) *
        (C.descriptorDigitCarryBasis l j : ℝ) := by
    exact_mod_cast C.descriptorDigitCarryCoefficients_spec i j
  have hd := DigitRank.real_dotProduct_eq_of_pointwise_coefficients
    C.descriptorDigitCarryBasis (fun j => (C.delta i.val j : ℚ))
    (fun l => (C.descriptorDigitCarryCoefficients i l : ℝ)) hc Y
  push_cast at hd
  simp only [descriptorTailForm, AffineForm.eval, add_zero, mul_assoc]
  rw [← Finset.mul_sum, hd]

/-- The global scalar budget stays polynomial in `q`; the residual budget
for the rank-dimensional forms no longer depends on `q`. -/
def certificateGlobalBudget (k D q : ℕ) : ℕ := D * q ^ 2 + q ^ 2 * D * k + 2 * (k + 1) + 5

def certificateParameterDomain (C : CollisionCarryDescriptor Label k D)
    (q : ℕ) (hleft : C.left.Nonempty) : Set ((Fin 3 → ℝ) × (Fin C.digitRank → ℝ)) :=
  {z | ∀ j,
    |(C.descriptorFixedCellGlobalForm q hleft j).eval z.1| ≤
      (certificateGlobalBudget k D q : ℝ) ∧
    |(C.descriptorFixedCellTailForm hleft j).eval z.2| ≤ ((2 * D * k : ℕ) : ℝ)}

theorem actual_certificate_parameters (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (hq : 2 ≤ q) (hodd : Odd q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (H : C.Realizes mesh (dilation := dilation) a d) (hleft : C.left.Nonempty) :
    let raw := fun j : Fin k => perturbationKey mesh q D dilation
      (a + (j.val : CyclicGroup q D) * d)
    ∃ e : Fin D → ℤ, (∀ i, |e i| ≤ (q : ℤ)) ∧
    ∃ z ∈ C.certificateParameterDomain q hleft, ∃ η : Fin C.gap.val → ℝ,
      (∀ c, |η c| ≤ 1) ∧
      ∀ j ∈ finiteWordResidueCollisionPositions (h := C.gap.val) raw,
        raw j = (C.boxes j, C.certificateOffset q hleft e j +
          ⌊(C.descriptorFixedCellGlobalForm q hleft j).eval z.1 +
            (C.descriptorFixedCellTailForm hleft j).eval z.2 +
            C.descriptorFixedCellSlope hleft j * η (C.descriptorFixedCellClass H.1 j)⌋) := by
  classical
  intro raw
  let n := a + C.anchor.val • d
  let Y := yRep q D dilation n
  let x : Fin 3 → ℝ := fun l =>
    if l.val = 0 then (q : ℝ) ^ 2 * ∑ t, (Y t) ^ 2
    else if l.val = 1 then (q : ℝ) ^ 2 * ∑ t, Y t * (C.numerator t).val
    else (q : ℝ) ^ 2 * ∑ t, (yRep q D dilation (C.gap.val • d) t) ^ 2
  let y : Fin C.digitRank → ℝ := fun l =>
    (q : ℝ) ^ 2 * ∑ t, Y t * (C.descriptorDigitCarryBasis l t : ℝ)
  obtain ⟨digits, hdigits, hY⟩ := yRep_has_coord_expansion (dilation := dilation)
    (by omega : 0 < q) hodd n
  let e : Fin D → ℤ := fun i => digits i.val
  have he (i : Fin D) : |e i| ≤ (q : ℤ) := by
    rw [abs_le]
    have hi := hdigits i.val
    dsimp [e]
    omega
  let F (i : Fin D) : ℝ := if i.val = 0 then 0 else
    DigitRank.coord (q : ℝ) (fun j => (digits j : ℝ)) (i.val - 1)
  have hF (i : Fin D) : |F i| ≤ 1 := by
    by_cases hi : i.val = 0
    · simp [F, hi]
    · simpa [F, hi] using coord_abs_le_one_of_balanced_digits hq digits hdigits (i.val - 1)
  let t : Fin C.digitRank → ℝ := fun l => ∑ v, (C.descriptorDigitCarryBasis l v : ℝ) * F v
  have htail (j : Fin k) :
      let i := C.canonicalLeftRepresentative hleft j
      (C.descriptorTailForm i).eval y =
        (C.certificateOffset q hleft e j : ℝ) + (C.descriptorTailForm i).eval t := by
    intro i
    have hy : y = fun l => ∑ v, (C.descriptorDigitCarryBasis l v : ℝ) * ((q : ℝ) ^ 2 * Y v) := by
      funext l
      simp only [y, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [hy, C.eval_descriptorTailForm, C.eval_descriptorTailForm]
    have hw := yRep_actual_digit_forms (dilation := dilation) (by omega : 0 < q)
      n digits hY (C.delta i.val)
    change (q : ℝ) ^ 2 * (∑ v, (C.delta i.val v : ℝ) * Y v) =
      (digitLead q (C.delta i.val) e : ℝ) + ∑ v, (C.delta i.val v : ℝ) * F v at hw
    have hs : (∑ v, (C.delta i.val v : ℝ) * ((q : ℝ) ^ 2 * Y v)) =
        (q : ℝ) ^ 2 * (∑ v, (C.delta i.val v : ℝ) * Y v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [hs, hw]
    change _ = ((-2 * digitLead q (C.delta i.val) e : ℤ) : ℝ) + _
    push_cast
    ring
  have hdom := C.realized_descriptorClass_parameters_mem_domain mesh a d (by omega) hsmall halpha H hleft
  change (x, y) ∈ C.descriptorFixedCellParameterDomain q hleft at hdom
  have hdom' : (x, t) ∈ C.certificateParameterDomain q hleft := by
    intro j
    constructor
    · refine (hdom j).1.trans ?_
      exact_mod_cast (show D * q ^ 2 + q ^ 2 * D * C.gap.val + 2 * (k / C.gap.val + 1) + 5 ≤
          certificateGlobalBudget k D q from by unfold certificateGlobalBudget; gcongr <;>
            first | exact C.gap.isLt.le | exact Nat.div_le_self _ _)
    · by_cases hclass : ∃ i ∈ C.left, C.classStart i = C.classStart j
      · let i := C.canonicalLeftRepresentative hleft j
        have hi := (C.anchored_carry_identity mesh a d H hleft).1 i.val i.property
        simp only [descriptorFixedCellTailForm, dif_pos hclass]
        rw [C.eval_descriptorTailForm i F, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
        have hsum : |∑ v, (C.delta i.val v : ℝ) * F v| ≤ (D : ℝ) * k := by
          calc
            _ ≤ ∑ v, |(C.delta i.val v : ℝ) * F v| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin D, (k : ℝ) := by
              apply Finset.sum_le_sum
              intro v _
              rw [abs_mul]
              have hv : |(C.delta i.val v : ℝ)| ≤ (C.gap.val : ℝ) := by exact_mod_cast hi v
              exact (mul_le_of_le_one_right (abs_nonneg _) (hF v)).trans
                (hv.trans (by exact_mod_cast C.gap.isLt.le))
            _ = _ := by simp
        push_cast
        linarith
      · simp [descriptorFixedCellTailForm, hclass, AffineForm.eval]
        positivity
  obtain ⟨forms, _, hforms, chosen, global, tail, η, hη, hkey⟩ :=
    C.realized_residueCollision_literalKey_formula mesh a d (by omega) hsmall halpha H hleft
  let encoded (i : Fin k) := Finset.univ.filter fun j : Fin k => raw j = raw i
  have henc : residueCollisionPositions (h := C.gap.val) encoded =
      finiteWordResidueCollisionPositions (h := C.gap.val) raw :=
    residueCollisionPositions_fiberEncoding_eq raw
  have hEq (i j : Fin k) : encoded i = encoded j ↔ raw i = raw j := by
    constructor
    · intro h
      have hi : i ∈ encoded i := by simp [encoded]
      rw [h] at hi
      simpa [encoded] using hi
    · intro h
      simp [encoded, h]
  have hm : C.Marks encoded := CollisionCarryDescriptor.Marks.of_key_eq_iff C raw encoded hEq H.2.2.2.2.2.2
  have hr (i j : Fin k) (h : encoded i = encoded j) :
      i.val % C.gap.val = j.val % C.gap.val :=
    C.same_key_same_gap_residue mesh raw (fun j => (H.2.2.1 j).symm) a d H i j ((hEq i j).mp h)
  refine ⟨e, he, (x, t), hdom', η, hη, ?_⟩
  intro j hj
  have hc := C.residueCollisionPosition_classStart_eq encoded hm H.1 hr (henc.symm ▸ hj)
  obtain ⟨hchosen, _, _, _, _, hg, ht, hk⟩ := hkey j hj
  rw [hforms, hg, ht, hchosen] at hk
  change raw j = (C.boxes j, ⌊(C.descriptorGlobalForm q (C.canonicalLeftRepresentative hleft j) j).eval x +
      (C.descriptorTailForm (C.canonicalLeftRepresentative hleft j)).eval y +
      (C.classOffset (C.canonicalLeftRepresentative hleft j).val + (j.val / C.gap.val : ℕ)) *
      η (C.descriptorFixedCellClass H.1 j)⌋) at hk
  simp only [descriptorFixedCellGlobalForm, descriptorFixedCellTailForm,
    descriptorFixedCellSlope, dif_pos hc]
  rw [hk, htail]
  congr 1
  rw [add_comm (C.certificateOffset q hleft e j), ← Int.floor_add_intCast]
  congr 1
  ring

/-- For one descriptor, a single finite family covers all subsets of
collision-residue positions over all starts and steps realizing it. The
modulus-sized rank contribution is confined to the integer projection cells. -/
theorem exists_certificateKeyset_family (mesh : AdaptiveMesh) {q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D)
    (hq : 2 ≤ q) (hodd : Odd q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D) :
    ∃ W : Finset (Finset ((Fin D → mesh.Label) × ℤ)),
      (∀ a d : CyclicGroup q D, C.Realizes mesh (dilation := dilation) a d →
        ∀ S : Finset (Fin k),
        let raw := fun j : Fin k => perturbationKey mesh q D dilation
          (a + (j.val : CyclicGroup q D) * d)
        S ⊆ finiteWordResidueCollisionPositions (h := C.gap.val) raw → S.image raw ∈ W) ∧
      W.card ≤ (2 * D * C.gap.val * q + 1) ^ C.digitRank *
        fixedCellBandBudget k C.digitRank (certificateGlobalBudget k D q) (2 * D * k) := by
  classical
  by_cases hex : ∃ a d : CyclicGroup q D, C.Realizes mesh (dilation := dilation) a d
  · obtain ⟨a₀, d₀, H₀⟩ := hex
    have hgap : 0 < C.gap.val := H₀.1
    have hleft : C.left.Nonempty := H₀.2.2.2.2.2.2.1
    obtain ⟨O, hO, hOcard⟩ := C.exists_certificateOffset_family q hleft
      (C.anchored_carry_identity mesh a₀ d₀ H₀ hleft).1
    let cls := C.descriptorFixedCellClass hgap
    let global := C.descriptorFixedCellGlobalForm q hleft
    let tail := C.descriptorFixedCellTailForm hleft
    let A := C.certificateParameterDomain q hleft
    let b := C.descriptorFixedCellSlope hleft
    have hw (o : Fin k → ℤ) := exists_fixedCell_literalKeyset_family C.gap.isLt.le
      C.boxes o global tail A b cls (fun _ => rfl)
      (C.realized_descriptorFixedCell_slope_bounds mesh a₀ d₀ H₀ hleft)
      (fun z hz j => (hz j).1) (fun z hz j => (hz j).2)
    choose U hU hUcard using hw
    refine ⟨O.biUnion U, ?_, ?_⟩
    · intro a d H S raw hS
      obtain ⟨e, he, z, hz, η, hη, hkey⟩ :=
        C.actual_certificate_parameters mesh a d hq hodd hsmall halpha H hleft
      apply Finset.mem_biUnion.mpr
      refine ⟨C.certificateOffset q hleft e, hO e he, ?_⟩
      convert hU (C.certificateOffset q hleft e) z hz η hη S using 1
      exact Finset.image_congr (fun j hj => hkey j (hS hj))
    · exact (Finset.card_biUnion_le_card_mul O U _ (fun o _ => hUcard o)).trans
        (Nat.mul_le_mul_right _ hOcard)
  · refine ⟨∅, ?_, by simp⟩
    intro a d H
    exact (hex ⟨a, d, H⟩).elim

end CollisionCarryDescriptor

/-- Uniform upper bound on the size of the start-free descriptor family. -/
def certificateDescriptorBudget (k D L : ℕ) : ℕ :=
  (k ^ (D + 1) * ((16 * (3 * k ^ 2 * L + 1) ^ 6) *
    (16 * (k * (2 * k) + 1) ^ 6)) ^ D) * (2 ^ k * 2 ^ k)

/-- Start-free cost of a single descriptor at split rank `ρ`, after charging
one extra modulus digit for the possible kernel of the truncated shift. -/
def certificateSplitBudget (k D q ρ : ℕ) : ℕ :=
  q ^ (ρ + 1) * ((2 * D * k + 1) ^ D *
    fixedCellBandBudget k D (CollisionCarryDescriptor.certificateGlobalBudget k D q) (2 * D * k))

theorem fixedCellBandBudget_rank_mono {k r D B C : ℕ} (hr : r ≤ D) :
    fixedCellBandBudget k r B C ≤ fixedCellBandBudget k D B C := by
  unfold fixedCellBandBudget
  gcongr <;> omega

theorem descriptor_certificate_budget_le {Label : Type*} {k D q : ℕ}
    (hq : 1 ≤ q) (C : CollisionCarryDescriptor Label k D) :
    (2 * D * C.gap.val * q + 1) ^ C.digitRank *
      fixedCellBandBudget k C.digitRank (CollisionCarryDescriptor.certificateGlobalBudget k D q)
        (2 * D * k) ≤ certificateSplitBudget k D q C.splitDigitRank := by
  obtain ⟨_, hr, hD⟩ := C.certificate_rank_bounds
  have hb : 2 * D * C.gap.val * q + 1 ≤ q * (2 * D * k + 1) := by
    calc
      _ ≤ 2 * D * k * q + q := Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ C.gap.isLt.le)) hq
      _ = _ := by ring
  have hp := Nat.pow_le_pow_left hb C.digitRank
  rw [mul_pow] at hp
  unfold certificateSplitBudget
  calc
    _ ≤ (q ^ C.digitRank * (2 * D * k + 1) ^ C.digitRank) * _ :=
      Nat.mul_le_mul_right _ hp
    _ ≤ (q ^ (C.splitDigitRank + 1) * (2 * D * k + 1) ^ D) * _ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right hq hr)
        (Nat.pow_le_pow_right (by omega) hD))
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (fixedCellBandBudget_rank_mono hD)

/-- For any common finite descriptor family, collect all literal collision
certificates realized by its members of split rank `ρ`. The result can
be used with the same `F` as a separate count of progression fibers. -/
theorem exists_certificateKeyset_rank_family (mesh : AdaptiveMesh) {k D q dilation ρ : ℕ}
    (hq : 2 ≤ q) (hodd : Odd q) (hsmall : 4 * (k : ℝ) * mesh.H < 1)
    (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D)
    (F : Finset (CollisionCarryDescriptor mesh.Label k D)) :
    ∃ W : Finset (Finset ((Fin D → mesh.Label) × ℤ)),
      W.card ≤ F.card * certificateSplitBudget k D q ρ ∧
      ∀ C ∈ F, C.splitDigitRank = ρ →
        ∀ a d : CyclicGroup q D, C.Realizes mesh (dilation := dilation) a d →
        ∀ S : Finset (Fin k),
          let raw := fun j : Fin k => perturbationKey mesh q D dilation
            (a + (j.val : CyclicGroup q D) * d)
          S ⊆ finiteWordResidueCollisionPositions (h := C.gap.val) raw → S.image raw ∈ W := by
  classical
  have hW (C : CollisionCarryDescriptor mesh.Label k D) :=
    C.exists_certificateKeyset_family (dilation := dilation) mesh hq hodd hsmall halpha
  choose U hU hcard using hW
  let E := F.filter fun C => C.splitDigitRank = ρ
  refine ⟨E.biUnion U, ?_, ?_⟩
  · apply (Finset.card_biUnion_le_card_mul E U _ ?_).trans
      (Nat.mul_le_mul_right _ (Finset.card_filter_le ..))
    intro C hC
    have hr := (Finset.mem_filter.mp hC).2
    rw [← hr]
    exact (hcard C).trans (descriptor_certificate_budget_le (by omega) C)
  · intro C hC hr a d H S raw hS
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hr⟩, hU C a d H S hS⟩

/-- Start-free rank-stratified cover of actual repeated-key progressions.
The descriptor witnessing a progression also fixes the residue modulus and
rank used to place each of its collision certificates in the cover. -/
theorem exists_repeatedKey_certificateKeyset_rank_families (mesh : AdaptiveMesh)
    {k D q dilation : ℕ} (hq : 2 ≤ q) (hodd : Odd q)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1) (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D) :
    ∃ F : Finset (CollisionCarryDescriptor mesh.Label k D),
    ∃ W : Fin (D + 1) → Finset (Finset ((Fin D → mesh.Label) × ℤ)),
      F.card ≤ certificateDescriptorBudget k D (Fintype.card mesh.Label) ∧
      (∀ ρ, (W ρ).card ≤ certificateDescriptorBudget k D (Fintype.card mesh.Label) *
        certificateSplitBudget k D q ρ.val) ∧
      ∀ a d : CyclicGroup q D,
        let raw := fun j : Fin k => perturbationKey mesh q D dilation
          (a + (j.val : CyclicGroup q D) * d)
        (∃ i j : Fin k, i.val < j.val ∧ raw i = raw j) →
        ∃ C ∈ F, ∃ ρ : Fin (D + 1), C.splitDigitRank = ρ.val ∧
          C.Realizes mesh (dilation := dilation) a d ∧
          ∀ S : Finset (Fin k),
            S ⊆ finiteWordResidueCollisionPositions (h := C.gap.val) raw → S.image raw ∈ W ρ := by
  obtain ⟨F, hF, hfcard⟩ := exists_collisionCarryDescriptor_family mesh (dilation := dilation)
    (by omega : 0 < q) hsmall halpha
  have hW (ρ : Fin (D + 1)) := exists_certificateKeyset_rank_family (ρ := ρ.val)
    (dilation := dilation) mesh hq hodd hsmall halpha F
  choose W hwcard hcover using hW
  refine ⟨F, W, hfcard, fun ρ => (hwcard ρ).trans (Nat.mul_le_mul_right _ hfcard), ?_⟩
  intro a d raw hrep
  obtain ⟨C, hC, H⟩ := hF a d hrep
  obtain ⟨hle, _, hD⟩ := C.certificate_rank_bounds
  let ρ : Fin (D + 1) := ⟨C.splitDigitRank, Nat.lt_succ_of_le (hle.trans hD)⟩
  exact ⟨C, hC, ρ, rfl, H, hcover ρ C hC rfl a d H⟩

theorem smallQuadratic_le_pow_four {k : ℕ} (hk : 2 ≤ k) :
    2 * k * k + 1 ≤ k ^ 4 := by
  have hk2 : 4 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
  have hmul := Nat.mul_le_mul_right (k ^ 2) hk2
  nlinarith

theorem descriptorBudget_le {k D L : ℕ} (hk : 2 ≤ k) (hL : L ≤ k ^ 4) :
    certificateDescriptorBudget k D L ≤ k ^ (81 * D + 1) * 4 ^ k := by
  have h1 : 3 * k ^ 2 * L + 1 ≤ k ^ 8 := calc
    _ ≤ 3 * k ^ 2 * k ^ 4 + 1 := by gcongr
    _ ≤ 4 * k ^ 6 := by nlinarith [Nat.one_le_pow 6 k (by omega : 0 < k)]
    _ ≤ k ^ 2 * k ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2)
    _ = _ := by ring
  have h2 : k * (2 * k) + 1 ≤ k ^ 4 := by
    calc
      _ = 2 * k * k + 1 := by ring
      _ ≤ _ := smallQuadratic_le_pow_four hk
  have h16 : 16 ≤ k ^ 4 := Nat.pow_le_pow_left hk 4
  unfold certificateDescriptorBudget
  calc
    _ ≤ k ^ (D + 1) * ((k ^ 4 * (k ^ 8) ^ 6) * (k ^ 4 * (k ^ 4) ^ 6)) ^ D *
        (2 ^ k * 2 ^ k) := by gcongr
    _ = _ := by
      rw [← mul_pow (2 : ℕ) 2 k, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add,
        ← pow_mul, ← pow_add]
      congr 2
      omega

theorem fixedCellBandBudget_le {k D q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hD : D ≤ k) :
    fixedCellBandBudget k D (CollisionCarryDescriptor.certificateGlobalBudget k D q) (2 * D * k) ≤
      q ^ 16 * (k ^ (42 * D + 253) * 512 ^ k) := by
  let B := CollisionCarryDescriptor.certificateGlobalBudget k D q
  have hB : B ≤ 11 * q ^ 2 * k ^ 2 := by
    unfold B CollisionCarryDescriptor.certificateGlobalBudget
    calc
      _ ≤ k * q ^ 2 + q ^ 2 * k * k + 2 * (k + 1) + 5 := by gcongr
      _ ≤ q ^ 2 * k ^ 2 + q ^ 2 * k ^ 2 + 9 * q ^ 2 * k ^ 2 := by
        have hq' := Nat.one_le_pow 2 q (by omega : 0 < q)
        nlinarith [Nat.mul_le_mul_right (9 * k ^ 2) hq',
          Nat.mul_le_mul_left (q ^ 2) (show k ≤ k ^ 2 by nlinarith)]
      _ = _ := by ring
  have h0 : k * (2 * B) + 1 ≤ q ^ 2 * k ^ 8 := calc
    _ ≤ k * (2 * (11 * q ^ 2 * k ^ 2)) + 1 := by gcongr
    _ ≤ 23 * q ^ 2 * k ^ 3 := by
      nlinarith [Nat.mul_le_mul (Nat.one_le_pow 2 q (by omega : 0 < q))
        (Nat.one_le_pow 3 k (by omega : 0 < k))]
    _ ≤ k ^ 5 * q ^ 2 * k ^ 3 := by
      have : 23 ≤ k ^ 5 := (by decide : 23 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hk 5)
      gcongr
    _ = _ := by ring
  have h1 : k * (2 * (2 * D * k + 1)) + 1 ≤ k ^ 6 := calc
    _ ≤ k * (2 * (2 * k * k + 1)) + 1 := by gcongr
    _ ≤ 7 * k ^ 3 := by nlinarith
    _ ≤ k ^ 3 * k ^ 3 := by
      have : 7 ≤ k ^ 3 := (by decide : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hk 3)
      gcongr
    _ = _ := by ring
  have h2 : (2 * k * (2 * (k + 1) + 5)) ^ 2 + 1 ≤ k ^ 15 := by
    have ht : 2 * k * (2 * (k + 1) + 5) ≤ k ^ 7 := calc
      _ ≤ 18 * k ^ 2 := by nlinarith
      _ ≤ k ^ 5 * k ^ 2 := by
        have : 18 ≤ k ^ 5 := (by decide : 18 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hk 5)
        gcongr
      _ = _ := by ring
    calc
      _ ≤ (k ^ 7) ^ 2 + 1 := by gcongr
      _ ≤ 2 * (k ^ 7) ^ 2 := by
        nlinarith [Nat.one_le_pow 2 (k ^ 7) (by positivity : 0 < k ^ 7)]
      _ ≤ k * (k ^ 7) ^ 2 := by gcongr
      _ = _ := by ring
  have hcap : 3 + D + 2 ≤ k ^ 4 := calc
    _ ≤ 6 * k := by omega
    _ ≤ k ^ 3 * k := by
      have : 6 ≤ k ^ 3 := (by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hk 3)
      gcongr
    _ = _ := by ring
  have h25 : 25 ≤ k ^ 5 := (by decide : 25 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hk 5)
  have h0' : k * (2 * CollisionCarryDescriptor.certificateGlobalBudget k D q) + 1 ≤
      q ^ 2 * k ^ 8 := h0
  unfold fixedCellBandBudget
  calc
    _ ≤ (k ^ 5 * (q ^ 2 * k ^ 8) ^ 8) *
        ((k ^ 4) ^ 2 * (k ^ 6) ^ (2 * (3 + D + 1))) *
        ((k ^ 4) ^ 2 * (k ^ 15) ^ (2 * (3 + D + 1)) * 512 ^ k) := by
      gcongr
    _ = _ := by
      simp only [mul_pow, ← pow_mul]
      calc
        _ = q ^ 16 * ((k ^ 5 * k ^ 64 * k ^ 8 * k ^ (6 * (2 * (3 + D + 1))) *
            k ^ 8 * k ^ (15 * (2 * (3 + D + 1)))) * 512 ^ k) := by ring
        _ = _ := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
          congr 3
          omega

/-- A single explicit bound of scale `q^ρ exp(O(log q + D log k + k))`.
The assumptions used to simplify the exact count are only `2 ≤ k`, `1 ≤ q`,
`D ≤ k` and a polynomial bound on the mesh alphabet. -/
theorem certificateRankBudget_le {k D L q ρ : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hD : D ≤ k) (hL : L ≤ k ^ 4) :
    certificateDescriptorBudget k D L * certificateSplitBudget k D q ρ ≤
      q ^ ρ * (q ^ 17 * (k ^ (300 * (D + 1)) * 2048 ^ k)) := by
  have hp : 2 * D * k + 1 ≤ k ^ 4 := calc
    _ ≤ 2 * k * k + 1 := by gcongr
    _ ≤ _ := smallQuadratic_le_pow_four hk
  unfold certificateSplitBudget
  calc
    _ ≤ (k ^ (81 * D + 1) * 4 ^ k) * (q ^ (ρ + 1) * ((k ^ 4) ^ D *
        (q ^ 16 * (k ^ (42 * D + 253) * 512 ^ k)))) := by
      gcongr
      · exact descriptorBudget_le hk hL
      · exact fixedCellBandBudget_le hk hq hD
    _ = q ^ ρ * (q ^ 17 * (k ^ (127 * D + 254) * 2048 ^ k)) := by
      rw [pow_succ q ρ, ← pow_mul]
      have hpow : (4 : ℕ) ^ k * 512 ^ k = 2048 ^ k := by rw [← mul_pow]; rfl
      calc
        _ = q ^ ρ * ((q * q ^ 16) * ((k ^ (81 * D + 1) * k ^ (4 * D) *
            k ^ (42 * D + 253)) * (4 ^ k * 512 ^ k))) := by ring
        _ = _ := by
          have he : 81 * D + 1 + 4 * D + (42 * D + 253) = 127 * D + 254 := by omega
          rw [hpow, show q * q ^ 16 = q ^ 17 from (pow_succ' q 16).symm, ← pow_add, ← pow_add, he]
    _ ≤ _ := by
      gcongr <;> omega

/-- Every subset of a position-image is itself a position-image from the same
allowed positions. This allows the count to be used directly on a literal
rich certificate without choosing one distinguished representative per key. -/
theorem exists_image_eq_of_subset_image {Key : Type*} [DecidableEq Key] {k : ℕ}
    (raw : Fin k → Key) (J : Finset (Fin k)) (K : Finset Key)
    (hK : K ⊆ J.image raw) : ∃ S ⊆ J, S.image raw = K := by
  refine ⟨J.filter fun j => raw j ∈ K, Finset.filter_subset _ _, ?_⟩
  ext u
  constructor
  · rintro hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hj).2
  · intro hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hK hu)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hu⟩, rfl⟩

/-- Every literal rich certificate supported on the actual collision keys
of an actual repeated-key progression belongs to a common family whose size
at split rank `ρ` is at most `q^ρ * q^17 * k^(300(D+1)) * 2048^k`.
No start, step, or outer-color word is encoded in the family. -/
theorem exists_repeatedKey_certificateKeyset_rank_families_q_power (mesh : AdaptiveMesh)
    {k D q dilation : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) (hodd : Odd q) (hD : D ≤ k)
    (hlabel : Fintype.card mesh.Label ≤ k ^ 4)
    (hsmall : 4 * (k : ℝ) * mesh.H < 1) (halpha : mesh.alpha ≤ 1 / (q : ℝ) ^ D) :
    ∃ F : Finset (CollisionCarryDescriptor mesh.Label k D),
    ∃ W : Fin (D + 1) → Finset (Finset ((Fin D → mesh.Label) × ℤ)),
      F.card ≤ certificateDescriptorBudget k D (Fintype.card mesh.Label) ∧
      (∀ ρ, (W ρ).card ≤ q ^ ρ.val * (q ^ 17 * (k ^ (300 * (D + 1)) * 2048 ^ k))) ∧
      ∀ a d : CyclicGroup q D,
        let raw := fun j : Fin k => perturbationKey mesh q D dilation
          (a + (j.val : CyclicGroup q D) * d)
        (∃ i j : Fin k, i.val < j.val ∧ raw i = raw j) →
        ∃ C ∈ F, ∃ ρ : Fin (D + 1), C.splitDigitRank = ρ.val ∧
          C.Realizes mesh (dilation := dilation) a d ∧
          ∀ K : Finset ((Fin D → mesh.Label) × ℤ),
            K ⊆ (finiteWordResidueCollisionPositions (h := C.gap.val) raw).image raw → K ∈ W ρ := by
  obtain ⟨F, W, hF, hW, hcover⟩ := exists_repeatedKey_certificateKeyset_rank_families
    (dilation := dilation) mesh hq hodd hsmall halpha
  refine ⟨F, W, hF, fun ρ => (hW ρ).trans (certificateRankBudget_le hk (by omega) hD hlabel), ?_⟩
  intro a d raw hrep
  obtain ⟨C, hC, ρ, hr, H, hcert⟩ := hcover a d hrep
  refine ⟨C, hC, ρ, hr, H, ?_⟩
  intro K hK
  obtain ⟨S, hS, rfl⟩ := exists_image_eq_of_subset_image raw _ K hK
  exact hcert S hS

/-- Convert the actual rich split's finite-image certificate to literal
keys supported on the descriptor's collision-residue positions. This only
uses preservation of key equality by `finiteKeyOf`. -/
theorem finiteCertificate_image_subset_literalCollisionKeys {Key : Type*} [DecidableEq Key]
    {k h : ℕ} (raw : Fin k → Key)
    (σ : SparsePerturbation.Signature (FiniteKeyImage raw) k)
    (hkey : ∀ i, (σ i).2 = finiteKeyOf raw i) (b : Bool)
    (K : Finset (FiniteKeyImage raw))
    (hK : K ⊆ collisionOppositeKeys σ b (collisionPositionKeys σ
      (residueCollisionPositions (h := h) (fun i => (σ i).2)))) :
    K.image Subtype.val ⊆ (finiteWordResidueCollisionPositions (h := h) raw).image raw := by
  classical
  have hEq (i j : Fin k) : (σ i).2 = (σ j).2 ↔ raw i = raw j := by
    rw [hkey i, hkey j]
    exact Subtype.ext_iff
  have hrep : repeatedKeyPositions (fun i => (σ i).2) = finiteWordRepeatedKeyPositions raw := by
    ext i
    simp only [repeatedKeyPositions, finiteWordRepeatedKeyPositions,
      Finset.mem_filter, Finset.mem_univ, true_and, hEq]
  have hJ : residueCollisionPositions (h := h) (fun i => (σ i).2) =
      finiteWordResidueCollisionPositions (h := h) raw := by
    simp only [residueCollisionPositions, repeatedKeyResidues,
      finiteWordResidueCollisionPositions, hrep]
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  have hv' := (Finset.mem_filter.mp (hK hv)).2
  obtain ⟨j, hj, hval⟩ := Finset.mem_image.mp hv'
  refine Finset.mem_image.mpr ⟨j, hJ ▸ hj, ?_⟩
  rw [← hval, hkey j]
  rfl

/-- With the box-return gcd used by the actual split, its finite-image
certificate has the literal support required by the realizing descriptor's
rank family. -/
theorem CollisionCarryDescriptor.actual_finiteCertificate_literal_support
    (mesh : AdaptiveMesh) {k D q dilation : ℕ}
    (C : CollisionCarryDescriptor mesh.Label k D) (a d : CyclicGroup q D)
    (H : C.Realizes mesh (dilation := dilation) a d) :
    let raw := fun j : Fin k => perturbationKey mesh q D dilation
      (a + (j.val : CyclicGroup q D) * d)
    ∀ (σ : SparsePerturbation.Signature (FiniteKeyImage raw) k)
      (_hkey : ∀ i, (σ i).2 = finiteKeyOf raw i) (b : Bool)
      (K : Finset (FiniteKeyImage raw)),
      K ⊆ collisionOppositeKeys σ b (collisionPositionKeys σ
        (residueCollisionPositions (h := Finset.univ.gcd (fun p : Fin k × Fin k =>
          if p.1.val ≤ p.2.val ∧ (raw p.1).1 = (raw p.2).1
          then p.2.val - p.1.val else 0)) (fun i => (σ i).2))) →
      K.image Subtype.val ⊆ (finiteWordResidueCollisionPositions (h := C.gap.val) raw).image raw := by
  intro raw σ hkey b K hK
  have hgap := C.gap_eq_first_coordinate_collision_gcd mesh raw
    (fun j => (H.2.2.1 j).symm) a d H
  rw [← hgap] at hK
  exact finiteCertificate_image_subset_literalCollisionKeys raw σ hkey b K hK

/-- Specialize the certificate count to the actual one-ninth prime-power
mesh. The alphabet bound is an eventual property of this mesh; the modulus
and smallness hypotheses of the geometric count are derived here. -/
theorem OneNinthPrimeScale.exists_repeatedKey_certificateKeyset_rank_families
    {k : ℕ} (s : OneNinthPrimeScale k) (hk : 4 < k) (hD : s.D ≤ k)
    (hlabel : Fintype.card s.mesh.Label ≤ k ^ 4) :
    ∃ F : Finset (CollisionCarryDescriptor s.mesh.Label k s.D),
    ∃ W : Fin (s.D + 1) → Finset (Finset ((Fin s.D → s.mesh.Label) × ℤ)),
      F.card ≤ certificateDescriptorBudget k s.D (Fintype.card s.mesh.Label) ∧
      (∀ ρ, (W ρ).card ≤ s.q ^ ρ.val * (s.q ^ 17 * (k ^ (300 * (s.D + 1)) * 2048 ^ k))) ∧
      ∀ a d : CyclicGroup s.q s.D,
        let raw := fun j : Fin k => perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k)
          (a + (j.val : CyclicGroup s.q s.D) * d)
        (∃ i j : Fin k, i.val < j.val ∧ raw i = raw j) →
        ∃ C ∈ F, ∃ ρ : Fin (s.D + 1), C.splitDigitRank = ρ.val ∧
          C.Realizes s.mesh (dilation := oneNinthSourceDilation k) a d ∧
          ∀ K : Finset ((Fin s.D → s.mesh.Label) × ℤ),
            K ⊆ (finiteWordResidueCollisionPositions (h := C.gap.val) raw).image raw → K ∈ W ρ := by
  have hmesh : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hkR : (4 : ℝ) < k := by exact_mod_cast hk
  have hsmall : 4 * (k : ℝ) * s.mesh.H < 1 := by
    rw [hmesh, show 4 * (k : ℝ) * (1 / (k : ℝ) ^ 2) = 4 / k by field_simp]
    exact (div_lt_one (by positivity)).mpr hkR
  have hq : (1 : ℝ) ≤ s.q := by exact_mod_cast (by have := s.two_le; omega : 1 ≤ s.q)
  have hpow : (s.q : ℝ) ^ s.D ≤ (s.q : ℝ) ^ (s.D + 1) :=
    pow_le_pow_right₀ hq (Nat.le_succ _)
  have halpha : s.mesh.alpha ≤ 1 / (s.q : ℝ) ^ s.D := by
    simpa [OneNinthPrimeScale.mesh] using one_div_le_one_div_of_le (by positivity) hpow
  exact exists_repeatedKey_certificateKeyset_rank_families_q_power s.mesh
    (by omega) s.two_le s.q_odd hD hlabel hsmall halpha

end OAI.QuantitativeVanDerWaerden


