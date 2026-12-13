-- Prove2me | Definitions.hex_46.hex_43.Def_VSubmissionRecordCoordinatePivot
-- name    : VSubmissionRecordCoordinatePivot
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:20:40.598057+00:00
-- url     : https://prove2.me/theorems/46436960-c3da-5693-b55a-0de74aecf23e
-- title:
--   Van der Waerden module Submission.Record.CoordinatePivot
-- statement:
--   Module `Submission.Record.CoordinatePivot` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_a9.hex_f9.Def_VSubmissionRecordDigitRank
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden.DigitRank

/-- For an independent family of `r` vectors in `ℚ^D`, some `r` ambient
coordinates already distinguish all linear combinations. This is the finite
pivot-coordinate fact needed in the rank-dependent progression count. -/
theorem exists_coordinate_pivot_set {r D : ℕ}
    (u : Fin r → Fin D → ℚ) (hu : LinearIndependent ℚ u) :
    ∃ J : Finset (Fin D), J.card = r ∧
      Submodule.span ℚ ((fun i : Fin D =>
        (fun j : Fin r => u j i)) '' (J : Set (Fin D))) = ⊤ := by
  classical
  let A : Matrix (Fin r) (Fin D) ℚ := fun j i => u j i
  have hrow : LinearIndependent ℚ A.row := by
    change LinearIndependent ℚ (fun j : Fin r => fun i : Fin D => A j i)
    simpa [A] using hu
  have hrank : A.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hdim := (linearIndependent_iff_card_eq_finrank_span.mp hrow)
    simpa [Set.finrank] using hdim.symm
  have hcolrank : Module.finrank ℚ
      (Submodule.span ℚ (Set.range A.col)) = r := by
    rw [← Matrix.rank_eq_finrank_span_cols, hrank]
  obtain ⟨T, hTsub, hTcard, hTspan, _hTind⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range A.col)
  have hTcard' : T.card = r := by simpa [hcolrank] using hTcard
  let chooseIndex : {v // v ∈ T} → Fin D := fun v =>
    Classical.choose (hTsub v.2)
  have hchoose : ∀ v : {v // v ∈ T}, A.col (chooseIndex v) = v.1 := by
    intro v
    exact Classical.choose_spec (hTsub v.2)
  have hchooseInj : Function.Injective chooseIndex := by
    intro v w hvw
    apply Subtype.ext
    calc
      v.1 = A.col (chooseIndex v) := (hchoose v).symm
      _ = A.col (chooseIndex w) := by rw [hvw]
      _ = w.1 := hchoose w
  let J : Finset (Fin D) := T.attach.image chooseIndex
  have hJcard : J.card = T.card := by
    change (T.attach.image chooseIndex).card = T.card
    rw [Finset.card_image_of_injective _ hchooseInj, Finset.card_attach]
  have hcoltop : Submodule.span ℚ (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hcolrank]
    simp
  have hTtop : Submodule.span ℚ (T : Set (Fin r → ℚ)) = ⊤ :=
    hTspan.trans hcoltop
  have hTsubsetSelected : (T : Set (Fin r → ℚ)) ⊆
      (fun i : Fin D => A.col i) '' (J : Set (Fin D)) := by
    intro v hv
    refine ⟨chooseIndex ⟨v, hv⟩, ?_, hchoose ⟨v, hv⟩⟩
    exact Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩
  have hJspan : Submodule.span ℚ
      ((fun i : Fin D => A.col i) '' (J : Set (Fin D))) = ⊤ := by
    apply le_antisymm
    · exact le_top
    · calc
        ⊤ = Submodule.span ℚ (T : Set (Fin r → ℚ)) := hTtop.symm
        _ ≤ Submodule.span ℚ
          ((fun i : Fin D => A.col i) '' (J : Set (Fin D))) :=
            Submodule.span_mono hTsubsetSelected
  refine ⟨J, ?_, ?_⟩
  · rw [hJcard, hTcard']
  · change Submodule.span ℚ
      ((fun i : Fin D => A.col i) '' (J : Set (Fin D))) = ⊤
    exact hJspan

/-- The pivot-coordinate set from `exists_coordinate_pivot_set` gives an
injective encoding of vectors in the span by their selected coordinates. -/
theorem coordinate_pivot_injective {r D : ℕ}
    (u : Fin r → Fin D → ℚ) (hu : LinearIndependent ℚ u) :
    ∃ J : Finset (Fin D), J.card = r ∧
      ∀ x y : Fin r → ℚ,
        (∀ i ∈ J, (∑ j, x j * u j i) = ∑ j, y j * u j i) → x = y := by
  obtain ⟨J, hJcard, hspan⟩ := exists_coordinate_pivot_set u hu
  refine ⟨J, hJcard, ?_⟩
  intro x y hxy
  let f : (Fin r → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => ∑ j, (x j - y j) * v j
      map_add' := by
        intro v w
        simp [Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro a v
        simp [Finset.mul_sum, mul_assoc, mul_comm] }
  have hfcols : ∀ i ∈ J, f (fun j => u j i) = 0 := by
    intro i hi
    change (∑ j, (x j - y j) * u j i) = 0
    have hsum : (∑ j, (x j - y j) * u j i) =
        (∑ j, x j * u j i) - ∑ j, y j * u j i := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [hsum]
    exact sub_eq_zero.mpr (hxy i hi)
  have hfspan : ∀ v ∈ Submodule.span ℚ
      ((fun i : Fin D => fun j : Fin r => u j i) '' (J : Set (Fin D))), f v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
        rcases hz with ⟨i, hi, rfl⟩
        exact hfcols i hi
    | zero => simp [f]
    | add z w hz hw ihz ihw => simp [ihz, ihw]
    | smul a z hz ih => simp [ih]
  have hfzero : ∀ v : Fin r → ℚ, f v = 0 := by
    intro v
    apply hfspan v
    rw [hspan]
    exact Submodule.mem_top
  have hdiff : x - y = 0 := by
    funext j
    have h := hfzero (Pi.single j 1)
    simpa [f, Pi.single_apply] using h
  ext j
  have hj := congrFun hdiff j
  exact sub_eq_zero.mp hj

/-- Every finite-dimensional rational subspace of a digit space has a set of
exactly `finrank` coordinates that determines its vectors. This turns the
pivot lemma into the projection injection needed for rank-based integer-code
counts. -/
theorem exists_finrank_coordinate_injection {D : ℕ}
    (V : Submodule ℚ (Fin D → ℚ)) :
    ∃ J : Finset (Fin D), J.card = Module.finrank ℚ V ∧
      ∀ v w : V, (∀ i ∈ J, v.1 i = w.1 i) → v = w := by
  classical
  let r := Module.finrank ℚ V
  let b : Module.Basis (Fin r) ℚ V := Module.finBasisOfFinrankEq ℚ V rfl
  let u : Fin r → Fin D → ℚ := fun j => (b j).1
  have hu : LinearIndependent ℚ u := by
    simpa [u, Function.comp_def] using
      b.linearIndependent.map' (Submodule.subtype V) (by simp)
  obtain ⟨J, hJcard, hcoords⟩ := coordinate_pivot_injective u hu
  refine ⟨J, ?_, ?_⟩
  · simpa [r] using hJcard
  · intro v w hcoordsVW
    have hreprV : (v.1 : Fin D → ℚ) = fun i =>
        ∑ j : Fin r, (b.repr v j) * (b j).1 i := by
      funext i
      have hsum := congrArg (fun z : V => z.1 i) (b.sum_repr v)
      calc
        v.1 i = (∑ j : Fin r, b.repr v j • b j).1 i := hsum.symm
        _ = ∑ j : Fin r, (b.repr v j) * (b j).1 i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finset.sum_apply]
    have hreprW : (w.1 : Fin D → ℚ) = fun i =>
        ∑ j : Fin r, (b.repr w j) * (b j).1 i := by
      funext i
      have hsum := congrArg (fun z : V => z.1 i) (b.sum_repr w)
      calc
        w.1 i = (∑ j : Fin r, b.repr w j • b j).1 i := hsum.symm
        _ = ∑ j : Fin r, (b.repr w j) * (b j).1 i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finset.sum_apply]
    have hcoef : (fun j : Fin r => b.repr v j) =
        (fun j : Fin r => b.repr w j) := by
      apply hcoords
      intro i hi
      rw [← congrFun hreprV i, ← congrFun hreprW i]
      exact hcoordsVW i hi
    have hrepr : b.repr v = b.repr w := by
      ext j
      exact congrFun hcoef j
    exact b.repr.injective hrepr

/-- Integer points in a rational subspace with bounded coordinates are counted
by the number of bounded codes in its dimension. The coordinate pivot lemma
provides an injective projection onto exactly `finrank` coordinates. -/
theorem ncard_bounded_integer_points_in_subspace {D B : ℕ}
    (V : Submodule ℚ (Fin D → ℚ)) :
    Set.ncard {z : Fin D → ℤ |
      (∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) ∧
        (fun i => (z i : ℚ)) ∈ V} ≤
      (2 * B + 1) ^ Module.finrank ℚ V := by
  classical
  let r := Module.finrank ℚ V
  obtain ⟨J, hJcard, hJdet⟩ := exists_finrank_coordinate_injection V
  let e : {i : Fin D // i ∈ J} ≃ Fin r :=
    (Fintype.equivFin {i : Fin D // i ∈ J}).trans
      (Equiv.cast (congrArg Fin (by simpa [r] using hJcard)) )
  let encode : (Fin D → ℤ) → Fin r → ℤ :=
    fun z j => z (e.symm j).1
  have hinj : ∀ z (hz : z ∈ {z : Fin D → ℤ |
      (∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) ∧
        (fun i => (z i : ℚ)) ∈ V}),
      ∀ w (hw : w ∈ {z : Fin D → ℤ |
      (∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) ∧
        (fun i => (z i : ℚ)) ∈ V}),
      encode z = encode w → z = w := by
    intro z hz w hw hcode
    have hrat : (⟨(fun i => (z i : ℚ)), hz.2⟩ : V) =
        ⟨(fun i => (w i : ℚ)), hw.2⟩ := by
      apply hJdet
      intro i hi
      have hc := congrFun hcode (e ⟨i, hi⟩)

      simpa [encode] using congrArg (fun a : ℤ => (a : ℚ)) hc
    have hcast : (fun i => (z i : ℚ)) = fun i => (w i : ℚ) :=
      congrArg Subtype.val hrat
    funext i
    exact Int.cast_injective (congrFun hcast i)
  have hbound : ∀ z ∈ {z : Fin D → ℤ |
      (∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) ∧
        (fun i => (z i : ℚ)) ∈ V},
      ∀ j, -(B : ℤ) ≤ encode z j ∧ encode z j ≤ B := by
    intro z hz j
    exact hz.1 (e.symm j).1
  simpa [r] using ncard_le_boundedIntegerCode_of_injOn r B _ encode hinj hbound

set_option linter.style.haveILetI false
/-- The set of integer functions with bounded coordinates is finite. -/
theorem boundedIntegerPoints_finite (D B : ℕ) :
    Set.Finite {z : Fin D → ℤ | ∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B} := by
  classical
  let I : Set ℤ := Set.Icc (-(B : ℤ)) (B : ℤ)
  have hIfinite : I.Finite := Set.finite_Icc _ _
  have hIfintype : Fintype I := hIfinite.fintype
  letI := hIfintype
  let C : Set (Fin D → ℤ) := {z | ∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B}
  let enc : Set.Elem C → (Fin D → I) := fun z i => ⟨z.1 i, z.2 i⟩
  have henc : Function.Injective enc := by
    intro z w h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have hfiniteElem : Finite (Set.Elem C) := Finite.of_injective enc henc
  letI := hfiniteElem
  exact Set.finite_coe_iff.mp hfiniteElem

/-- A bounded finite family of integer vectors is counted by the dimension of
its rational span, rather than by the ambient coordinate count. This is the
rank-adaptive counting interface for carry-difference vectors. -/
theorem ncard_integer_range_le_span_rank {D J B : ℕ}
    (f : Fin J → Fin D → ℤ)
    (hbound : ∀ j i, -(B : ℤ) ≤ f j i ∧ f j i ≤ B) :
    Set.ncard (Set.range f) ≤
      (2 * B + 1) ^ Module.finrank ℚ
        (Submodule.span ℚ (Set.range fun j : Fin J => fun i => (f j i : ℚ))) := by
  classical
  let V : Submodule ℚ (Fin D → ℚ) :=
    Submodule.span ℚ (Set.range fun j : Fin J => fun i => (f j i : ℚ))
  let A : Set (Fin D → ℤ) := {z | (∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) ∧
    (fun i => (z i : ℚ)) ∈ V}
  have hAfinite : A.Finite := (boundedIntegerPoints_finite D B).subset
    (by intro z hz; exact hz.1)
  letI : Finite (Set.Elem A) := Set.finite_coe_iff.mpr hAfinite
  have hle : Set.ncard (Set.range f) ≤ Set.ncard A := by
    apply Set.ncard_le_ncard_of_injOn (fun z => z)
    · intro z hz
      rcases Set.mem_range.mp hz with ⟨j, rfl⟩
      constructor
      · exact hbound j
      · apply Submodule.subset_span
        exact ⟨j, rfl⟩
    · intro z hz w hw hzw
      exact hzw
  have hcount := ncard_bounded_integer_points_in_subspace (B := B) V
  simpa [V] using hle.trans hcount

/-- A fiber of `r` independent rational forms contains at most the number of
bounded integer points in their common kernel after translation by one point. -/
theorem ncard_bounded_integer_form_fiber {r D B : ℕ}
    (u : Fin r → Fin D → ℚ) (_hu : LinearIndependent ℚ u)
    (c : Fin r → ℚ) :
    Set.ncard {z : Fin D → ℤ |
      (∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) ∧
        ∀ j, (∑ i, (z i : ℚ) * u j i) = c j} ≤
      (4 * B + 1) ^ Module.finrank ℚ
        (LinearMap.ker (Matrix.mulVecLin (fun j i => u j i : Matrix (Fin r) (Fin D) ℚ))) := by
  classical
  let A : Matrix (Fin r) (Fin D) ℚ := fun j i => u j i
  let P : Set (Fin D → ℤ) := {z |
    (∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) ∧
      ∀ j, (∑ i, (z i : ℚ) * u j i) = c j}
  let K : Set (Fin D → ℤ) := {z |
    (∀ i, -(2 * B : ℤ) ≤ z i ∧ z i ≤ 2 * B) ∧
      (fun i => (z i : ℚ)) ∈ LinearMap.ker A.mulVecLin}
  have hKfinite : K.Finite :=
    (boundedIntegerPoints_finite D (2 * B)).subset (by
      intro z hz
      exact hz.1)
  letI : Finite (Set.Elem K) := Set.finite_coe_iff.mpr hKfinite
  by_cases hP : P.Nonempty
  · let z₀ := Classical.choose hP
    have hz₀ : z₀ ∈ P := Classical.choose_spec hP
    have hle : Set.ncard P ≤ Set.ncard K := by
      apply Set.ncard_le_ncard_of_injOn (fun z => z - z₀)
      · intro z hz
        refine ⟨?_, ?_⟩
        · intro i
          have hzi := (hz.1 i)
          have hz0i := (hz₀.1 i)
          constructor <;> dsimp <;> omega
        · change A.mulVec (fun i => ((z i - z₀ i : ℤ) : ℚ)) = 0
          ext j
          change (∑ i, A j i * ((z i - z₀ i : ℤ) : ℚ)) = 0
          have hzj : (∑ i, A j i * (z i : ℚ)) = c j := by
            simpa [A, mul_comm] using hz.2 j
          have hz₀j : (∑ i, A j i * (z₀ i : ℚ)) = c j := by
            simpa [A, mul_comm] using hz₀.2 j
          calc
            _ = (∑ i, A j i * (z i : ℚ)) -
                ∑ i, A j i * (z₀ i : ℚ) := by
                  simp only [Int.cast_sub]
                  calc
                    _ = ∑ i, (A j i * (z i : ℚ) - A j i * (z₀ i : ℚ)) := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      ring
                    _ = (∑ i, A j i * (z i : ℚ)) -
                        ∑ i, A j i * (z₀ i : ℚ) := by
                      rw [Finset.sum_sub_distrib]
            _ = 0 := by rw [hzj, hz₀j, sub_self]
      · intro z hz w hw hzw
        funext i
        have hi := congrFun hzw i
        dsimp at hi
        omega
    have hKbound := ncard_bounded_integer_points_in_subspace
      (LinearMap.ker A.mulVecLin) (B := 2 * B)
    have hcoef : 2 * (2 * B) + 1 = 4 * B + 1 := by omega
    have hKbound' : Set.ncard K ≤ (4 * B + 1) ^
        Module.finrank ℚ (LinearMap.ker A.mulVecLin) := by
      simpa [K, hcoef] using hKbound
    have hresult := hle.trans hKbound'
    simpa [P, A] using hresult
  · have hPempty : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hP
    simp [hPempty, P]

/-- Count finite certificates encoded injectively as bounded integer points
of a rational subspace, using exactly the subspace dimension many coordinates. -/
theorem card_le_bounded_subspace_codes {α : Type*} [DecidableEq α]
    (certificates : Finset α) {D B : ℕ}
    (V : Submodule ℚ (Fin D → ℚ))
    (code : α → Fin D → ℤ)
    (hinj : ∀ x ∈ certificates, ∀ y ∈ certificates,
      code x = code y → x = y)
    (hbound : ∀ x ∈ certificates, ∀ i,
      -(B : ℤ) ≤ code x i ∧ code x i ≤ B)
    (hsubspace : ∀ x ∈ certificates, (fun i => (code x i : ℚ)) ∈ V) :
    certificates.card ≤ (2 * B + 1) ^ Module.finrank ℚ V := by
  classical
  let r := Module.finrank ℚ V
  obtain ⟨J, hJcard, hJdet⟩ := exists_finrank_coordinate_injection V
  let e : {i : Fin D // i ∈ J} ≃ Fin r :=
    (Fintype.equivFin {i : Fin D // i ∈ J}).trans
      (Equiv.cast (congrArg Fin (by simpa [r] using hJcard)))
  let encode : α → Fin r → ℤ := fun x j => code x (e.symm j).1
  have hinj' : ∀ x ∈ (certificates : Set α),
      ∀ y ∈ (certificates : Set α), encode x = encode y → x = y := by
    intro x hx y hy hxy
    have hr : (⟨(fun i => (code x i : ℚ)), hsubspace x hx⟩ : V) =
        ⟨(fun i => (code y i : ℚ)), hsubspace y hy⟩ := by
      apply hJdet
      intro j hj
      have hc := congrFun hxy (e ⟨j, hj⟩)
      have heq : code x j = code y j := by simpa [encode] using hc
      exact congrArg (fun z : ℤ => (z : ℚ)) heq
    have hfun := congrArg Subtype.val hr
    apply hinj x hx y hy
    funext i
    exact Int.cast_injective (congrFun hfun i)
  have hbound' : ∀ x ∈ (certificates : Set α), ∀ j,
      -(B : ℤ) ≤ encode x j ∧ encode x j ≤ B := by
    intro x hx j
    exact hbound x hx (e.symm j).1
  have hcard := ncard_le_boundedIntegerCode_of_injOn r B
      (certificates : Set α) encode hinj' hbound'
  have hcoercion : Set.ncard (certificates : Set α) = certificates.card := by simp
  rw [hcoercion] at hcard
  simpa [r] using hcard

/-- The common kernel of `r` independent rational coordinate forms has
codimension exactly `r`, the linear-algebra dimension needed for the rank
saving in progression counts. -/
theorem finrank_ker_of_independent_coordinate_forms {r D : ℕ}
    (u : Fin r → Fin D → ℚ) (hu : LinearIndependent ℚ u) :
    Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin
      (fun j i => u j i : Matrix (Fin r) (Fin D) ℚ))) + r = D := by
  classical
  let A : Matrix (Fin r) (Fin D) ℚ := fun j i => u j i
  have hrow : LinearIndependent ℚ A.row := by
    change LinearIndependent ℚ (fun j : Fin r => fun i : Fin D => A j i)
    simpa [A] using hu
  have hrank : A.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hdim := (linearIndependent_iff_card_eq_finrank_span.mp hrow)
    simpa [Set.finrank] using hdim.symm
  have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hmap : Matrix.toLin (Pi.basisFun ℚ (Fin D))
      (Pi.basisFun ℚ (Fin r)) A = A.mulVecLin := by
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
  have hrange : Module.finrank ℚ (LinearMap.range A.mulVecLin) = r := by
    calc
      _ = Module.finrank ℚ (LinearMap.range
          (Matrix.toLin (Pi.basisFun ℚ (Fin D)) (Pi.basisFun ℚ (Fin r)) A)) := by
            rw [hmap]
      _ = A.rank := (Matrix.rank_eq_finrank_range_toLin A
        (Pi.basisFun ℚ (Fin r)) (Pi.basisFun ℚ (Fin D))).symm
      _ = r := hrank
  have hdomain : Module.finrank ℚ (Fin D → ℚ) = D := by simp
  rw [hrange, hdomain] at hnull
  change Module.finrank ℚ (LinearMap.ker A.mulVecLin) + r = D
  omega

/-- The values of `r` independent forms together with `D-r` suitable
coordinate values determine a vector in `ℚ^D`. This is the explicit pivot
encoding behind the step-count saving in the source's rank lemma. -/
theorem coordinate_forms_and_kernel_pivots_injective {r D : ℕ}
    (u : Fin r → Fin D → ℚ) (hu : LinearIndependent ℚ u) :
    ∃ J : Finset (Fin D), J.card = D - r ∧
      ∀ x y : Fin D → ℚ,
        (∀ j, (∑ i, x i * u j i) = ∑ i, y i * u j i) →
        (∀ i ∈ J, x i = y i) → x = y := by
  classical
  let A : Matrix (Fin r) (Fin D) ℚ := fun j i => u j i
  let V : Submodule ℚ (Fin D → ℚ) := LinearMap.ker A.mulVecLin
  obtain ⟨J, hJcard, hJdet⟩ := exists_finrank_coordinate_injection V
  have hdim := finrank_ker_of_independent_coordinate_forms u hu
  have hdimV : Module.finrank ℚ V + r = D := by simpa [V, A] using hdim
  have hJcard' : J.card = D - r := by
    rw [hJcard]
    omega
  refine ⟨J, hJcard', ?_⟩
  intro x y hforms hcoords
  have hdiffV : x - y ∈ V := by
    change A.mulVec (x - y) = 0
    ext j
    change (∑ i, A j i * (x i - y i)) = 0
    have hsplit : (∑ i, A j i * (x i - y i)) =
        (∑ i, x i * u j i) - ∑ i, y i * u j i := by
      calc
        _ = ∑ i, (x i * u j i - y i * u j i) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [A]
          ring
        _ = (∑ i, x i * u j i) - ∑ i, y i * u j i := by
          rw [Finset.sum_sub_distrib]
    rw [hsplit, hforms j, sub_self]
  have hzero : ∀ i ∈ J, (x - y) i = 0 := by
    intro i hi
    rw [Pi.sub_apply, hcoords i hi, sub_self]
  have hsubtype := hJdet ⟨x - y, hdiffV⟩ 0 hzero
  have hxy : x - y = 0 := congrArg Subtype.val hsubtype
  funext i
  have hi := congrFun hxy i
  exact sub_eq_zero.mp hi

/-- For independent forms, each affine fiber of bounded integer vectors has
at most `(2B+1)^(D-r)` points: the `D-r` kernel pivots already inject the
fiber, without enlarging the coordinate box by translating it. -/
theorem ncard_bounded_integer_form_fiber_rank {r D B : ℕ}
    (u : Fin r → Fin D → ℚ) (hu : LinearIndependent ℚ u)
    (c : Fin r → ℚ) :
    Set.ncard {z : Fin D → ℤ |
      (∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) ∧
        ∀ j, (∑ i, (z i : ℚ) * u j i) = c j} ≤ (2 * B + 1) ^ (D - r) := by
  classical
  let P : Set (Fin D → ℤ) := {z |
    (∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) ∧
      ∀ j, (∑ i, (z i : ℚ) * u j i) = c j}
  obtain ⟨J, hJcard, hJdet⟩ := coordinate_forms_and_kernel_pivots_injective u hu
  let n := D - r
  have hJcard' : J.card = n := by simpa [n] using hJcard
  let e : {i : Fin D // i ∈ J} ≃ Fin n :=
    (Fintype.equivFin {i : Fin D // i ∈ J}).trans
      (Equiv.cast (congrArg Fin (by simpa using hJcard')))
  let encode : (Fin D → ℤ) → Fin n → ℤ := fun z j => z (e.symm j).1
  have hinj : ∀ z ∈ P, ∀ w ∈ P, encode z = encode w → z = w := by
    intro z hz w hw hzw
    have hcoord : ∀ i ∈ J, (z i : ℚ) = (w i : ℚ) := by
      intro i hi
      have hc := congrFun hzw (e ⟨i, hi⟩)
      have hzi : z i = w i := by simpa [encode] using hc
      exact congrArg (fun a : ℤ => (a : ℚ)) hzi
    have hforms : ∀ j, (∑ i, (z i : ℚ) * u j i) =
        ∑ i, (w i : ℚ) * u j i := by
      intro j
      rw [hz.2 j, hw.2 j]
    have hcast : (fun i => (z i : ℚ)) = fun i => (w i : ℚ) :=
      hJdet (fun i => (z i : ℚ)) (fun i => (w i : ℚ)) hforms hcoord
    funext i
    exact Int.cast_injective (congrFun hcast i)
  have hbound : ∀ z ∈ P, ∀ j,
      -(B : ℤ) ≤ encode z j ∧ encode z j ≤ B := by
    intro z hz j
    exact hz.1 (e.symm j).1
  simpa [P, n] using ncard_le_boundedIntegerCode_of_injOn n B P encode hinj hbound

/-- A finite family of objects injectively coded by bounded integer vectors,
with fixed values of `r` independent forms, has the rank-saving cardinality
bound. This is the interface needed to apply the fiber estimate to actual
progression data once its carry code is constructed. -/
theorem card_le_bounded_integer_form_fiber_rank {α : Type*} [DecidableEq α]
    (S : Finset α) {r D B : ℕ} (u : Fin r → Fin D → ℚ)
    (hu : LinearIndependent ℚ u) (c : Fin r → ℚ)
    (code : α → Fin D → ℤ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, code x = code y → x = y)
    (hbound : ∀ x ∈ S, ∀ i,
      -(B : ℤ) ≤ code x i ∧ code x i ≤ B)
    (hforms : ∀ x ∈ S, ∀ j,
      (∑ i, (code x i : ℚ) * u j i) = c j) :
    S.card ≤ (2 * B + 1) ^ (D - r) := by
  classical
  let fiber : Set (Fin D → ℤ) := {z |
    (∀ i, -(B : ℤ) ≤ z i ∧ z i ≤ B) ∧
      ∀ j, (∑ i, (z i : ℚ) * u j i) = c j}
  have hfiberFinite : fiber.Finite :=
    (boundedIntegerPoints_finite D B).subset (by
      intro z hz
      exact hz.1)
  letI : Finite (Set.Elem fiber) := Set.finite_coe_iff.mpr hfiberFinite
  have hle : Set.ncard (S : Set α) ≤ Set.ncard fiber := by
    apply Set.ncard_le_ncard_of_injOn code
    · intro x hx
      exact ⟨hbound x hx, hforms x hx⟩
    · intro x hx y hy hxy
      exact hinj x hx y hy hxy
  have hcard : Set.ncard (S : Set α) = S.card := by simp
  calc
    S.card = Set.ncard (S : Set α) := hcard.symm
    _ ≤ Set.ncard fiber := hle
    _ ≤ (2 * B + 1) ^ (D - r) := by
      simpa [fiber] using ncard_bounded_integer_form_fiber_rank u hu c

/-- Count a finite family with anchor-dependent affine form values: each anchor
contributes at most one rank-saving fiber. This separates the anchored data
budget from the free `D-r` integer coordinates in the progression count. -/
theorem card_le_anchored_bounded_integer_form_fibers {α ι : Type*}
    [DecidableEq α] [DecidableEq ι] (S : Finset α) (anchors : Finset ι)
    (anchor : α → ι) {r D B : ℕ} (u : Fin r → Fin D → ℚ)
    (hu : LinearIndependent ℚ u) (formValue : ι → Fin r → ℚ)
    (code : α → Fin D → ℤ)
    (hanchor : ∀ x ∈ S, anchor x ∈ anchors)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, code x = code y → x = y)
    (hbound : ∀ x ∈ S, ∀ i,
      -(B : ℤ) ≤ code x i ∧ code x i ≤ B)
    (hforms : ∀ x ∈ S, ∀ j,
      (∑ i, (code x i : ℚ) * u j i) = formValue (anchor x) j) :
    S.card ≤ anchors.card * (2 * B + 1) ^ (D - r) := by
  classical
  let Q := (2 * B + 1) ^ (D - r)
  have hfiber (a : ι) : (S.filter fun x => anchor x = a).card ≤ Q := by
    apply card_le_bounded_integer_form_fiber_rank
      (S.filter fun x => anchor x = a) u hu (formValue a) code
    · intro x hx y hy hxy
      exact hinj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    · intro x hx i
      exact hbound x (Finset.mem_filter.mp hx).1 i
    · intro x hx j
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hxa : anchor x = a := (Finset.mem_filter.mp hx).2
      simpa [hxa] using hforms x hxS j
  have hMaps : (S : Set α).MapsTo anchor (anchors : Set ι) := by
    intro x hx
    exact hanchor x hx
  rw [Finset.card_eq_sum_card_fiberwise hMaps]
  calc
    _ ≤ ∑ a ∈ anchors, Q := by
      apply Finset.sum_le_sum
      intro a ha
      exact hfiber a
    _ = anchors.card * Q := by simp [Q]

/-- An anchor-dependent finite window for each of `r` independent rational
forms pays the anchor count, `M^r` possible offsets, and only the complementary
`D-r` free bounded integer coordinates. -/
theorem card_le_anchored_integer_form_windows
    {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (S : Finset α) (anchors : Finset ι) (anchor : α → ι)
    {r D B M : ℕ} (u : Fin r → Fin D → ℚ)
    (hu : LinearIndependent ℚ u) (hM : 0 < M)
    (base : ι → Fin r → ℚ) (code : α → Fin D → ℤ)
    (hanchor : ∀ x ∈ S, anchor x ∈ anchors)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, code x = code y → x = y)
    (hbound : ∀ x ∈ S, ∀ i,
      -(B : ℤ) ≤ code x i ∧ code x i ≤ B)
    (hwindow : ∀ x ∈ S, ∀ j, ∃ n : Fin M,
      (∑ i, (code x i : ℚ) * u j i) = base (anchor x) j + (n.val : ℚ)) :
    S.card ≤ anchors.card * M ^ r * (2 * B + 1) ^ (D - r) := by
  classical
  let offset : α → (Fin r → Fin M) := fun x j =>
    if hx : x ∈ S then Classical.choose (hwindow x hx j) else ⟨0, hM⟩
  let combinedAnchor : α → ι × (Fin r → Fin M) := fun x =>
    (anchor x, offset x)
  let anchors' : Finset (ι × (Fin r → Fin M)) := anchors ×ˢ Finset.univ
  let formValue : (ι × (Fin r → Fin M)) → Fin r → ℚ := fun a j =>
    base a.1 j + (a.2 j).val
  have hanchor' : ∀ x ∈ S, combinedAnchor x ∈ anchors' := by
    intro x hx
    exact Finset.mem_product.mpr ⟨hanchor x hx, Finset.mem_univ _⟩
  have hforms : ∀ x ∈ S, ∀ j,
      (∑ i, (code x i : ℚ) * u j i) = formValue (combinedAnchor x) j := by
    intro x hx j
    have hchosen := Classical.choose_spec (hwindow x hx j)
    simpa [formValue, combinedAnchor, offset, hx] using hchosen
  have hcount := card_le_anchored_bounded_integer_form_fibers
    S anchors' combinedAnchor u hu formValue code hanchor' hinj hbound hforms
  have hcard : anchors'.card = anchors.card * M ^ r := by
    simp [anchors']
  calc
    S.card ≤ anchors'.card * (2 * B + 1) ^ (D - r) := hcount
    _ = anchors.card * M ^ r * (2 * B + 1) ^ (D - r) := by rw [hcard]

/-- If each of `r` independent rational forms takes only `M` prescribed
values on a bounded integer code, then the code family pays only `M^r`
choices for those form values and retains the complementary `D-r` free
integer coordinates. -/
theorem card_le_finite_integer_form_windows
    {α : Type*} [DecidableEq α] (S : Finset α) {r D B M : ℕ}
    (u : Fin r → Fin D → ℚ) (hu : LinearIndependent ℚ u)
    (hM : 0 < M) (base : Fin r → ℚ) (code : α → Fin D → ℤ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, code x = code y → x = y)
    (hbound : ∀ x ∈ S, ∀ i,
      -(B : ℤ) ≤ code x i ∧ code x i ≤ B)
    (hwindow : ∀ x ∈ S, ∀ j, ∃ n : Fin M,
      (∑ i, (code x i : ℚ) * u j i) = base j + (n.val : ℚ)) :
    S.card ≤ M ^ r * (2 * B + 1) ^ (D - r) := by
  classical
  let anchor : α → (Fin r → Fin M) := fun x j =>
    if hx : x ∈ S then Classical.choose (hwindow x hx j) else ⟨0, hM⟩
  let formValue : (Fin r → Fin M) → Fin r → ℚ := fun a j =>
    base j + (a j).val
  have hanchor : ∀ x ∈ S, anchor x ∈ (Finset.univ : Finset (Fin r → Fin M)) := by
    intro x hx
    simp
  have hforms : ∀ x ∈ S, ∀ j,
      (∑ i, (code x i : ℚ) * u j i) = formValue (anchor x) j := by
    intro x hx j
    have hchosen := Classical.choose_spec (hwindow x hx j)
    simpa [formValue, anchor, hx] using hchosen
  have hcount := card_le_anchored_bounded_integer_form_fibers
    S Finset.univ anchor u hu formValue code hanchor hinj hbound hforms
  have hcard : (Finset.univ : Finset (Fin r → Fin M)).card = M ^ r := by
    simp
  simpa [hcard] using hcount

/-- An integer projection whose real expansion has an error below three and
whose residual is below one lies in the nine-point window around its anchor.
This is the arithmetic step turning the source return expansion into the
finite windows used by the digit-rank count. -/
theorem integer_centered_within_four_of_real_error
    (X q A B : ℤ) (E : ℝ)
    (herror : |((X - q * A - B : ℤ) : ℝ) - E| < 3)
    (hresidual : |E| < 1) :
    X - q * A - B ∈ Set.Icc (-4 : ℤ) 4 := by
  have hdecomp : ((X - q * A - B : ℤ) : ℝ) =
      (((X - q * A - B : ℤ) : ℝ) - E) + E := by ring
  have hreal : |((X - q * A - B : ℤ) : ℝ)| < 4 := by
    calc
      _ = |(((X - q * A - B : ℤ) : ℝ) - E) + E| := congrArg abs hdecomp
      _ ≤ |((X - q * A - B : ℤ) : ℝ) - E| + |E| := abs_add_le _ _
      _ < 4 := by nlinarith [herror, hresidual]
  have hint : |X - q * A - B| < 4 := by exact_mod_cast hreal
  have hbounds := abs_lt.mp hint
  rw [Set.mem_Icc]
  constructor <;> omega

/-- Re-express the centered nine-point integer interval as a `Fin 9` offset,
ready to instantiate the finite-window counting lemmas. -/
theorem integer_mem_centered_nine_window_iff_fin9 (z : ℤ) :
    z ∈ Set.Icc (-4 : ℤ) 4 ↔ ∃ n : Fin 9, z = (n.val : ℤ) - 4 := by
  constructor
  · intro hz
    rw [Set.mem_Icc] at hz
    obtain ⟨hzlo, hzhi⟩ := hz
    have hz0 : 0 ≤ z + 4 := by omega
    have hn : ((z + 4).toNat : ℤ) = z + 4 := Int.toNat_of_nonneg hz0
    refine ⟨⟨(z + 4).toNat, ?_⟩, ?_⟩
    · omega
    · rw [hn]
      ring
  · rintro ⟨n, rfl⟩
    rw [Set.mem_Icc]
    constructor <;> have := n.isLt <;> omega

/-- The integer interval from an anchor through eight above it is exactly a
base plus a `Fin 9` offset, matching the counting theorem's window shape. -/
theorem integer_mem_shifted_nine_window_iff_fin9 (base value : ℤ) :
    value ∈ Set.Icc base (base + 8) ↔
      ∃ n : Fin 9, value = base + (n.val : ℤ) := by
  constructor
  · intro hv
    rw [Set.mem_Icc] at hv
    have hc : value - base - 4 ∈ Set.Icc (-4 : ℤ) 4 := by
      rw [Set.mem_Icc]
      constructor <;> omega
    obtain ⟨n, hn⟩ :=
      (integer_mem_centered_nine_window_iff_fin9 (value - base - 4)).mp hc
    refine ⟨n, ?_⟩
    omega
  · rintro ⟨n, rfl⟩
    rw [Set.mem_Icc]
    constructor <;> have := n.isLt <;> omega

/-- Directly package the source-style real error and residual as the anchored
`Fin 9` value required by `card_le_anchored_integer_form_windows`. -/
theorem integer_projection_has_anchored_fin9_window
    (X q A B : ℤ) (E : ℝ)
    (herror : |((X - q * A - B : ℤ) : ℝ) - E| < 3)
    (hresidual : |E| < 1) :
    ∃ n : Fin 9, B = X - q * A - 4 + (n.val : ℤ) := by
  have hz := integer_centered_within_four_of_real_error X q A B E herror hresidual
  have hB : B ∈ Set.Icc (X - q * A - 4) (X - q * A + 4) := by
    rw [Set.mem_Icc]
    rw [Set.mem_Icc] at hz
    constructor <;> omega
  have hB' : B ∈ Set.Icc (X - q * A - 4) (X - q * A - 4 + 8) := by
    have hEq : X - q * A - 4 + 8 = X - q * A + 4 := by omega
    rw [hEq]
    exact hB
  exact (integer_mem_shifted_nine_window_iff_fin9 (X - q * A - 4) B).mp hB'

/-- A coefficient form of size at most the return gap, paired with the
source-sized balanced digits, has second projection strictly below `q/8`.
The scale assumptions are stated separately so this estimate can be applied
to each actual shifted carry form, whose return gap satisfies `h ≤ k`. -/
theorem integer_form_second_projection_lt_q_eighth
    {D h k q : ℕ} (forms digits : Fin D → ℤ)
    (hforms : ∀ i, |forms i| ≤ (h : ℤ))
    (hdigits : ∀ i, |(digits i : ℝ)| ≤
      2 * ((q : ℝ) + 1) / (k : ℝ) ^ 2)
    (hgap : h ≤ k) (hdim : 32 * D < k)
    (hk : 0 < k) (hq : 0 < q) :
    |∑ i : Fin D, (forms i : ℝ) * (digits i : ℝ)| < (q : ℝ) / 8 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hgapR : (h : ℝ) ≤ k := by exact_mod_cast hgap
  have hdimR : 32 * (D : ℝ) < k := by exact_mod_cast hdim
  have hsum := Finset.abs_sum_le_sum_abs
    (s := Finset.univ) (f := fun i : Fin D => (forms i : ℝ) * (digits i : ℝ))
  have hbound : |∑ i : Fin D, (forms i : ℝ) * (digits i : ℝ)| ≤
      (D : ℝ) * (h : ℝ) * (2 * ((q : ℝ) + 1) / (k : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ i ∈ Finset.univ,
          |(forms i : ℝ) * (digits i : ℝ)| := by simpa using hsum
      _ ≤ ∑ _i : Fin D,
          (h : ℝ) * (2 * ((q : ℝ) + 1) / (k : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        have hform : |(forms i : ℝ)| ≤ (h : ℝ) := by
          exact_mod_cast hforms i
        exact mul_le_mul hform (hdigits i) (abs_nonneg _) (by positivity)
      _ = _ := by simp [mul_assoc]
  have hcoarse : (D : ℝ) * (h : ℝ) *
      (2 * ((q : ℝ) + 1) / (k : ℝ) ^ 2) ≤
      2 * (D : ℝ) * ((q : ℝ) + 1) / k := by
    have hfrac : (h : ℝ) / k ≤ 1 := by
      rw [div_le_iff₀ hkR]
      nlinarith [hgapR]
    have hfactor : (D : ℝ) * ((q : ℝ) + 1) / k *
        (2 * (h : ℝ) / k) = (D : ℝ) * (h : ℝ) *
          (2 * ((q : ℝ) + 1) / k ^ 2) := by
      field_simp [ne_of_gt hkR]
    rw [← hfactor]
    calc
      (D : ℝ) * ((q : ℝ) + 1) / k * (2 * (h : ℝ) / k) ≤
          (D : ℝ) * ((q : ℝ) + 1) / k * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          2 * (h : ℝ) / k = 2 * ((h : ℝ) / k) := by ring
          _ ≤ 2 := by linarith [hfrac]
      _ = 2 * (D : ℝ) * ((q : ℝ) + 1) / k := by ring
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hratio : 2 * (D : ℝ) * ((q : ℝ) + 1) / k ≤
      4 * (D : ℝ) * q / k := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hkR)
    nlinarith [hqone]
  have hstrict : 4 * (D : ℝ) * q / k < q / 8 := by
    rw [div_lt_iff₀ hkR]
    have hmul := mul_lt_mul_of_pos_right hdimR hqR
    nlinarith [hmul]
  exact lt_of_le_of_lt (hbound.trans hcoarse |>.trans hratio) hstrict

/-- Under the source digit-size bound on the second projection, the first
projection is within half a unit of the integer nearest `X/q`. This is the
separate rounding step that makes its anchor discrete data rather than a
free `q`-way choice. -/
theorem integer_scaled_projection_in_half_window
    (X q A B : ℤ) (E : ℝ) (hq : 11 ≤ q)
    (herror : |((X - q * A - B : ℤ) : ℝ) - E| < 3)
    (hsecond : |(B : ℝ)| < (q : ℝ) / 8)
    (hresidual : |E| < 1) :
    |((X - q * A : ℤ) : ℝ)| < (q : ℝ) / 2 := by
  have hdecomp : ((X - q * A : ℤ) : ℝ) =
      (((X - q * A - B : ℤ) : ℝ) - E) + (B : ℝ) + E := by
    push_cast
    ring
  have hqreal : (11 : ℝ) ≤ q := by exact_mod_cast hq
  calc
    _ = |(((X - q * A - B : ℤ) : ℝ) - E) + (B : ℝ) + E| :=
      congrArg abs hdecomp
    _ ≤ |((X - q * A - B : ℤ) : ℝ) - E| + |(B : ℝ)| + |E| := by
      calc
        _ ≤ |(((X - q * A - B : ℤ) : ℝ) - E) + (B : ℝ)| + |E| := abs_add_le _ _
        _ ≤ (|((X - q * A - B : ℤ) : ℝ) - E| + |(B : ℝ)|) + |E| := by
          have habs : |((X - q * A - B : ℤ) : ℝ) - E + (B : ℝ)| ≤
              |((X - q * A - B : ℤ) : ℝ) - E| + |(B : ℝ)| := abs_add_le _ _
          exact add_le_add_left habs |E|
    _ < (q : ℝ) / 2 := by nlinarith [herror, hsecond, hresidual, hqreal]

/-- There is at most one integer first projection in the strict half-window
around a fixed anchor `X/q`. -/
theorem integer_half_window_projection_unique
    (X q A A' : ℤ) (hq : 0 < q)
    (hA : |((X - q * A : ℤ) : ℝ)| < (q : ℝ) / 2)
    (hA' : |((X - q * A' : ℤ) : ℝ)| < (q : ℝ) / 2) :
    A = A' := by
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  have hdiffCast : ((q * (A - A') : ℤ) : ℝ) =
      ((X - q * A' : ℤ) : ℝ) - ((X - q * A : ℤ) : ℝ) := by
    push_cast
    ring
  have hdiff : |((q * (A - A') : ℤ) : ℝ)| < q := by
    rw [hdiffCast]
    calc
      _ ≤ |((X - q * A' : ℤ) : ℝ)| + abs (-((X - q * A : ℤ) : ℝ)) := abs_add_le _ _
      _ = |((X - q * A' : ℤ) : ℝ)| + |((X - q * A : ℤ) : ℝ)| := by rw [abs_neg]
      _ < (q : ℝ) / 2 + (q : ℝ) / 2 := add_lt_add hA' hA
      _ = q := by ring
  have hprod : (q : ℝ) * |((A - A' : ℤ) : ℝ)| < q := by
    have hmul : |(q : ℝ) * ((A - A' : ℤ) : ℝ)| < q := by
      simpa only [Int.cast_mul] using hdiff
    rw [abs_mul, abs_of_pos hqreal] at hmul
    exact hmul
  have hquot : |((A - A' : ℤ) : ℝ)| < 1 := by
    by_contra hn
    have hn' : 1 ≤ |((A - A' : ℤ) : ℝ)| := by linarith
    have hprod' := mul_le_mul_of_nonneg_left hn' hqreal.le
    linarith
  have hint : |A - A'| < 1 := by exact_mod_cast hquot
  have hbds := abs_lt.mp hint
  have hz : A - A' = 0 := by omega
  omega

end OAI.QuantitativeVanDerWaerden.DigitRank


