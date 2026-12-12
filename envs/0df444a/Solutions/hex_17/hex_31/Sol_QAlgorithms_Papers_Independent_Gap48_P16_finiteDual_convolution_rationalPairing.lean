-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P16.finiteDual_convolution_rationalPairing
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:34:33.150062+00:00
-- url     : https://prove2.me/submissions/c9535c26-a3ca-450a-8acf-253b49527189

import Definitions.hex_84.hex_9c.Def_QAlgorithms_Papers_Independent_Gap48_P16

noncomputable section

universe u

open QAlgorithms.Papers.Independent.Gap48.P16
open scoped TensorProduct

namespace FiniteDualConvolutionProof

variable {R A P X Y : Type u} [CommRing R]
variable [AddCommGroup P] [Module R P] [AddCommGroup X] [Module R X]
variable [AddCommGroup Y] [Module R Y]

private def evalAt (i : P →ₗ[R] A → R) (a : A) : P →ₗ[R] R :=
  (LinearMap.proj a).comp i

private def contract (i : P →ₗ[R] A → R) (a : A) (X : Type u)
    [AddCommGroup X] [Module R X] : P ⊗[R] X →ₗ[R] X :=
  (TensorProduct.lid R X).toLinearMap.comp ((evalAt i a).rTensor X)

@[simp] private lemma contract_tmul (i : P →ₗ[R] A → R) (a : A) (p : P) (x : X) :
    contract i a X (p ⊗ₜ[R] x) = i p a • x := rfl

private lemma contract_lTensor (i : P →ₗ[R] A → R) (a : A) (f : X →ₗ[R] Y)
    (z : P ⊗[R] X) : contract i a Y (f.lTensor P z) = f (contract i a X z) := by
  have h : (contract i a Y).comp (f.lTensor P) = f.comp (contract i a X) := by
    apply TensorProduct.ext'
    intro p x
    simp
  exact LinearMap.congr_fun h z

private lemma contract_rTensor {Q : Type u} [AddCommGroup Q] [Module R Q]
    (i : Q →ₗ[R] A → R) (a : A) (f : P →ₗ[R] Q) (z : P ⊗[R] X) :
    contract i a X (f.rTensor X z) = contract (i.comp f) a X z := by
  have h : (contract i a X).comp (f.rTensor X) = contract (i.comp f) a X := by
    apply TensorProduct.ext'
    intro p x
    simp
  exact LinearMap.congr_fun h z

/-- The evaluations of finitely many functions span a finite submodule of a finite free module. -/
private lemma functions_reconstruct [IsNoetherianRing R] {n : ℕ} (f : Fin n → A → R) :
    ∃ (m : ℕ) (a : Fin m → A) (g : Fin m → A → R),
      ∀ k, f k = ∑ j, f k (a j) • g j := by
  classical
  let v (a : A) : Fin n → R := fun k ↦ f k a
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := R) (Set.range v)).mp (IsNoetherian.noetherian _)
  let e := s.equivFin.symm
  have hreps (j : Fin s.card) : ∃ a, v a = (e j).val := hs (e j).property
  choose a ha using hreps
  have hrange : Set.range (v ∘ a) = ↑s := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      change v (a j) ∈ ↑s
      rw [ha]
      exact (e j).property
    · intro hz
      obtain ⟨j, hj⟩ := e.surjective ⟨z, hz⟩
      exact ⟨j, (ha j).trans (congrArg Subtype.val hj)⟩
  have hcoeff (x : A) : ∃ c : Fin s.card → R, ∑ j, c j • v (a j) = v x := by
    apply (Submodule.mem_span_range_iff_exists_fun (R := R) (v := v ∘ a)).mp
    rw [hrange, ← hspan]
    exact Submodule.subset_span (Set.mem_range_self x)
  choose c hc using hcoeff
  refine ⟨s.card, a, fun j x ↦ c x j, fun k ↦ ?_⟩
  ext x
  simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
    (congrFun (hc x) k).symm

private lemma product_contract_zero [IsNoetherianRing R] (z : (A → R) ⊗[R] X)
    (hz : ∀ a, contract LinearMap.id a X z = 0) : z = 0 := by
  obtain ⟨n, f, x, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  obtain ⟨m, a, g, hg⟩ := functions_reconstruct f
  have hsum (j : Fin m) : ∑ k, f k (a j) • x k = 0 := by
    simpa only [map_sum, contract_tmul, LinearMap.id_apply] using hz (a j)
  calc
    ∑ k, f k ⊗ₜ[R] x k = ∑ k, ∑ j, g j ⊗ₜ[R] (f k (a j) • x k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => rw [hg k]
      simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
    _ = ∑ j : Fin m, g j ⊗ₜ[R] (∑ k, f k (a j) • x k) := by
      simp only [TensorProduct.tmul_sum]
      exact Finset.sum_comm
    _ = 0 := by simp [hsum]

private lemma contract_ext [IsNoetherianRing R] {i : P →ₗ[R] A → R}
    (hi : IsPureMap i) {z w : P ⊗[R] X}
    (h : ∀ a, contract i a X z = contract i a X w) : z = w := by
  have hinj : Function.Injective (i.rTensor X) := hi.2 X
  apply hinj
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply product_contract_zero
  intro a
  simpa [contract_rTensor, map_sub] using sub_eq_zero.mpr (h a)

section FiniteDual

variable [Ring A] [Algebra R A]

private abbrev FiniteDualType (R A : Type u) [CommRing R] [Ring A] [Algebra R A] : Type u :=
  finiteDual R A

local notation "FD" => FiniteDualType R A
local notation "b" => finiteDualPairing R A
local notation "ι" => evaluationEmbedding (R := R) (A := A) (P := FD) b
local notation "contractFD" => contract (R := R) (A := A) (P := FD) ι
local notation "T" => tensorPairing (R := R) (A := A) (B := A) (P := FD) (Q := FD) b b

@[simp] private lemma eval_finiteDual (p : FD) (a : A) : ι p a = p.val a := rfl

private lemma finiteDual_ext {p q : FD} (h : ∀ a, p.val a = q.val a) : p = q :=
  Subtype.ext (LinearMap.ext h)

private lemma tensorPairing_eq_contract (z : FD ⊗[R] FD) (a d : A) :
    T z (a ⊗ₜ[R] d) = (contractFD a FD z).val d := by
  induction z with
  | zero => simp
  | tmul f g => rfl
  | add z w hz hw =>
    simpa only [map_add, LinearMap.add_apply, Submodule.coe_add] using congrArg₂ (· + ·) hz hw

private lemma tensorPairing_injective [IsNoetherianRing R]
    (h : IsPureMap (R := R) (N := FD) (L := A → R) ι) :
    Function.Injective T := by
  intro z w hzw
  apply contract_ext (X := FD) h
  intro a
  apply finiteDual_ext
  intro d
  rw [← tensorPairing_eq_contract, ← tensorPairing_eq_contract, hzw]

private lemma right_translate_mem [IsNoetherianRing R] (f : Module.Dual R A)
    (I : Submodule A A) (hI : IsCofiniteLeft R A I) (hf : ∀ a ∈ I, f a = 0) (y : A) :
    f.comp (LinearMap.mulRight R y) ∈ finiteDual R A := by
  let : Module.Finite R (LeftQuotient R A I) := hI
  let r : A →ₗ[A] A := LinearMap.mulRight A y
  let J := I.comap r
  have hker : J.restrictScalars R =
      LinearMap.ker ((I.restrictScalars R).mkQ.comp (LinearMap.mulRight R y)) := by
    ext a
    change r a ∈ I ↔ (I.restrictScalars R).mkQ (a * y) = 0
    exact (Submodule.Quotient.mk_eq_zero (I.restrictScalars R)).symm
  refine Submodule.subset_span ⟨J, ?_, fun a ha ↦ hf (a * y) ha⟩
  change Module.Finite R (A ⧸ J.restrictScalars R)
  rw [hker]
  exact Submodule.CoFG.ker _

/-- For a form factoring through a cofinite left quotient, multiplication transposes to a tensor
of finite-dual forms. The initial lift uses arbitrary coefficient functions on the quotient. -/
private lemma lift_generator [IsNoetherianRing R]
    (h : IsPureMap (R := R) (N := FD) (L := A → R) ι) (f : Module.Dual R A)
    (I : Submodule A A) (hI : IsCofiniteLeft R A I) (hf : ∀ a ∈ I, f a = 0) :
    ∃ z : FD ⊗[R] FD, ∀ a d, T z (a ⊗ₜ[R] d) = f (a * d) := by
  classical
  let Q := LeftQuotient R A I
  let q : A →ₗ[R] Q := (I.restrictScalars R).mkQ
  let : Module.Finite R Q := hI
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := Q)
  choose a ha using fun j ↦ (I.restrictScalars R).mkQ_surjective (v j)
  have hcoeff (d : A) : ∃ k : Fin n → R, ∑ j, k j • v j = q d := by
    apply (Submodule.mem_span_range_iff_exists_fun (R := R) (v := v)).mp
    rw [hv]
    trivial
  choose k hk using hcoeff
  let g (j : Fin n) (d : A) : R := k d j
  let p (j : Fin n) : FD := ⟨f.comp (LinearMap.mulRight R (a j)),
    right_translate_mem f I hI hf (a j)⟩
  let t : FD ⊗[R] (A → R) := ∑ j, p j ⊗ₜ[R] g j
  let F (x : A) : FD := ⟨f.comp (LinearMap.mulLeft R x),
    Submodule.subset_span ⟨I, hI, fun d hd ↦ hf (x * d) (I.smul_mem x hd)⟩⟩
  have ht (x : A) : contractFD x (A → R) t = ι (F x) := by
    have hx : I.restrictScalars R ≤ LinearMap.ker (f.comp (LinearMap.mulLeft R x)) :=
      fun d hd ↦ hf (x * d) (I.smul_mem x hd)
    let fx := (I.restrictScalars R).liftQ _ hx
    ext d
    have hd := congrArg fx (hk d)
    have he (j : Fin n) : fx (v j) = f (x * a j) := by
      rw [← ha j]
      rfl
    change fx (∑ j, k d j • v j) = fx ((I.restrictScalars R).mkQ d) at hd
    have hfx : fx ((I.restrictScalars R).mkQ d) = f (x * d) := rfl
    rw [hfx] at hd
    simpa [t, F, p, g, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hd
  -- Each contraction of the image in the quotient vanishes, so right exactness lifts the tensor.
  let S := LinearMap.range ι
  have hz : S.mkQ.lTensor FD t = 0 := by
    apply contract_ext (X := (A → R) ⧸ S) h
    intro x
    rw [contract_lTensor, ht, map_zero]
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨F x, rfl⟩
  have ht' : t ∈ LinearMap.ker (S.mkQ.lTensor FD) := hz
  rw [lTensor_mkQ FD S] at ht'
  obtain ⟨w, hw⟩ := ht'
  let e : FD ≃ₗ[R] S := LinearEquiv.ofInjective ι h.1
  let z : FD ⊗[R] FD := e.symm.toLinearMap.lTensor FD w
  have hz' : (ι).lTensor FD z = t := by
    have he : (ι).comp e.symm.toLinearMap = S.subtype := by
      ext y a
      exact congrFun (congrArg Subtype.val (e.apply_symm_apply y)) a
    change (ι).lTensor FD (e.symm.toLinearMap.lTensor FD w) = t
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, he]
    exact hw
  refine ⟨z, fun x d ↦ ?_⟩
  rw [tensorPairing_eq_contract]
  have hx := contract_lTensor (R := R) (A := A) (P := FD) (X := FD) ι x ι z
  rw [hz', ht] at hx
  exact (congrFun hx d).symm

private lemma transpose_mul [IsNoetherianRing R]
    (h : IsPureMap (R := R) (N := FD) (L := A → R) ι) :
    ∃ Δ : FD →ₗ[R] FD ⊗[R] FD, ∀ f a d, T (Δ f) (a ⊗ₜ[R] d) = f.val (a * d) := by
  let L : Module.Dual R A →ₗ[R] Module.Dual R (A ⊗[R] A) :=
    (LinearMap.llcomp R (A ⊗[R] A) A R).flip (LinearMap.mul' R A)
  have hL : finiteDual R A ≤ (LinearMap.range T).comap L := by
    apply Submodule.span_le.mpr
    rintro f ⟨I, hI, hf⟩
    obtain ⟨z, hz⟩ := lift_generator h f I hI hf
    refine ⟨z, TensorProduct.ext' fun a d ↦ ?_⟩
    exact hz a d
  let L' : FD →ₗ[R] LinearMap.range T :=
    (L.comp (finiteDual R A).subtype).codRestrict (LinearMap.range T) (fun f ↦ hL f.property)
  let e := LinearEquiv.ofInjective T (tensorPairing_injective h)
  let Δ := e.symm.toLinearMap.comp L'
  refine ⟨Δ, fun f a d ↦ ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (e.apply_symm_apply (L' f))) _

local instance finiteDualTensorAddCommGroup : AddCommGroup (FD ⊗[R] FD) :=
  TensorProduct.addCommGroup (R := R) (M := FD) (N := FD)

private lemma contract_assoc_tmul (a : A) (z : FD ⊗[R] FD) (g : FD) :
    contractFD a (FD ⊗[R] FD) (TensorProduct.assoc R FD FD FD (z ⊗ₜ[R] g)) =
      contractFD a FD z ⊗ₜ[R] g := by
  induction z with
  | zero => simp
  | tmul f q => simp [TensorProduct.smul_tmul']
  | add z w hz hw => simp [TensorProduct.add_tmul, hz, hw]

private lemma construct_coalgebra [IsNoetherianRing R]
    (h : IsPureMap (R := R) (N := FD) (L := A → R) ι) :
    ∃ c : Coalgebra R FD, IsCanonicalFiniteDualCoalgebra c := by
  obtain ⟨Δ, hΔ⟩ := transpose_mul h
  let ε : FD →ₗ[R] R := evalAt (R := R) (A := A) (P := FD) ι 1
  have hε (f : FD) : ε f = f.val 1 := rfl
  have hcoord (f : FD) (a d : A) : (contractFD a FD (Δ f)).val d = f.val (a * d) := by
    rw [← tensorPairing_eq_contract, hΔ]
  have hassoc (t : FD ⊗[R] FD) (a d e : A) :
      T (contractFD a (FD ⊗[R] FD) (TensorProduct.assoc R FD FD FD (Δ.rTensor FD t)))
        (d ⊗ₜ[R] e) = T t ((a * d) ⊗ₜ[R] e) := by
    obtain ⟨n, f, g, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
    simp only [map_sum, LinearMap.sum_apply, LinearMap.rTensor_tmul, contract_assoc_tmul]
    apply Finset.sum_congr rfl
    intro j _
    change (contractFD a FD (Δ (f j))).val d * (g j).val e =
      (f j).val (a * d) * (g j).val e
    rw [hcoord]
  have hleft (t : FD ⊗[R] FD) (a : A) :
      ((TensorProduct.lid R FD) (ε.rTensor FD t)).val a = T t ((1 : A) ⊗ₜ[R] a) := by
    exact (tensorPairing_eq_contract t 1 a).symm
  have hright (t : FD ⊗[R] FD) (a : A) :
      ((TensorProduct.rid R FD) (ε.lTensor FD t)).val a = T t (a ⊗ₜ[R] (1 : A)) := by
    obtain ⟨n, f, g, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
    simp only [map_sum, LinearMap.sum_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    change (finiteDual R A).subtype (∑ j, ε (g j) • f j) a = _
    rw [map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change (g j).val 1 * (f j).val a = (f j).val a * (g j).val 1
    exact mul_comm _ _
  let c : Coalgebra R FD := {
    comul := Δ
    counit := ε
    coassoc := by
      apply LinearMap.ext
      intro f
      apply contract_ext (X := FD ⊗[R] FD) h
      intro a
      apply tensorPairing_injective h
      apply TensorProduct.ext'
      intro d e
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hassoc, contract_lTensor (R := R) (A := A) (P := FD) (X := FD) ι a Δ (Δ f),
        hΔ, hΔ, hcoord, mul_assoc]
    rTensor_counit_comp_comul := by
      apply LinearMap.ext
      intro f
      apply (TensorProduct.lid R FD).injective
      apply finiteDual_ext
      intro a
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lid_tmul, one_smul]
      rw [hleft, hΔ, one_mul]
    lTensor_counit_comp_comul := by
      apply LinearMap.ext
      intro f
      apply (TensorProduct.rid R FD).injective
      apply finiteDual_ext
      intro a
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        TensorProduct.rid_tmul, one_smul]
      rw [hright, hΔ, mul_one] }
  exact ⟨c, hΔ, hε⟩

private lemma convolution_rational [IsNoetherianRing R]
    [Coalgebra R FD] (h : IsPureMap (R := R) (N := FD) (L := A → R) ι) :
    IsRationalPairing (R := R) (C := FD) (A := WithConv (Module.Dual R FD))
      (convolutionPairing (R := R) (C := FD)) := by
  let p := convolutionPairing (R := R) (C := FD)
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ z w hzw
    apply (TensorProduct.comm R X FD).injective
    apply contract_ext (X := X) h
    intro a
    let e : WithConv (Module.Dual R FD) := WithConv.toConv (evalAt (R := R) (A := A) (P := FD) ι a)
    have he (t : X ⊗[R] FD) : contractFD a X (TensorProduct.comm R X FD t) =
        pairingAlpha p X t e := by
      induction t with
      | zero => simp
      | tmul x f => rfl
      | add t s ht hs => simp only [map_add, ht, hs, LinearMap.add_apply]
    rw [he, he, hzw]
  · intro f a d
    change (a * d).ofConv f = tensorPairing p p (Coalgebra.comul f) (a ⊗ₜ[R] d)
    rw [LinearMap.convMul_def]
    change LinearMap.mul' R R (TensorProduct.map a.ofConv d.ofConv (Coalgebra.comul f)) = _
    generalize Coalgebra.comul (R := R) f = t
    induction t with
    | zero => simp
    | tmul x y => rfl
    | add t s ht hs => simp only [map_add, LinearMap.add_apply, ht, hs]
  · intro f
    change (1 : WithConv (Module.Dual R FD)).ofConv f = Coalgebra.counit f
    simp [LinearMap.convOne_def]

end FiniteDual

end FiniteDualConvolutionProof

open FiniteDualConvolutionProof in
theorem solution {R A : Type u} [CommRing R] [Ring A] [Algebra R A] [IsNoetherianRing R]
    (h : IsPureMap (R := R) (N := finiteDual R A) (L := A → R)
      (evaluationEmbedding (R := R) (A := A) (P := finiteDual R A) (finiteDualPairing R A))) :
    ∃ c : Coalgebra R (finiteDual R A), IsCanonicalFiniteDualCoalgebra c ∧
      (letI : Coalgebra R (finiteDual R A) := c
       IsRationalPairing (R := R) (C := finiteDual R A)
         (A := WithConv (Module.Dual R (finiteDual R A)))
         (convolutionPairing (R := R) (C := finiteDual R A))) := by
  obtain ⟨c, hc⟩ := construct_coalgebra h
  let : Coalgebra R (finiteDual R A) := c
  exact ⟨c, hc, convolution_rational h⟩
