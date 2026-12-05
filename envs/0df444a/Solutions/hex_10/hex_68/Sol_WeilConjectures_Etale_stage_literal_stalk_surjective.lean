-- Prove2me | solution 1 for WeilConjectures.Etale.stage_literal_stalk_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T11:37:55.336183+00:00
-- url     : https://prove2.me/submissions/f0f5fb21-35bf-44fe-8e2e-3ea675a8be24

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Theorems.hex_d7.hex_22.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_le
import Theorems.hex_23.hex_17.Thm_WeilConjectures_CompactTrace_compact_trace_geometric_fiber
import Theorems.hex_1a.hex_f4.Thm_WeilConjectures_Etale_chartCurveTrace_etaleAug_surjective
import Theorems.hex_93.hex_2a.Thm_WeilConjectures_Etale_stageTrace_stalk_curveTrace

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stage_literal_stalk_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ConstKill

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.ExtQ WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma lam_nsmul_eq_zero (ν : ℕ) : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  apply ULift.ext
  change (ℓ ^ (ν + 1)) • (a : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end WeilConjectures.PoincareDuality.ConstKill
end

end

section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality.AcycLocal (piA1)
open WeilConjectures.CompactTrace
open WeilConjectures.HigherDirectImage.Curve (isPrimitiveRoot_map)
open WeilConjectures.HigherDirectImage.Sp (constGerm bijective_constGerm)
open WeilConjectures.HigherDirectImage.Curve

local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))

namespace WeilConjectures.Etale

namespace RSst

set_option backward.isDefEq.respectTransparency.types false in

theorem st_bcG {A : Type} [CommRing A] (K : Type) [Field K] [PerfectField K] [Algebra K A]
    [Algebra.FiniteType K A] {X W U : Scheme.{0}} (f : X ⟶ Spec (.of A)) (π : X ⟶ P1 A) [IsFinite π] (hf : π ≫ P1.π A = f)
    (a : W ⟶ X) [IsOpenImmersion a] [AlgebraicGeometry.Etale a]
    (j : U ⟶ W) [AlgebraicGeometry.Etale j] [IsSeparated j] [QuasiCompact j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (hs : ∀ y : Ω, ∃ p : Polynomial A, p.map (Spec.preimage s).hom ≠ 0 ∧
      (p.map (Spec.preimage s).hom).eval y = 0) (q : ℕ)
    (Λ : Ab.{1}) (n : ℕ) (hn : 0 < n) (hΛ : n • 𝟙 Λ = 0) :
    ∃ eU : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage f q).obj (sourceCoefficient a j Λ))) ≃+
        SmallEtaleCohomology (pullback f s) (sourceFiberCoefficient a j (pullback.fst f s) Λ) q,
    ∃ eF : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage f q).obj (targetCoefficient a Λ))) ≃+
        SmallEtaleCohomology (pullback f s) (targetFiberCoefficient a (pullback.fst f s) Λ) q,
      (∀ y, cohomologyToStalk (pullback.snd f s) q _
          (Sheaf.H.map (targetFiberIso a (pullback.fst f s) Λ).inv q (eF y)) =
        stalkBaseChange f s q (targetCoefficient a Λ) y) ∧
      (∀ y, eF (stalkTrace a j f s q Λ y) =
        Sheaf.H.map (fiberTrace a j (pullback.fst f s) Λ) q (eU y)) := by
  obtain ⟨eU, eF, -, heF, htr⟩ := compact_trace_geometric_fiber
    ({ X := X, f := f, π := π, isFinite_π := inferInstance, fac := hf } : ElemFibData A) K a j s hs q Λ n hn hΛ
  exact ⟨eU, eF, heF, htr⟩

end RSst

set_option backward.isDefEq.respectTransparency.types false in

theorem st_hC (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) [NeZero (ℓ ^ (ν + 1))] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {U W P Y : Scheme.{0}} (a : W ⟶ P) [IsOpenImmersion a] [AlgebraicGeometry.Etale a] (j : U ⟶ W) [AlgebraicGeometry.Etale j] (q : Y ⟶ P)
    (p' : Y ⟶ P1 Ω) [IsFinite p'] [Flat (pullback.snd a q ≫ p')]
    [LocallyOfFinitePresentation (pullback.snd a q ≫ p')] [AlgebraicGeometry.Etale (pullback.snd a q ≫ p')]
    [Nonempty ↥(pullback j (pullback.fst a q) : Scheme.{0})]
    (hn : ((ℓ ^ (ν + 1) : ℕ) : Ω) ≠ 0) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (ℓ ^ (ν + 1))) :
    Function.Surjective (fun w : SmallEtaleCohomology Y
        (sourceFiberCoefficient a j q ((CurveTr.Lseq ℓ).obj ν)) 2 =>
      chartCurveTraceValue (pullback.snd a q) p' (P1.π Ω) (ℓ ^ (ν + 1)) hn hζ
        (Sheaf.H.map (fiberTrace a j q ((CurveTr.Lseq ℓ).obj ν)) 2 w)) :=
  chartCurveTrace_etaleAug_surjective (pullback.snd a q) p' (pullback.snd j (pullback.fst a q)) (ℓ ^ (ν + 1)) hn hζ

set_option backward.isDefEq.respectTransparency.types false in

/-- The stalk of the stage trace is surjective for the literal model -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K]
    [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {X M P V : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[A]) [IsFinite r] (pΓ : P ⟶ P1 A) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    [AlgebraicGeometry.Etale (i ≫ r)]
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (hpP : LocallyProjective K pΓ) (hr : LocallyProjective K r) (hc : LocallyProjective K (pΓ ≫ P1.π A))
    (he : ∀ y : 𝔸¹[A], topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hA : IsPullback t r pΓ (P1.ιU A))
    (hΓ : (i ≫ t) ≫ pΓ = (i ≫ r) ≫ P1.ιU A)
    (fac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = (i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))
    (ν : ℕ) {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < (ℓ ^ (ν + 1)) → IsUnit (ζ ^ k - 1))
    (j : V ⟶ X) [AlgebraicGeometry.Etale j] [IsAffine V] (y : V)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ : A →+* Ω)
    (hy : (j ≫ (i ≫ t) ≫ (pΓ ≫ P1.π A)) y = (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) default)
    (hs : ∀ z : Ω, ∃ p : Polynomial A,
      p.map (Spec.preimage (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).hom ≠ 0 ∧ (p.map (Spec.preimage (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).hom).eval z = 0) :
    Function.Surjective ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.map
      ((RfShriek.higher (i ≫ t) (pΓ ≫ P1.π A) 2).map (etaleAug j ((CurveTr.Lseq ℓ).obj ν)) ≫
        affineLineChartTrace ℓ K hℓ A (i ≫ r) (openFiniteModel i r)
          {P := P, j := i ≫ t, p := (pΓ ≫ P1.π A), fac := fac} hc ν hζ hu)) := by
  have hn : 0 < (ℓ ^ (ν + 1)) := pow_pos (Fact.out : ℓ.Prime).pos _
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨Nat.ne_of_gt hn⟩
  have hnK : (((ℓ ^ (ν + 1)) : ℕ) : K) ≠ 0 := natCast_pow_ne_zero ℓ hℓ _
  have hnΩ : (((ℓ ^ (ν + 1)) : ℕ) : Ω) ≠ 0 := by
    have h := (ρ.comp (algebraMap K A)).injective.ne hnK
    simpa only [map_natCast, map_zero] using h
  have hL : (ℓ ^ (ν + 1)) • 𝟙 ((CurveTr.Lseq ℓ).obj ν) = 0 := WeilConjectures.PoincareDuality.ConstKill.lam_nsmul_eq_zero ℓ ν
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (i ≫ r)
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian j
  haveI : IsNoetherian V := {}
  haveI : IsSeparated (j ≫ (i ≫ t) ≫ (pΓ ≫ P1.π A)) := inferInstance
  haveI : IsSeparated j := IsSeparated.of_comp j ((i ≫ t) ≫ (pΓ ≫ P1.π A))
  obtain ⟨eU, eF, heF, htr⟩ := WeilConjectures.Etale.RSst.st_bcG K (pΓ ≫ P1.π A) pΓ rfl (i ≫ t) j (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) hs 2 ((CurveTr.Lseq ℓ).obj ν) _ hn hL
  obtain ⟨v, hv⟩ : ∃ v : P1 Ω ⟶ P1 A, IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)) := by
    letI : Algebra A Ω := ρ.toAlgebra
    exact ⟨_, P1.isPullback_bcMap A Ω⟩
  have hvx : IsPullback v (P1.π Ω) (P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) := by
    simpa only [Category.id_comp] using hv
  obtain ⟨p', hP, hp'⟩ : ∃ p' : pullback (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) ⟶ P1 Ω, IsPullback (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) p' pΓ v ∧
      p' ≫ P1.π Ω = pullback.snd (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) := by
    refine ⟨hvx.lift ((pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ≫ pΓ) (pullback.snd (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) (by rw [Category.assoc]; exact pullback.condition),
      ?_, hvx.lift_snd _ _ _⟩
    apply IsPullback.of_bot _ (hvx.lift_fst _ _ _).symm hvx
    rw [hvx.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  haveI : IsFinite p' := MorphismProperty.of_isPullback (P := @IsFinite) hP inferInstance
  haveI hEt : AlgebraicGeometry.Etale ((i ≫ t) ≫ pΓ) := by rw [hΓ]; infer_instance
  have hAf : IsPullback (pullback.fst (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)))) (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ≫ p') ((i ≫ t) ≫ pΓ) v :=
    (IsPullback.of_hasPullback (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)))).paste_vert hP
  haveI : AlgebraicGeometry.Etale (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ≫ p') :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) hAf hEt
  haveI : Nonempty ↥(pullback j (pullback.fst (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)))) : Scheme.{0}) := by
    obtain ⟨p₀, hp₀, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := (pΓ ≫ P1.π A)) (g := (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((i ≫ t) (j y)) default hy
    obtain ⟨w₀, hw₀, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := i ≫ t) (g := (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)))) (j y) p₀ hp₀.symm
    obtain ⟨v₀, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := j) (g := pullback.fst (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)))) y w₀ hw₀.symm
    exact ⟨v₀⟩
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hπ : LocallyProjective K (P1.π A) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K A (Iso.refl (Spec (.of A)))
  have hd (z : Spec (.of A)) :
      topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {z}) ≤ 1 := by
    haveI : SmoothOfRelativeDimension 1 (P1.ιU A ≫ P1.π A) := by
      simpa only [Nat.zero_add] using
        (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU A ≫ P1.π A))
    exact SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (P1.ιU A ≫ P1.π A) 1 z
  have hfac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = ((i ≫ r) ≫ P1.ιU A) ≫ P1.π A := by
    simpa only [Category.assoc] using congrArg (fun k => k ≫ P1.π A) hΓ
  have hYS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hYA : IsUnit (ℓ : Γ(𝔸¹[A], ⊤)) :=
    isUnit_natCast (piA1 A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hC := st_hC ℓ ν (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) p'
    hnΩ (isPrimitiveRoot_map (ℓ ^ (ν + 1)) hζ hu ρ)
  intro z
  obtain ⟨b, hb⟩ := (bijective_constGerm (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) (ZN.{0} (ℓ ^ (ν + 1)))).surjective z
  obtain ⟨w, hw⟩ := hC b.down
  refine ⟨eU.symm w, ?_⟩
  rw [Functor.map_comp, ConcreteCategory.comp_apply]
  exact (WeilConjectures.Etale.stageTrace_stalk_curveTrace ℓ hℓ i t r pΓ hpP hr hc hπ hfac hd he hYA hYS hA hΓ ρ hv
    p' hP hp' fac ν hnΩ hζ hu j eU eF heF htr w).trans
    ((congrArg (fun d => constGerm (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) (ZN.{0} (ℓ ^ (ν + 1))) ⟨d⟩) hw).trans hb)

end WeilConjectures.Etale
end

end
