-- Prove2me | solution 1 for WeilConjectures.Etale.chartCurveTrace_etaleAug_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:11.6111+00:00
-- url     : https://prove2.me/submissions/e77299f7-afde-4ef7-805b-4946bed9532a

import Mathlib
import Definitions.hex_44.hex_5e.Def_WeilConjectures_PoincareDuality_TraceFKConnectedCurveDegreeHeavy
import Theorems.hex_7c.hex_49.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_finite_compactified_cover
import Theorems.hex_66.hex_3d.Thm_WeilConjectures_PoincareDuality_TraceFK_chartCurveTrace_finiteRefinement
import Theorems.hex_59.hex_58.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDominantCurve_flat
import Theorems.hex_90.hex_92.Thm_WeilConjectures_PoincareDuality_TraceFK_exists_chartCurve_finiteModelRefinement
import Theorems.hex_ec.hex_5e.Thm_WeilConjectures_Etale_chartCurveTrace_etaleAug_lift_of_model
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartCurveTrace_etaleAug_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Abstract

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)

variable {G : Type*} [AddCommGroup G] (e : S.X₃.H 0 ≃+ G)

end Abstract

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

section FiniteZ

variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [IsFinite (i ≫ c)]

lemma HcEquivOfTwoLe_apply (F : SmallEtaleAbelianSheaf X) (q : ℕ) (x : Hc i F (q + 2)) :
    HcEquivOfTwoLe i c F q x = HcToH i F (q + 2) x := rfl

end FiniteZ

end WeilConjectures.CurveTrace
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

theorem exists_isClopen_isConnected_mem {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (x : α) :
    ∃ Z : Set α, IsClopen Z ∧ x ∈ Z ∧ IsConnected Z := by
  let S : Set (TopologicalSpace.Closeds α) := {Z | IsClopen (Z : Set α) ∧ x ∈ (Z : Set α)}
  have hS : S.Nonempty := ⟨⊤, isClopen_univ, trivial⟩
  obtain ⟨Z, ⟨hZc, hxZ⟩, hmin⟩ := (wellFounded_lt (α := TopologicalSpace.Closeds α)).has_min S hS

  have key : ∀ A B : Set α, IsOpen A → IsOpen B → (Z : Set α) ⊆ A ∪ B →
      ((Z : Set α) ∩ (A ∩ B)) = ∅ → x ∈ B → (Z : Set α) ⊆ B := by
    intro A B hA hB hAB hdisj hxB
    have hZB : (Z : Set α) ∩ B = (Z : Set α) \ A := by
      ext y
      constructor
      · rintro ⟨hyZ, hyB⟩
        exact ⟨hyZ, fun hyA ↦ (Set.eq_empty_iff_forall_notMem.1 hdisj) y ⟨hyZ, hyA, hyB⟩⟩
      · rintro ⟨hyZ, hyA⟩
        exact ⟨hyZ, (hAB hyZ).resolve_left hyA⟩
    have hcl : IsClopen ((Z : Set α) ∩ B) := by
      refine ⟨?_, hZc.isOpen.inter hB⟩
      rw [hZB]
      exact hZc.isClosed.sdiff hA
    let Z' : TopologicalSpace.Closeds α := ⟨(Z : Set α) ∩ B, hcl.isClosed⟩
    have heq : Z' = Z := by
      by_contra h
      exact hmin Z' ⟨hcl, hxZ, hxB⟩ (lt_of_le_of_ne (fun y hy ↦ hy.1) h)
    intro y hy
    have : y ∈ (Z' : Set α) := by rw [heq]; exact hy
    exact this.2
  refine ⟨Z, hZc, hxZ, ⟨x, hxZ⟩, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hA hB hAB hdisj
  by_cases hxA : x ∈ A
  · left
    refine key B A hB hA (fun y hy ↦ (hAB hy).symm) ?_ hxA
    rw [Set.inter_comm B A]
    exact hdisj
  · exact Or.inr (key A B hA hB hAB hdisj ((hAB hxZ).resolve_left hxA))

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}}
  (j : V ⟶ U)
  [AlgebraicGeometry.Etale j]
  (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁]
  (h₂ : W ⟶ V₁)
  [AlgebraicGeometry.Etale h₂]

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.CurveExtension

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem exists_chartCurve_flatCompactification {k : Type} [Field k] [IsAlgClosed k]
    {Y U X : Scheme.{0}} [IsIntegral Y] [IsIntegral U] [IsIntegral X]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (j : U ⟶ X) [IsOpenImmersion j] (p : Y ⟶ U) [IsDominant p]
    [SmoothOfRelativeDimension 1 (p ≫ j ≫ c)] [IsSeparated (p ≫ j ≫ c)] :
    ∃ (C : Scheme.{0}) (d : C ⟶ Spec (.of k)) (a : Y ⟶ C) (f : C ⟶ X),
      IsIntegral C ∧ IsProper d ∧ SmoothOfRelativeDimension 1 d ∧ IsOpenImmersion a ∧
      a ≫ d = p ≫ j ≫ c ∧ f ≫ c = d ∧ a ≫ f = p ≫ j ∧
      IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f ∧ IsDominant f ∧
      ∃ (Z : Scheme.{0}) (i : Z ⟶ C), IsClosedImmersion i ∧
        Set.range i = (Set.range a)ᶜ ∧ IsFinite (i ≫ d) := by
  obtain ⟨C, d, a, f, hC, hd, hs, ha, had, hfc, haf, hfin, hZ⟩ :=
    exists_finite_compactified_cover c j p
  let : IsIntegral C := hC
  let : IsProper d := hd
  let : SmoothOfRelativeDimension 1 d := hs
  let : IsOpenImmersion a := ha
  let : IsFinite f := hfin
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (a ≫ f) := haf ▸ inferInstanceAs (IsDominant (p ≫ j))
  have hdom : IsDominant f := IsDominant.of_comp a f
  let : IsDominant f := hdom
  have hflat : Flat f := chartDominantCurve_flat f c
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_curve c
  have hlfp : LocallyOfFinitePresentation f := inferInstance
  exact ⟨C, d, a, f, hC, hd, hs, ha, had, hfc, haf, hfin, hflat, hlfp, hdom, hZ⟩

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {K : Type} [Field K] [IsAlgClosed K]
  {P Z : Scheme.{0}} [IsIntegral P]
  (cP : P ⟶ Spec (.of K)) [IsProper cP] [SmoothOfRelativeDimension 1 cP]
  (i : Z ⟶ P) [IsClosedImmersion i] [IsFinite (i ≫ cP)]
  (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ n)

theorem connectedCurve_degree_apply
    (z : ((shriek (jCompl i)).obj (constZN (openCompl i).toScheme n)).H 2) :
    connectedCurve_degree cP i n hn hζ z =
      HigherDirectImage.Curve.H2muEquivZMod cP n hn
        (Sheaf.H.map (phi cP n hζ) 2
          (Sheaf.H.map
            ((shriek (jCompl i)).map
              ((constIso (jCompl i) (ZN n)).inv ≫
                (restrIsoPullback (jCompl i)).inv.app (const P (ZN n))) ≫
              (shriekAdj (jCompl i)).counit.app (const P (ZN n))) 2 z)) := by
  let j := jCompl i
  let F := constZN P n
  let e := connectedCurve_coefficientIso i n
  let a := (shriek j).map e.hom
  let b := (shriekAdj j).counit.app F
  let deg := HigherDirectImage.Curve.H2muEquivZMod cP n hn
  change deg (Sheaf.H.map (phi cP n hζ) 2
      ((CurveTrace.HcEquivOfTwoLe i cP F 0) (Sheaf.H.map a 2 z))) =
    deg (Sheaf.H.map (phi cP n hζ) 2 (Sheaf.H.map (a ≫ b) 2 z))
  rw [CurveTrace.HcEquivOfTwoLe_apply]
  change deg (Sheaf.H.map (phi cP n hζ) 2 (Sheaf.H.map b 2 (Sheaf.H.map a 2 z))) = _
  exact congrArg (fun w ↦ deg (Sheaf.H.map (phi cP n hζ) 2 w))
    (Sheaf.H.map_comp_apply (n := 2) a b z).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {K : Type} [Field K] [IsAlgClosed K]
  {P Z Q Y : Scheme.{0}} [IsIntegral P] [IsIntegral Y]
  (cP : P ⟶ Spec (.of K)) [IsProper cP] [SmoothOfRelativeDimension 1 cP]
  (i : Z ⟶ P) [IsClosedImmersion i] [IsFinite (i ≫ cP)]
  [IsIntegral (openCompl i).toScheme]
  (j' : (openCompl i).toScheme ⟶ Q) [IsOpenImmersion j']
  (p : Q ⟶ Y) [IsFinite p]
  [Flat (j' ≫ p)] [LocallyOfFinitePresentation (j' ≫ p)]
  (cY : Y ⟶ Spec (.of K)) [IsProper cY] [SmoothOfRelativeDimension 1 cY]
  (hp : j' ≫ p ≫ cY = jCompl i ≫ cP)
  (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ n)

include cP hp in

theorem connectedCurve_chartValue_bijective :
    Function.Bijective (chartCurveTraceValue j' p cY n hn hζ) := by
  haveI : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian (f := cY)
  haveI : IsDominant (j' ≫ p) :=
    ⟨(j' ≫ p).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  obtain ⟨r, h, hc, hr, _, hf, hfp, hd⟩ :=
    exists_chartCurve_finiteModelRefinement cP cY (jCompl i) j' p hp
  letI : IsFinite r := hr
  letI : Flat (r ≫ p) := hf
  letI : LocallyOfFinitePresentation (r ≫ p) := hfp
  letI : IsDominant (r ≫ p) := hd
  let L := refinementRelativeLerayConst (jCompl i) j' h p (ZN n) 2
  let E := connectedCurve_degree cP i n hn hζ
  have he : chartCurveTraceValue j' p cY n hn hζ = fun z ↦ E (L z) := by
    funext z
    have ht := chartCurveTrace_finiteRefinement (jCompl i) j' h p cP cY hc n hn hζ z
    change chartCurveTraceValue j' p cY n hn hζ z = _ at ht
    exact ht.trans (connectedCurve_degree_apply cP i n hn hζ (L z)).symm
  rw [he]
  exact E.bijective.comp L.bijective

section NativeMap

variable {U Q₀ Y₀ : Scheme.{0}} [IsIntegral Y₀]
  (j₀ : U ⟶ Q₀) [IsOpenImmersion j₀] (p₀ : Q₀ ⟶ Y₀) [IsFinite p₀]
  [Flat (j₀ ≫ p₀)] [LocallyOfFinitePresentation (j₀ ≫ p₀)]
  (cY₀ : Y₀ ⟶ Spec (.of K)) [IsProper cY₀] [SmoothOfRelativeDimension 1 cY₀]

end NativeMap

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.PoincareDuality (exists_isClopen_isConnected_mem)
open scoped AlgebraicGeometry

open WeilConjectures WeilConjectures.Etale in

/-- The curve trace is surjective on an étale refinement -/
theorem _root_.solution {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {U' W' P' : Scheme.{0}} (j' : W' ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ P1 Ω) [IsFinite p']
    [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')] [AlgebraicGeometry.Etale (j' ≫ p')]
    (g : U' ⟶ W') [AlgebraicGeometry.Etale g] [Nonempty U']
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (n : ℕ) [NeZero n] (hn : (n : Ω) ≠ 0) {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) :
    Function.Surjective (fun z : ((shriek j').obj ((shriek g).obj (const U' (ZN n)))).H 2 =>
      chartCurveTraceValue j' p' (P1.π Ω) n hn hζ
        (Sheaf.H.map ((shriek j').map (etaleAug g (ZN n))) 2 z)) := by
  intro x
  let y : U' := Classical.choice inferInstance
  let q := g ≫ (j' ≫ p')
  let π := P1.π Ω
  obtain ⟨R, i₀, hi₀, ⟨y₀, _⟩, _⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := ⊤) (x := y) trivial
  have : IsOpenImmersion i₀ := hi₀
  let q₀ := i₀ ≫ q
  have hq₀ : Etale q₀ := inferInstanceAs (Etale (i₀ ≫ g ≫ (j' ≫ p')))
  have hs₀ : SmoothOfRelativeDimension 0 q₀ := by rwa [← Etale.iff_smoothOfRelativeDimension_zero]
  have hs : SmoothOfRelativeDimension 1 (q₀ ≫ π) := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + 1) (q₀ ≫ π))
  have : Smooth (q₀ ≫ π) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian (Spec R) := LocallyOfFiniteType.isLocallyNoetherian (q₀ ≫ π)
  have : IsNoetherian (Spec R) := {}
  obtain ⟨Z, hZ, hy₀, hconn⟩ := exists_isClopen_isConnected_mem y₀
  let V : (Spec R).Opens := ⟨Z, hZ.isOpen⟩
  have hst (z : Spec R) : IsDomain ((Spec R).presheaf.stalk z) := by
    let E : Γ(Spec (.of Ω), ⊤) ≃+* Ω := (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv
    have : IsDomain Γ(Spec (.of Ω), ⊤) := MulEquiv.isDomain Ω E.toMulEquiv
    have : IsIntegrallyClosed Γ(Spec (.of Ω), ⊤) := IsIntegrallyClosed.of_equiv E.symm
    exact (Smooth.isDomain_and_isIntegrallyClosed_stalk (q₀ ≫ π) z).1
  have hV : IsIntegral V.toScheme := CurveCd.isIntegral_of_isConnected hst V hconn
  have : Nonempty V.toScheme := ⟨⟨y₀, hy₀⟩⟩
  let qV := V.ι ≫ q₀
  have : Etale qV := inferInstanceAs (Etale (V.ι ≫ q₀))
  have : IsDominant qV := ⟨qV.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : SmoothOfRelativeDimension 0 qV := by rw [← Etale.iff_smoothOfRelativeDimension_zero]; infer_instance
  have hsmV : SmoothOfRelativeDimension 1 (qV ≫ 𝟙 _ ≫ π) := by
    rw [Category.id_comp]
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + 1) (qV ≫ π))
  have hsepV : IsSeparated (qV ≫ 𝟙 _ ≫ π) := by
    have : IsSeparated (q₀ ≫ π) := inferInstance
    simpa only [Category.id_comp, qV, Category.assoc] using
      (inferInstance : IsSeparated (V.ι ≫ (q₀ ≫ π)))
  obtain ⟨C, d, a, r, hC, hd, hsC, ha, _, hrπ, har, hr, _, _, _, D, i, hi, hD, hfin⟩ :=
    exists_chartCurve_flatCompactification π (𝟙 (P1 Ω)) qV
  have : IsIntegral C := hC
  have : IsProper d := hd
  have : SmoothOfRelativeDimension 1 d := hsC
  have : IsOpenImmersion a := ha
  have : IsFinite r := hr
  have : IsClosedImmersion i := hi
  have : IsFinite (i ≫ d) := hfin
  have heq : Set.range (jCompl i) = Set.range a := by
    rw [show Set.range (jCompl i) = (Set.range i)ᶜ from Scheme.Opens.range_ι _, hD, compl_compl]
  let e := IsOpenImmersion.isoOfRangeEq (jCompl i) a heq
  have he : e.hom ≫ a = jCompl i := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ heq
  have : Nonempty (openCompl i).toScheme := ⟨e.inv ⟨y₀, hy₀⟩⟩
  have : IsIntegral (openCompl i).toScheme := isIntegral_of_isOpenImmersion (jCompl i)
  let b := e.hom ≫ V.ι ≫ i₀
  have hb : Etale b := inferInstanceAs (Etale (e.hom ≫ V.ι ≫ i₀))
  have ht : jCompl i ≫ r = (b ≫ g) ≫ (j' ≫ p') := by
    rw [← he, Category.assoc, har, Category.comp_id]
    simp only [b, qV, q₀, q, Category.assoc]
  have : Etale (jCompl i ≫ r) := by rw [ht]; infer_instance
  have hp : jCompl i ≫ r ≫ π = jCompl i ≫ d := by rw [hrπ]
  obtain ⟨z, hz⟩ := (connectedCurve_chartValue_bijective d i (jCompl i) r π hp n hn hζ).surjective x
  obtain ⟨w, hw⟩ := WeilConjectures.Etale.chartCurveTrace_etaleAug_lift_of_model
    j' p' (jCompl i) r b g ht n hn hζ z
  exact ⟨w, hw.trans hz⟩
end

end
