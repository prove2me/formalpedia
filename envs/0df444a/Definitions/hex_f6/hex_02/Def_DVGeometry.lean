-- Prove2me | Definitions.hex_f6.hex_02.Def_DVGeometry
-- name    : DVGeometry
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:04:32.985349+00:00
-- url     : https://prove2.me/theorems/f6024917-f3de-5e4a-8534-d33072cf284b
-- title:
--   Realization of a query in physical coordinates
-- statement:
--   The query subspaces and their annihilators determine which coordinates a record can reveal. The realization maps the abstract queries to physical channel tests and controls the integrated recovery error.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.ChartQuery, CapacityGap.CoreMaskTwirl, CapacityGap.MaskWords, CapacityGap.ResidualWords.

import Definitions.hex_e7.hex_22.Def_DVFrequency
import Definitions.hex_d1.hex_a0.Def_DVRecord
import Definitions.hex_3b.hex_a2.Def_DVTilt
import Definitions.hex_c2.hex_7a.Def_ECBase03

section

/- CapacityGap.ChartQuery -/
noncomputable section
namespace Nonadditivity.ChartQuery
open QIT Channels Entropy FourierRecord CoreTensor ChartRecord
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Nonempty M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)
    (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (hd : Fintype.card V=Fintype.card R*Fintype.card R)

include ha hn h₂ hd in
/-- Choose the normalized test effects using the original coordinate and
the original density only. Every additional retained subspace and every
square-root record for its actual enlarged state use these same effects. -/
theorem supported_tests (a : DensityMatrix (M×R)) (v : V) (hv : v ≠ 0)
    (P : CMatrix (M×R)) (h0 : 0 ≤ P) (h1 : P ≤ 1) (k : ℝ) (hk : 0 < k)
    (hfix : (retained B X ha (Submodule.span (ZMod p) {v})).map P=P)
    (hpack : (full B X ha).map P ≤ k • 1) :
    let line := Submodule.span (ZMod p) {v}
    let old := (retained B X ha line).output a
    ∃ A : ZMod p → CMatrix (M×M),
      (∀ s,0 ≤ A s ∧ A s ≤ 1) ∧ (∑ s,A s) ≤ ((p:ℝ)*k) • 1 ∧
      ∀ (U : Submodule (ZMod p) V), v∉U →
      let b := (retained B X ha U).output a
      let α := (retained B X ha (U⊔line)).output a
      ((α.matrix*P).trace=(old.matrix*P).trace) ∧
      ∀ (C : U → CMatrix M),
      (∑ u,C u ⊗ₖ X.W u.val)=((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b →
      k*(∑ w,mass (Flagged.bellAmplitude (C w))*((ket (Flagged.bellAmplitude (C w))).matrix*
        A (B v w.val)).trace.re)=(P*CFC.sqrt b.matrix*P*CFC.sqrt b.matrix).trace.re := by
  let line := Submodule.span (ZMod p) {v}
  have hmem : P ∈ ChartFourier.algebra B X line := by
    rw [←hfix,retained_map]
    exact ResidualTwirl.twirl_mem B X line ha hn h₂ hd _
  obtain ⟨E,hE,he⟩ := AxisBlocks.effect_blocks B X ha v hv P hmem h0 h1
  let H := (p:ℝ)*k
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hH : 0<H := mul_pos hp hk
  have ee := AxisBlocks.packing B X ha v hv hn h₂ hd P E k hE hpack
  have tests := ShiftTests.shift_test_packing E H hH (fun x => (he x).1) (fun x => (he x).2) ee
  refine ⟨fun s => H⁻¹ • ShiftTests.shiftTest E s,tests.1,tests.2,?_⟩
  intro U hU
  have h₁ := retained_expectation B X ha line (U⊔line) le_sup_right h₂ a.matrix P hmem
  have h₀ := retained_expectation B X ha line line le_rfl h₂ a.matrix P hmem
  refine ⟨h₁.trans h₀.symm,?_⟩
  intro C hC
  have h := AxisReadout.normalized B X ha U v h₂ hU _ C E hC
    (fun x => (Matrix.nonneg_iff_posSemidef.mp (he x).1).isHermitian) P hE H hH
  dsimp only [H] at h
  exact (mul_left_cancel₀ hp.ne') ((mul_assoc _ _ _).symm.trans h)

end Nonadditivity.ChartQuery

end
end

section

/- CapacityGap.CoreMaskTwirl -/
noncomputable section
namespace Nonadditivity.CoreMaskTwirl
open Finset CoreTensor Submodule
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable (B : LinearMap.BilinForm (ZMod p) V) (S : Submodule (ZMod p) V)
    (U : Submodule (ZMod p) (B.orthogonal S))

/-- The residual labels and the complete core together form the retained subspace. -/
def total : Submodule (ZMod p) V := S ⊔ U.map (B.orthogonal S).subtype

/-- On a residual test label the ambient and residual annihilators coincide. -/
def annihilator : B.orthogonal (total B S U) ≃ₗ[ZMod p] (B.restrict (B.orthogonal S)).orthogonal U where
  toFun z :=
    ⟨⟨z.val,fun s hs => z.property s (le_sup_left (b:=U.map (B.orthogonal S).subtype) hs)⟩,
      fun u hu => z.property u.val (le_sup_right (a:=S) (Submodule.mem_map.mpr ⟨u,hu,rfl⟩))⟩
  invFun z :=
    ⟨z.val.val,by
      intro w hw
      obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp ht
      change B (s+u.val) z.val.val=0
      rw [B.add_left,z.val.property _ hs,show B u.val z.val.val=0 from z.property u hu,zero_add]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype V] [DecidableEq V] {d r s : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]

omit [Fintype V] in
theorem residual_weyl (ha : B.IsAlt) (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) r)
    (C : Representation (B.restrict (B.orthogonal S)) s) (z : B.orthogonal (total B S U)) :
    (tensor B ha S hc A C).W z.val = (1:Matrix r r ℂ) ⊗ₖ C.W (annihilator B S U z).val := by
  let e := S.prodEquivOfIsCompl (B.orthogonal S) hc
  have he : e.symm z.val=(0,(annihilator B S U z).val) := by
    apply e.symm_apply_eq.mpr
    change z.val=0+z.val
    simp
  change A.W (e.symm z.val).1 ⊗ₖ C.W (e.symm z.val).2=_
  rw [he,A.zero]

theorem twirl_in_chart (ha : B.IsAlt) (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) r)
    (C : Representation (B.restrict (B.orthogonal S)) s) (X : Representation B d)
    (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ)
    (hg : ∀ v, g (X.W v) = (tensor B ha S hc A C).W v) (b : Matrix d d ℂ) :
    g ((Fintype.card (B.orthogonal (total B S U)):ℂ)⁻¹ • ∑ z : B.orthogonal (total B S U),
        X.W z.val * b * (X.W z.val)ᴴ) = ResidualTwirl.twirl (B.restrict (B.orthogonal S)) C U (g b) := by
  let e := annihilator B S U
  have hg' (z : B.orthogonal (total B S U)) :
      g (X.W z.val)=(1:Matrix r r ℂ) ⊗ₖ C.W (e z).val :=
    (hg z.val).trans (residual_weyl B S U ha hc A C z)
  rw [map_smul,map_sum,Fintype.card_congr e.toEquiv]
  unfold ResidualTwirl.twirl
  congr 1
  have adj (a : Matrix d d ℂ) : g aᴴ = (g a)ᴴ := map_star g a
  simp only [map_mul,adj,hg']
  exact e.toEquiv.sum_comp (fun u => ((1:Matrix r r ℂ) ⊗ₖ C.W u.val) * g b * ((1:Matrix r r ℂ) ⊗ₖ C.W u.val)ᴴ)

/-- One physical change of coordinates serves every retained mask over the same completed core. -/
theorem physical_chart {m : ℕ} [Nonempty d] (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (S : Submodule (ZMod p) (Fin m → ZMod p))
    (hcore : CoreCompletion.radical B S=⊥) (X : Representation B d)
    (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S))
      (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) r)
      (C : Representation (B.restrict (B.orthogonal S)) s)
      (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      (∀ v, g (X.W v) = (tensor B ha S hc A C).W v) ∧
      (∀ (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask=total B S U → ∀ b : Matrix d d ℂ,
        g ((MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)).map b) =
          ResidualTwirl.twirl (B.restrict (B.orthogonal S)) C U (g b)) := by
  obtain ⟨hc,hS,hR⟩ := residual_nondegenerate B ha hn S hcore
  obtain ⟨r,hr,W,hz,hm,had,ht⟩ := PhysicalWeyl.exists_representation (B.restrict S) (fun x => ha x.val) hS h₂
  obtain ⟨s,hs,Z,hz',hm',had',ht'⟩ := PhysicalWeyl.exists_representation (B.restrict _) (fun x => ha x.val) hR h₂
  let A : Representation (B.restrict S) r := ⟨W,hz,hm,had,ht⟩
  let C : Representation (B.restrict (B.orthogonal S)) s := ⟨Z,hz',hm',had',ht'⟩
  have cr : Fintype.card S=Fintype.card r*Fintype.card r := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p) (V:=S),Module.card_eq_pow_finrank (K:=ZMod p) (V:=r),←pow_add,hr]
  have cs : Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p) (V:=B.orthogonal S),Module.card_eq_pow_finrank (K:=ZMod p) (V:=s),←pow_add,hs]
  have hsize : Fintype.card (Fin m → ZMod p)=Fintype.card (r×s)*Fintype.card (r×s) := by
    rw [←Fintype.card_congr (S.prodEquivOfIsCompl (B.orthogonal S) hc).toEquiv,Fintype.card_prod,cr,cs,Fintype.card_prod]
    ring
  let Y := tensor B ha S hc A C
  obtain ⟨g,hg⟩ := WeylEquivalence.equivalent B ha X.W Y.W X.zero Y.zero X.mul Y.mul X.adjoint Y.adjoint
    X.trace Y.trace hd hsize
  refine ⟨r,s,hc,A,C,g,cr,cs,hg,?_⟩
  intro mask U hU b
  rw [DualMask.conditional_eq,hU]
  exact twirl_in_chart B S U ha hc A C X g hg b

end Nonadditivity.CoreMaskTwirl

end
end

section

/- CapacityGap.MaskWords -/
noncomputable section
namespace Nonadditivity.MaskWords
open Finset RandomForm SchurProjection ChartWords
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S A : Type*} [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable (J : UpperPairs I → ZMod p) (core : S ↪ I) (col : A ↪ I)
local notation "P" => coreSpan (K:=ZMod p) core

omit [Fintype I] in
private theorem basis_mem {T : Type*} [Fintype T] [DecidableEq T] (j : T ↪ I) (t : T) :
    Pi.single (j t) (1:ZMod p) ∈ coreSpan j := Submodule.subset_span ⟨t,rfl⟩

omit [Fintype I] in
private theorem correction (i : I) :
    (∑ s, coefficients J core s i • Pi.single (core s) 1) ∈ P :=
  Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (basis_mem core s))

omit [Fintype I] in
theorem split :
    P ⊔ LinearMap.range (encode J core col) = P ⊔ coreSpan col := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x,rfl⟩
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Submodule.sub_mem _ (le_sup_right (a:=P) (b:=coreSpan col) (basis_mem col j)) (le_sup_left (a:=P) (b:=coreSpan col) (correction J core (col j)))
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    let c := ∑ s, coefficients J core s (col j) • Pi.single (core s) 1
    have hh : Pi.single (col j) (1:ZMod p)=c+projected J core (col j) := by
      unfold projected
      abel
    change Pi.single (col j) (1:ZMod p) ∈ P ⊔ LinearMap.range (encode J core col)
    rw [hh]
    apply Submodule.add_mem
    · exact le_sup_left (a:=P) (b:=LinearMap.range (encode J core col)) (correction J core (col j))
    · apply le_sup_right (a:=P) (b:=LinearMap.range (encode J core col))
      refine ⟨Pi.single j 1,?_⟩
      simp [encode,Pi.single_apply,ite_smul]

theorem retained_split (mask : I → Bool) (hm : ∀ i, mask i=true ↔ i∈Set.range core ∨ i∈Set.range col) :
    DualMask.retained (p:=p) mask=P ⊔ coreSpan col := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [Pi.basisFun_apply]
    rcases (hm i).mp (mem_filter.mp hi).2 with ⟨s,rfl⟩|⟨a,rfl⟩
    · exact le_sup_left (a:=P) (b:=coreSpan col) (basis_mem core s)
    · exact le_sup_right (a:=P) (b:=coreSpan col) (basis_mem col a)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      exact Submodule.subset_span ⟨core s,mem_filter.mpr ⟨mem_univ _,(hm _).mpr (.inl ⟨s,rfl⟩)⟩,Pi.basisFun_apply ..⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact Submodule.subset_span ⟨col a,mem_filter.mpr ⟨mem_univ _,(hm _).mpr (.inr ⟨a,rfl⟩)⟩,Pi.basisFun_apply ..⟩

/-- The Fourier support as a submodule of the residual displacement space. -/
def support : Submodule (ZMod p) ((ChartCore.matrix J).toBilin'.orthogonal P) :=
  (LinearMap.range (encode J core col)).comap ((ChartCore.matrix J).toBilin'.orthogonal P).subtype

end Nonadditivity.MaskWords

end
end

section

/- CapacityGap.ResidualWords -/
noncomputable section
namespace Nonadditivity.ResidualWords
open Finset RandomForm SchurProjection ChartWords
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S A Q : Type*} [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable (J : UpperPairs I → ZMod p) (core : S ↪ I) (col : A ↪ I)
  (disjoint : ∀ s a, core s≠col a) (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det)

/-- The tested conjugation is the query's displacement in the residual factor. -/
def query (i : I) : (ChartCore.matrix J).toBilin'.orthogonal (coreSpan core) :=
  ⟨projected J core i,projected_mem J core hi i⟩

omit [DecidableEq A] in
theorem fresh (i : I) (hcore : ∀ s, i≠core s) (hcol : ∀ a, i≠col a) :
    query J core hi i ∉ MaskWords.support J core col := by
  intro hz
  obtain ⟨x,hx⟩ := hz
  have h := congrFun hx i
  change (∑ j, x j • projected J core (col j)) i = projected J core i i at h
  have zero (j : A) : projected J core (col j) i=0 := by
    simp [projected,Finset.sum_apply,hcore,hcol]
  have one : projected J core i i=1 := by simp [projected,Finset.sum_apply,hcore]
  simp [Finset.sum_apply,zero,one] at h

end Nonadditivity.ResidualWords

end
end

section

/- CapacityGap.ColorGeometry -/
noncomputable section
namespace Nonadditivity.ColorGeometry
open Finset RandomForm SchurProjection SchurRectangle PhysicalSprinkling RegularMasks
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime]

def coords (a : Fin m → Fin 4) (c : Fin 4) : Fin (positions a c).card ↪ Fin m :=
  ((positions a c).orderEmbOfFin rfl).toEmbedding

theorem range_coords (a : Fin m → Fin 4) (c : Fin 4) : Set.range (coords a c) = (positions a c : Set (Fin m)) :=
  (positions a c).range_orderEmbOfFin rfl

theorem color_at (a : Fin m → Fin 4) (c : Fin 4) (i) : a (coords a c i)=c :=
  (mem_filter.mp ((positions a c).orderEmbOfFin_mem rfl i)).2

theorem away (a : Fin m → Fin 4) {c d : Fin 4} (h : c≠d) (i j) : coords a c i≠coords a d j :=
  fun e => h ((color_at a c i).symm.trans ((congrArg a e).trans (color_at a d j)))

theorem span (a : Fin m → Fin 4) (c : Fin 4) : coreSpan (K:=ZMod p) (coords a c) =
    CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m)) (positions a c) := by
  rw [coreSpan_eq]
  congr 1
  ext i
  simpa using! Set.ext_iff.mp (range_coords a c) i

theorem core_positions (b c : Fin m → Bool) : positions (color b c) 0=sites b := by
  ext i
  cases h : b i <;> cases h' : c i <;> simp [positions,sites,color,h,h']

theorem retained_core (b c : Fin m → Bool) :
    DualMask.retained (p:=p) b = coreSpan (coords (color b c) 0) := by
  rw [span,core_positions]; rfl

theorem enlarged_positions (b c : Fin m → Bool) (i : Fin m) :
    SprinkledMask.joinMask b c i=true ↔ i ∈ Set.range (coords (color b c) 0) ∨ i ∈ Set.range (coords (color b c) 1) := by
  rw [range_coords,range_coords]
  change SprinkledMask.joinMask b c i = true ↔ i ∈ positions (color b c) 0 ∨ i ∈ positions (color b c) 1
  rw [positions, positions, Finset.mem_filter, Finset.mem_filter]
  cases h : b i <;> cases h' : c i <;> simp [SprinkledMask.joinMask,color,h,h']

theorem corrected (a : Fin m → Fin 4) (J : UpperPairs (Fin m) → ZMod p) :
    let X := scheme (ZMod p) a
    ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J =
      schur (coords a 2) (coords a 1) (coords a 0) J := scheme_correct a J

end Nonadditivity.ColorGeometry

end
end

section

/- CapacityGap.QueryMasks -/
noncomputable section
namespace Nonadditivity.QueryMasks
open CoreCompletion ChartCore RandomForm SchurProjection
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S : Type*} [Fintype I] [LinearOrder I] [Fintype S] [DecidableEq S]

theorem update (b : I → Bool) (i : I) : DualMask.retained (p:=p) (Function.update b i true) =
    DualMask.retained b ⊔ Submodule.span (ZMod p) {Pi.single i (1:ZMod p)} := by
  have setEq : (Finset.univ.filter fun k => Function.update b i true k=true) =
      insert i (Finset.univ.filter fun k => b k=true) := by
    ext k
    by_cases h : k=i <;> simp [h]
  unfold DualMask.retained maskSpan
  rw [setEq]
  simp only [Finset.coe_insert,Set.image_insert_eq,Submodule.span_insert,Pi.basisFun_apply]
  rw [sup_comm]

theorem update_of_projection (B : LinearMap.BilinForm (ZMod p) (I → ZMod p))
    (S : Submodule (ZMod p) (I → ZMod p)) (b : I → Bool)
    (U : Submodule (ZMod p) (B.orthogonal S)) (hb : DualMask.retained b = CoreMaskTwirl.total B S U)
    (i : I) (v : B.orthogonal S) (h : Pi.single i (1:ZMod p)-v.val ∈ S) :
    DualMask.retained (Function.update b i true) = CoreMaskTwirl.total B S (U ⊔ Submodule.span (ZMod p) {v}) := by
  rw [update,hb]
  simp only [CoreMaskTwirl.total,Submodule.map_sup,Submodule.map_subtype_span_singleton,←sup_assoc]
  let L := S ⊔ U.map (B.orthogonal S).subtype
  let e : I → ZMod p := Pi.single i 1
  have hc : e-v.val ∈ L := le_sup_left (a:=S) (b:=U.map (B.orthogonal S).subtype) h
  change L ⊔ Submodule.span (ZMod p) {e}=L ⊔ Submodule.span (ZMod p) {v.val}
  apply le_antisymm
  · apply sup_le le_sup_left
    rw [Submodule.span_singleton_le_iff_mem]
    have h₁ := le_sup_left (a:=L) (b:=Submodule.span (ZMod p) {v.val}) hc
    have h₂ := le_sup_right (a:=L) (b:=Submodule.span (ZMod p) {v.val}) (Submodule.mem_span_singleton_self _)
    simpa only [sub_add_cancel] using! (L⊔Submodule.span (ZMod p) {v.val}).add_mem h₁ h₂
  · apply sup_le le_sup_left
    rw [Submodule.span_singleton_le_iff_mem]
    have h₁ := le_sup_left (a:=L) (b:=Submodule.span (ZMod p) {e}) hc
    have h₂ := le_sup_right (a:=L) (b:=Submodule.span (ZMod p) {e}) (Submodule.mem_span_singleton_self _)
    simpa only [sub_sub_cancel] using! (L⊔Submodule.span (ZMod p) {e}).sub_mem h₂ h₁

section Blocks
open BlockCoordinates BlockGeometry
variable {n m : ℕ} {S : Fin n → Type*} [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]

end Blocks
end Nonadditivity.QueryMasks

end
end

section

/- CapacityGap.DeterministicEntropyGeometry -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Geometry
open Finset BlockCoordinates BlockGeometry
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime]
local notation "E" => Fin m → ZMod p
local notation "F" => Fin (n*m) → ZMod p

def form (B : Fin n → LinearMap.BilinForm (ZMod p) E) : LinearMap.BilinForm (ZMod p) F :=
  ∑ i, (B i).compl₁₂ ((LinearMap.proj i).comp (blocks n m).toLinearMap)
    ((LinearMap.proj i).comp (blocks n m).toLinearMap)

theorem form_apply (B : Fin n → LinearMap.BilinForm (ZMod p) E) (x y : F) :
    form B x y = ∑ j, B j (blocks n m x j) (blocks n m y j) := by
  simp [form, LinearMap.sum_apply]

theorem pair_left (B : Fin n → LinearMap.BilinForm (ZMod p) E) (j : Fin n) (x : E) (v : F) :
    form B (single j x) v = B j x (blocks n m v j) := by
  simp [form_apply,single,Pi.single_apply,apply_ite,ite_apply]

theorem pair_right (B : Fin n → LinearMap.BilinForm (ZMod p) E) (j : Fin n) (x : E) (v : F) :
    form B v (single j x) = B j (blocks n m v j) x := by
  simp [form_apply,single,Pi.single_apply,apply_ite]

theorem alt (B : Fin n → LinearMap.BilinForm (ZMod p) E) (ha : ∀ j, (B j).IsAlt) :
    (form B).IsAlt := fun x => by
  rw [form_apply]
  exact sum_eq_zero fun j _ => ha j (blocks n m x j)

theorem nondegenerate (B : Fin n → LinearMap.BilinForm (ZMod p) E) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) : (form B).Nondegenerate := by
  apply (alt B ha).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  apply (blocks (p:=p) n m).injective
  rw [map_zero]
  funext j
  apply (hn j).1
  intro y
  rw [← pair_right]
  exact hx _

theorem orthogonal (B : Fin n → LinearMap.BilinForm (ZMod p) E) (S : Fin n → Submodule (ZMod p) E) :
    (form B).orthogonal (lift S) = lift (fun j => (B j).orthogonal (S j)) := by
  ext x
  rw [mem_lift]
  constructor
  · intro h i y hy
    exact (pair_left B i y x).symm.trans (h _ (single_mem S i hy))
  · intro h y hy
    change form B y x=0
    rw [form_apply]
    exact sum_eq_zero (fun i _ => h i _ ((mem_lift S y).mp hy i))

theorem completed (B : Fin n → LinearMap.BilinForm (ZMod p) E) (S : Fin n → Submodule (ZMod p) E)
    (hs : ∀ i, CoreCompletion.radical (B i) (S i)=⊥) :
    CoreCompletion.radical (form B) (lift S)=⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx,ho⟩
  apply (blocks (p:=p) n m).injective
  rw [map_zero]
  funext i
  have hh : blocks n m x i ∈ CoreCompletion.radical (B i) (S i) :=
    ⟨(mem_lift S x).mp hx i,fun y hy => (pair_right B i y x).symm.trans (ho _ (single_mem S i hy))⟩
  rwa [hs i] at hh

open RandomForm SchurProjection ChartWords
open scoped Classical Matrix
section Schur
variable {S A : Fin n → Type*}
    [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)] [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
variable (J : Fin n → UpperPairs (Fin m) → ZMod p) (core : ∀ i,S i ↪ Fin m) (col : ∀ i,A i ↪ Fin m)
    (hd : ∀ i s a, core i s≠col i a)
    (hi : ∀ i, IsUnit ((ChartCore.matrix (J i)).submatrix (core i) (core i)).det)

abbrev oneForm (j : Fin n) := (ChartCore.matrix (J j)).toBilin'
abbrev manyForm : LinearMap.BilinForm (ZMod p) (Fin (n*m) → ZMod p) := form (oneForm J)
abbrev coreSpace := lift (fun i => coreSpan (K:=ZMod p) (core i))
abbrev rangeSpace := lift (fun i => LinearMap.range (encode (J i) (core i) (col i)))

include hi in
omit [∀ i, DecidableEq (A i)] in
theorem range_le : rangeSpace J core col ≤ (manyForm (n:=n) J).orthogonal (coreSpace core) := by
  rw [show (manyForm (n:=n) J).orthogonal (coreSpace core)=_ from orthogonal (oneForm J) _]
  intro x hx
  exact (mem_lift _ _).mpr (fun i => residual_support (J i) (core i) (col i) (hi i) ((mem_lift _ _).mp hx i))

def support := (rangeSpace J core col).comap ((manyForm (n:=n) J).orthogonal (coreSpace core)).subtype

include hi in
omit [∀ i, DecidableEq (A i)] in
theorem support_map :
    (support J core col).map ((manyForm (n:=n) J).orthogonal (coreSpace core)).subtype=rangeSpace J core col := by
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩; exact hw
  · intro x hx
    exact ⟨⟨x,range_le J core col hi hx⟩,hx,rfl⟩

/-- One Fourier word is a tuple of individual block words. -/
def words : (∀ i,A i → ZMod p) ≃ₗ[ZMod p] support J core col := by
  let v (x : ∀ i,A i → ZMod p) := (blocks (p:=p) n m).symm (fun i => encode (J i) (core i) (col i) (x i))
  have hv (x) : v x ∈ rangeSpace J core col :=
    (mem_lift _ _).mpr (by intro i; simp only [v,LinearEquiv.apply_symm_apply]; exact ⟨x i,rfl⟩)
  let W : (∀ i,A i → ZMod p) →ₗ[ZMod p] support J core col :=
    { toFun := fun x => ⟨⟨v x,range_le J core col hi (hv x)⟩,hv x⟩
      map_add' := by
        intro x y
        apply Subtype.ext; apply Subtype.ext; apply (blocks (p:=p) n m).injective
        change blocks n m (v (x+y))=blocks n m (v x+v y)
        simp only [v,map_add,LinearEquiv.apply_symm_apply]
        exact funext (fun i => map_add (encode (J i) (core i) (col i)) (x i) (y i))
      map_smul' := by
        intro a x
        apply Subtype.ext; apply Subtype.ext; apply (blocks (p:=p) n m).injective
        change blocks n m (v (a • x))=blocks n m (a • v x)
        simp only [v,map_smul,LinearEquiv.apply_symm_apply]
        exact funext (fun i => map_smul (encode (J i) (core i) (col i)) a (x i)) }
  apply LinearEquiv.ofBijective W
  constructor
  · intro x y h
    have hh := congrArg (fun z : support J core col => blocks n m z.val.val) h
    change blocks n m (v x)=blocks n m (v y) at hh
    simp only [v,LinearEquiv.apply_symm_apply] at hh
    exact funext fun i => injective (J i) (core i) (col i) (hd i) (congrFun hh i)
  · intro z
    have h := (mem_lift _ _).mp z.property
    choose x hx using h
    refine ⟨x,Subtype.ext (Subtype.ext ?_)⟩
    change v x=z.val.val
    apply (blocks (p:=p) n m).symm_apply_eq.mpr
    exact funext hx

def query (j : Fin n) (i : Fin m) : (manyForm (n:=n) J).orthogonal (coreSpace core) :=
  ⟨single j (projected (J j) (core j) i),by
    rw [show (manyForm (n:=n) J).orthogonal (coreSpace core)=_ from orthogonal (oneForm J) _]
    exact single_mem _ j (projected_mem (J j) (core j) (hi j) i)⟩

/-- The residual commutator evaluates the Schur row of the actual local form. -/
theorem test (j : Fin n) {Q : Type*} [Fintype Q] [DecidableEq Q] (row : Q ↪ Fin m)
    (i : Q) (x : ∀ j,A j → ZMod p) :
    ((manyForm (n:=n) J).restrict ((manyForm (n:=n) J).orthogonal (coreSpace core)))
      (query J core hi j (row i)) (words J core col hd hi x).val =
      (SchurRectangle.schur row (col j) (core j) (J j)).toLin' (x j) i := by
  change form (oneForm J) (single j _) ((blocks n m).symm _) = _
  rw [pair_left,LinearEquiv.apply_symm_apply]
  exact ChartWords.test (J j) (core j) row (col j) (hi j) i (x j)

omit [∀ i, DecidableEq (A i)] in
theorem fresh (j : Fin n) (i : Fin m) (hS : ∀ s, i≠core j s) (hA : ∀ a, i≠col j a) :
    query J core hi j i ∉ support J core col := by
  intro h
  have hz := (mem_lift _ _).mp h j
  change blocks n m (single j (projected (J j) (core j) i)) j ∈ _ at hz
  simp only [single,LinearEquiv.apply_symm_apply,Pi.single_eq_same] at hz
  exact ResidualWords.fresh (J j) (core j) (col j) (hi j) i hS hA hz

include hi in
theorem retained (b : Fin n → Fin m → Bool)
    (hb : ∀ j i, b j i=true ↔ i∈Set.range (core j) ∨ i∈Set.range (col j)) :
    DualMask.retained (p:=p) (join b) = CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core) (support J core col) := by
  unfold CoreMaskTwirl.total
  rw [support_map J core col hi,BlockGeometry.retained,sup_lift]
  congr 1
  funext i
  rw [MaskWords.retained_split (core i) (col i) (b i) (hb i),MaskWords.split (J i) (core i) (col i)]

end Schur

open ChartCore SchurProjection RandomForm
variable {S : Fin n → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

theorem block_update (J : Fin n → UpperPairs (Fin m) → ZMod p) (core : ∀ j,S j ↪ Fin m)
    (hi : ∀ j, IsUnit ((matrix (J j)).submatrix (core j) (core j)).det)
    (b : Fin (n*m) → Bool) (U : Submodule (ZMod p) ((manyForm (n:=n) J).orthogonal (coreSpace core)))
    (hb : DualMask.retained b=CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core) U)
    (j : Fin n) (i : Fin m) : DualMask.retained (Function.update b (finProdFinEquiv (j,i)) true)=
      CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core)
        (U ⊔ Submodule.span (ZMod p) {query J core hi j i}) := by
  apply QueryMasks.update_of_projection _ _ b U hb
  have h (a : Fin n) (l : Fin m) : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) a l =
      if a=j then (Pi.single i 1 : Fin m → ZMod p) l else 0 := by
    change (Pi.single (finProdFinEquiv (j,i)) 1 : Fin (n*m) → ZMod p) (finProdFinEquiv (a,l))=_
    by_cases e : a=j <;> by_cases f : l=i <;> simp [Pi.single_apply,e,f,Prod.ext_iff]
  apply (mem_lift _ _).mpr
  intro a
  by_cases e : a=j
  · subst a
    have he : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) j=Pi.single i 1 := by funext l; simp [h]
    change blocks n m (_-single j (projected (J j) (core j) i)) j ∈ _
    rw [map_sub,Pi.sub_apply,he]
    simp only [single,LinearEquiv.apply_symm_apply,Pi.single_eq_same,projected,sub_sub_cancel]
    exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩)
  · have he : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) a=0 := by funext l; simp [h,e]
    change blocks n m (_-single j (projected (J j) (core j) i)) a ∈ _
    rw [map_sub,Pi.sub_apply,he]
    simp [single,e]

end Nonadditivity.DeterministicEntropy.Geometry

end
end

section

/- CapacityGap.PhysicalRecord -/
noncomputable section
namespace Nonadditivity.PhysicalRecord
open Finset Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]

theorem retained_bot_map (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (a : Matrix (M×R) (M×R) ℂ) :
    (ChartRecord.retained B X ha ⊥).map a = (ChartRecord.full B X ha).map a := by
  obtain ⟨C,hC⟩ := ResidualTwirl.expand_full B X ha hd a
  rw [hC,ChartRecord.map_sum,ChartRecord.map_sum]
  apply sum_congr rfl
  intro w _
  rw [ChartRecord.retained_map,ResidualTwirl.twirl_component B X ⊥ ha hn h₂,ChartRecord.full_atom B X ha hn h₂]
  simp only [Submodule.mem_bot]

theorem retained_bot (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (a : DensityMatrix (M×R)) :
    (ChartRecord.retained B X ha ⊥).output a = (ChartRecord.full B X ha).output a :=
  DensityMatrix.ext (retained_bot_map B X ha hn h₂ hd a.matrix)

variable {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation B d) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)

def masked (mask : Fin m → Bool) (a : DensityMatrix d) :=
  (MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)).output a

include h₂ hd in
/-- Fixing a completed core fixes its chart for all enlargements, all physical
inputs and all measures on those inputs. Both inequalities below concern one word ensemble. -/
theorem bounds (core : Fin m → Bool) (S : Submodule (ZMod p) (Fin m → ZMod p)) (hS : DualMask.retained core=S)
    (hcore : CoreCompletion.radical B S=⊥) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S))
      (C : Representation (B.restrict (B.orthogonal S)) s)
      (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      (∀ (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask=CoreMaskTwirl.total B S U → ∀ b : Matrix d d ℂ,
          g ((MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)).map b) =
            ResidualTwirl.twirl (B.restrict (B.orthogonal S)) C U (g b)) ∧
      ∀ (a : DensityMatrix d) (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask = CoreMaskTwirl.total B S U →
        ∃ D : U → Matrix r r ℂ,
          (∑ u, D u ⊗ₖ C.W u.val) = ((Real.sqrt (Fintype.card s):ℝ):ℂ) •
            Affinity.root (ChartTransport.state g (masked B ha hn X mask a)) ∧
          ∃ hD : ∑ u, mass (Flagged.bellAmplitude (D u))=1,
            (masked B ha hn X core a).vonNeumann-(masked B ha hn X mask a).vonNeumann ≤
              shannon (fun u => mass (Flagged.bellAmplitude (D u))) ∧
            (vectorEnsemble (fun u => Flagged.bellAmplitude (D u)) hD).holevoInformation*Real.log 2 ≤
              2*((masked B ha hn X core a).vonNeumann-Real.log (Fintype.card s)) := by
  obtain ⟨r,s,hc,A,C,g,cr,cs,hg,ht⟩ := CoreMaskTwirl.physical_chart B ha hn h₂ S hcore X hd
  let D := B.restrict (B.orthogonal S)
  have hD : D.IsAlt := fun x => ha x.val
  have hN := (residual_nondegenerate B ha hn S hcore).2.2
  have ht' (a : DensityMatrix d) (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S))
      (h : DualMask.retained mask=CoreMaskTwirl.total B S U) :
      ChartTransport.state g (masked B ha hn X mask a) = (ChartRecord.retained D C hD U).output (ChartTransport.state g a) := by
    apply DensityMatrix.ext
    exact (ht mask U h a.matrix).trans (ChartRecord.retained_map D C hD U _).symm
  refine ⟨r,s,C,g,cr,cs,ht,?_⟩
  intro a mask U h
  have full : ChartTransport.state g (masked B ha hn X core a) = (ChartRecord.full D C hD).output (ChartTransport.state g a) := by
    rw [←retained_bot D C hD hN h₂ cs]
    exact ht' a core ⊥ (by simpa [CoreMaskTwirl.total] using! hS)
  obtain ⟨F,hF,b,hw,hm⟩ := ChartRecord.entropy_bounds D C hD U hN h₂ cs (ChartTransport.state g a)
  refine ⟨F,(ht' a mask U h).symm ▸ hF,b,?_,?_⟩
  · rwa [←ht' a mask U h,←full,ChartTransport.entropy,ChartTransport.entropy] at hw
  · rwa [ChartRecord.memory_entropy D C hD U hN h₂ cs,←full,ChartTransport.entropy] at hm

end Nonadditivity.PhysicalRecord

end
end

section

/- CapacityGap.RecordInformation -/
noncomputable section
namespace Nonadditivity.FourierRecord
open QIT Entropy
open scoped Matrix NNReal
variable {D W : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
/-- Convert the exact Fourier ensemble's Holevo information in bits to the
natural-log entropy difference consumed by physical list recovery. -/
theorem information_nats (v : W → D → ℂ) (hv : ∑ w,mass (v w)=1) :
    (vectorEnsemble v hv).holevoInformation * Real.log 2 =
      (DensityMatrix.mixture (fun w => mass (v w)) (fun w => mass_nonneg (v w)) hv (fun w => ket (v w))).vonNeumann -
        ∑ w,mass (v w)*(ket (v w)).vonNeumann := by
  let μ := fun w => mass (v w)
  let β := DensityMatrix.mixture μ (fun w => mass_nonneg (v w)) hv (fun w => ket (v w))
  have hb : (vectorEnsemble v hv).averageState=FlagEntropy.toState β := by
    apply QIT.State.ext
    rw [QIT.Ensemble.averageState_matrix]
    change (∑ w, (⟨mass (v w),mass_nonneg _⟩:ℝ≥0) • (ket (v w)).matrix) = β.matrix
    rw [show β.matrix=∑ w, (μ w:ℂ) • (ket (v w)).matrix from rfl]
    apply Finset.sum_congr rfl
    intro w _
    rfl
  rw [QIT.Ensemble.holevoInformation_def,sub_mul,hb,FlagEntropy.toState_entropy,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  change μ w*(FlagEntropy.toState (ket (v w))).vonNeumann*Real.log 2=_
  rw [mul_assoc,FlagEntropy.toState_entropy]

end Nonadditivity.FourierRecord

end
end

section

/- CapacityGap.PhysicalQueries -/
noncomputable section
namespace Nonadditivity.PhysicalQueries
open QIT Entropy Channels CoreTensor FourierRecord PhysicalRecord
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder
universe w
variable {p m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

omit [Nonempty d] in
private theorem transported_sqrt {e : Type*} [Fintype e] [DecidableEq e]
    (g : CMatrix d ≃⋆ₐ[ℂ] CMatrix e) (a : DensityMatrix d) :
    g (CFC.sqrt a.matrix)=CFC.sqrt (ChartTransport.state g a).matrix := by
  rw [←Affinity.root_eq_cfc a]
  have h := CFC.sqrt_mul_self (g (Affinity.root a)) (ChartTransport.positive g (Affinity.root_psd a)).nonneg
  rw [←map_mul,Affinity.root_sq] at h
  exact h.symm

omit [Nonempty d] in
private theorem transported_scalar {e : Type*} [Fintype e] [DecidableEq e]
    (g : CMatrix d ≃⋆ₐ[ℂ] CMatrix e) (k : ℝ) :
    g (k • (1:CMatrix d))=k • (1:CMatrix e) := by
  change g ((k:ℂ) • (1:CMatrix d))=(k:ℂ) • (1:CMatrix e)
  rw [map_smul,map_one]

variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation B d) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)

include h₂ hd in
/-- The chart is fixed at the completed core, before the density, enlargement
and query family. A single coefficient family both witnesses the entropy
bounds and supplies the word states measured at every query. -/
theorem common (core : Mask) (S : Submodule (ZMod p) (Fin m → ZMod p)) (hS : DualMask.retained core=S)
    (hcore : CoreCompletion.radical B S=⊥) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S)),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      ∀ (a : DensityMatrix d) (mask : Mask) (U : Submodule (ZMod p) (B.orthogonal S)),
      DualMask.retained mask=CoreMaskTwirl.total B S U →
      ∃ (C : U → CMatrix r) (hC : ∑ w,mass (Flagged.bellAmplitude (C w))=1),
        (masked B ha hn X core a).vonNeumann-(masked B ha hn X mask a).vonNeumann ≤
          shannon (fun w => mass (Flagged.bellAmplitude (C w))) ∧
        (DensityMatrix.mixture (fun w => mass (Flagged.bellAmplitude (C w)))
          (fun _ => mass_nonneg _) hC (fun w => ket (Flagged.bellAmplitude (C w)))).vonNeumann -
          (∑ w,mass (Flagged.bellAmplitude (C w))*(ket (Flagged.bellAmplitude (C w))).vonNeumann) ≤
          (PhysicalSprinkling.sites core).card*Real.log (p:ℝ) -
            2*(Real.log (Fintype.card d)-(masked B ha hn X core a).vonNeumann) ∧
        ∀ (Q : Type w) (loc : Q → Fin m) (v : Q → B.orthogonal S), (∀ i,v i∉U) →
        ∀ (P : Q → CMatrix d) (k : ℝ), 0<k →
        (∀ i,0≤P i ∧ P i≤1) →
        (∀ i, (MaskAction.conditionalChannel core (DualMask.displacement B ha hn X)).map (P i) ≤ k • 1) →
        (∀ i, (MaskAction.conditionalChannel (Function.update core (loc i) true)
          (DualMask.displacement B ha hn X)).map (P i)=P i) →
        (∀ i,DualMask.retained (Function.update core (loc i) true)=
          CoreMaskTwirl.total B S (Submodule.span (ZMod p) {v i})) →
        (∀ i,DualMask.retained (Function.update mask (loc i) true)=
          CoreMaskTwirl.total B S (U ⊔ Submodule.span (ZMod p) {v i})) →
        ∃ A : Q → ZMod p → CMatrix (r×r),
          (∀ i y,0≤A i y ∧ A i y≤1) ∧ (∀ i,(∑ y,A i y)≤((p:ℝ)*k) • 1) ∧
          ∀ i,
          let α := masked B ha hn X (Function.update mask (loc i) true) a
          let old := masked B ha hn X (Function.update core (loc i) true) a
          let b := masked B ha hn X mask a
          (α.matrix*P i).trace=(old.matrix*P i).trace ∧
          k*(∑ w,mass (Flagged.bellAmplitude (C w))*((ket (Flagged.bellAmplitude (C w))).matrix*
            A i ((B.restrict (B.orthogonal S)) (v i) w.val)).trace.re) =
            (P i*CFC.sqrt b.matrix*P i*CFC.sqrt b.matrix).trace.re := by
  obtain ⟨r,s,Y,g,cr,cs,ht,hbounds⟩ := PhysicalRecord.bounds B ha hn h₂ X hd core S hS hcore
  let F := B.restrict (B.orthogonal S)
  have ha' : F.IsAlt := fun z => ha z.val
  have hn' := (CoreTensor.residual_nondegenerate B ha hn S hcore).2.2
  let T (mask : Mask) := MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)
  have hmap (mask : Mask) (U : Submodule (ZMod p) (B.orthogonal S))
      (h : DualMask.retained mask=CoreMaskTwirl.total B S U) (b : CMatrix d) :
      g ((T mask).map b)=(ChartRecord.retained F Y ha' U).map (g b) :=
    (ht mask U h b).trans (ChartRecord.retained_map F Y ha' U _).symm
  have hstate (mask : Mask) (U : Submodule (ZMod p) (B.orthogonal S))
      (h : DualMask.retained mask=CoreMaskTwirl.total B S U) (a : DensityMatrix d) :
      ChartTransport.state g (masked B ha hn X mask a)=(ChartRecord.retained F Y ha' U).output (ChartTransport.state g a) :=
    DensityMatrix.ext (hmap mask U h _)
  have hfull (P : CMatrix d) : g ((T core).map P)=(ChartRecord.full F Y ha').map (g P) :=
    (hmap core ⊥ (by simpa [CoreMaskTwirl.total] using! hS) P).trans (PhysicalRecord.retained_bot_map F Y ha' hn' h₂ cs _)
  refine ⟨r,s,cr,cs,?_⟩
  intro a mask U hu
  obtain ⟨C,eC,hC,hgain,hmem⟩ := hbounds a mask U hu
  have cnt : Fintype.card (DualMask.retained (p:=p) core)=Fintype.card r*Fintype.card r := by rw [hS]; exact cr
  rw [information_nats,BlockCompletion.memory g core cnt] at hmem
  refine ⟨C,hC,hgain,hmem,?_⟩
  intro Q loc v fresh P k hk hP hpack hfix hline hext
  have each (i : Q) := ChartQuery.supported_tests F Y ha' hn' h₂ cs (ChartTransport.state g a)
    (v i) (fun h => fresh i (h ▸ U.zero_mem)) (g (P i))
    (by simpa only [map_zero] using! ChartTransport.order g (hP i).1)
    (by simpa only [map_one] using! ChartTransport.order g (hP i).2) k hk
    (by rw [←hmap _ _ (hline i),show (T (Function.update core (loc i) true)).map (P i)=P i from hfix i])
    (by rw [←hfull (P i),←transported_scalar g k]; exact ChartTransport.order g (hpack i))
  choose A hA hK hit using each
  refine ⟨A,hA,hK,?_⟩
  intro i
  have hi := hit i U (fresh i)
  dsimp only at hi
  rw [←hstate _ _ (hline i),←hstate _ _ (hext i),←hstate _ _ hu] at hi
  have acc := hi.2 C eC
  have pull (z : DensityMatrix d) : ((ChartTransport.state g z).matrix*g (P i)).trace=(z.matrix*P i).trace := by
    change (g z.matrix*g (P i)).trace=_
    rw [←map_mul,ChartTransport.trace]
  refine ⟨(pull _).symm.trans (hi.1.trans (pull _)),?_⟩
  rw [←transported_sqrt g (masked B ha hn X mask a)] at acc
  simpa only [←map_mul,ChartTransport.trace] using! acc

end Nonadditivity.PhysicalQueries

end
end

section

/- CapacityGap.SprinklingChart -/
noncomputable section
namespace Nonadditivity.SprinklingChart
open CoreTensor DualMask BlockCoordinates
open scoped Classical Matrix
variable {p m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (h₂ : (2:ZMod p)≠0) (X : Representation B d)
    (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)

/-- The fixed symplectic representation supplies the channel's physical displacements. -/
def system : PhysicalSprinkling.System p m d where
  U := displacement B ha hn X
  W := X.W
  card := by simpa only [pow_two] using! hd
  orth v w := by simpa only [eq_comm] using! WeylBasis.orthogonal B X.W ha X.mul X.adjoint X.trace v w
  conj := conjugation B ha hn h₂ X
  mul y z := by
    let e := dual B hn
    refine ⟨ZMod.stdAddChar (B (-e y) (-e z)/2),?_,?_⟩
    · rw [ZMod.stdAddChar_apply]
      exact Circle.normSq_coe _
    · change X.W (-e y)*X.W (-e z)=_ • X.W (-e (y+z))
      simpa only [map_add,neg_add] using! X.mul (-e y) (-e z)

theorem dot_blocks (n : ℕ) (y v : Fin (n*m) → ZMod p) :
    ∑ k, y k*v k = ∑ i, ∑ j, blocks n m y i j * blocks n m v i j := by
  calc
    _ = ∑ k : Fin n × Fin m, y (finProdFinEquiv k) * v (finProdFinEquiv k) :=
      (finProdFinEquiv.sum_comp (fun k => y k*v k)).symm
    _ = _ := Fintype.sum_prod_type _

end Nonadditivity.SprinklingChart

end
end

section

/- CapacityGap.RecoveryFrame -/
noncomputable section
namespace Nonadditivity.LocalChart

open Finset CoreTensor ColorGeometry SchurRectangle
open scoped Classical

structure RecoveryFrame (p m : ℕ) [Fact p.Prime] where
  J : RandomForm.UpperPairs (Fin m) → ZMod p
  R : Type
  [finite : Fintype R]
  [decEq : DecidableEq R]
  [nonempty : Nonempty R]
  two_ne_zero : (2 : ZMod p) ≠ 0
  regular_form : (ChartCore.matrix J).toBilin'.Nondegenerate
  physical : Representation (ChartCore.matrix J).toBilin' R
  cardinality : Fintype.card (Fin m → ZMod p) = Fintype.card R * Fintype.card R
  C : (Fin m → Bool) → Finset (Fin m)
  contains : ∀ b, Collision.trueSites b ⊆ C b
  core_regular : ∀ b, CoreCompletion.radical (ChartCore.matrix J).toBilin'
    (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m)) (C b)) = ⊥
  wordCount : ℕ
  wordCount_pos : 0 < wordCount
  lists : ∀ a ∈ regular p m, ∀ Z : Fin (positions a 2).card → Finset (ZMod p),
    (∀ i, (Z i).card ≤ ⌈(p : ℝ)^((7 : ℝ)/8)⌉₊) →
    (univ.filter fun x : Fin (positions a 1).card → ZMod p =>
      (schur (coords a 2) (coords a 1) (coords a 0) J).toLin' x ∈
        ListRecovery.agreeing Z (scheme (ZMod p) a).threshold).card ≤ wordCount

attribute [instance] RecoveryFrame.finite RecoveryFrame.decEq RecoveryFrame.nonempty

variable {p m g : ℕ} [Fact p.Prime]

end Nonadditivity.LocalChart

end
end

section

/- CapacityGap.DeterministicEntropyPhysical -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset RandomForm PhysicalSprinkling BlockGeometry BlockCoordinates ColorGeometry LocalChart
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool

def localMask (b : Mask) (j : Fin n) := bits ((A j).C (sectionMask b j))
def coreMask (b : Mask) : Mask := join (localMask A b)
def color (b c : Mask) (j : Fin n) := RegularMasks.color (localMask A b j) (sectionMask c j)
abbrev idx (b c : Mask) (t : Fin 4) (j : Fin n) := coords (color A b c j) t

theorem core_at (b : Mask) (j : Fin n) (i : Fin m) :
    coreMask A b (finProdFinEquiv (j,i))=localMask A b j i := by
  simp [coreMask,join]

theorem core_eq (b c : Mask) :
    DualMask.retained (p:=p) (coreMask A b) = Geometry.coreSpace (idx A b c 0) := by
  rw [coreMask,BlockGeometry.retained]
  congr 1
  funext j
  exact ColorGeometry.retained_core (localMask A b j) (sectionMask c j)

theorem local_core (b c : Mask) (j : Fin n) :
    CoreCompletion.radical (Geometry.oneForm (fun i => (A i).J) j) (SchurProjection.coreSpan (idx A b c 0 j)) = ⊥ := by
  change CoreCompletion.radical (Geometry.oneForm (fun i => (A i).J) j) (SchurProjection.coreSpan (K:=ZMod p) (coords (RegularMasks.color (localMask A b j) (sectionMask c j)) 0))=⊥
  rw [ColorGeometry.span,ColorGeometry.core_positions,show sites (localMask A b j)=_ from sites_bits _]
  exact (A j).core_regular _

theorem completed (b c : Mask) :
    CoreCompletion.radical (Geometry.manyForm (n:=n) (fun i => (A i).J)) (Geometry.coreSpace (idx A b c 0))=⊥ :=
  Geometry.completed _ _ (local_core A b c)

theorem invertible (b c : Mask) (j : Fin n) :
    IsUnit ((ChartCore.matrix (A j).J).submatrix (idx A b c 0 j) (idx A b c 0 j)).det :=
  SchurProjection.minor_isUnit (A j).J _ (A j).two_ne_zero (local_core A b c j)

theorem disjoint (b c : Mask) (j : Fin n) (k t) : idx A b c 0 j k≠idx A b c 1 j t :=
  away _ (by decide : (0:Fin 4)≠1) _ _

/-- Every enlarged physical mask equals the completed core plus the retained tuple of words. -/
theorem enlarged (b c : Mask) :
    DualMask.retained (p:=p) (SprinkledMask.joinMask (coreMask A b) c) =
    CoreMaskTwirl.total (Geometry.manyForm (n:=n) (fun i => (A i).J)) (Geometry.coreSpace (idx A b c 0))
      (Geometry.support (fun i => (A i).J) (idx A b c 0) (idx A b c 1)) := by
  let z (j : Fin n) := SprinkledMask.joinMask (localMask A b j) (sectionMask c j)
  have he : SprinkledMask.joinMask (coreMask A b) c = join z := by
    funext k
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    change (coreMask A b (finProdFinEquiv (j,i)) || c (finProdFinEquiv (j,i))) =
      z (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1 _
    rw [core_at,Equiv.symm_apply_apply]
    rfl
  rw [he]
  exact Geometry.retained (fun i => (A i).J) _ _ (invertible A b c) z (fun j => enlarged_positions _ _)

abbrev words (b c : Mask) := Geometry.words (fun i => (A i).J) (idx A b c 0) (idx A b c 1) (disjoint A b c) (invertible A b c)
abbrev query (b c : Mask) (j : Fin n) (i) := Geometry.query (fun i => (A i).J) (idx A b c 0) (invertible A b c) j (idx A b c 2 j i)

/-- The one-block query of the selected finite chart acts on its own word by exactly
the rectangle used in the list event, even on entangled many-block inputs. -/
theorem test (b c : Mask) (j : Fin n) (i) (x : ∀ j,Fin (SchurRectangle.positions (color A b c j) 1).card → ZMod p) :
    let B := Geometry.manyForm (n:=n) (fun i => (A i).J)
    let Y := SchurRectangle.scheme (ZMod p) (color A b c j)
    (B.restrict (B.orthogonal (Geometry.coreSpace (idx A b c 0)))) (query A b c j i) (words A b c x).val =
      (ListRecovery.correctedRectangle Y.row Y.col Y.disjoint Y.correction (A j).J).toLin' (x j) i := by
  dsimp only
  rw [ColorGeometry.corrected]
  exact Geometry.test (fun i => (A i).J) _ _ (disjoint A b c) (invertible A b c) j _ i x

theorem fresh (b c : Mask) (j : Fin n) (i) :
    query A b c j i ∉ Geometry.support (fun i => (A i).J) (idx A b c 0) (idx A b c 1) :=
  Geometry.fresh (fun i => (A i).J) _ _ (invertible A b c) _ _ (away _ (by decide : (2:Fin 4)≠0) i) (away _ (by decide : (2:Fin 4)≠1) i)

section Word
open SchurRectangle
variable (b c : Fin (n*m) → Bool)

abbrev V (j : Fin n) := Fin (positions (color A b c j) 1).card → ZMod p
abbrev q (j : Fin n) := (positions (color A b c j) 2).card
abbrev W := Geometry.support (fun i => (A i).J) (idx A b c 0) (idx A b c 1)

def coordinate (j : Fin n) (w : W A b c) : V A b c j := (words A b c).symm w j

theorem separates (x y : W A b c) (h : ∀ j, coordinate A b c j x=coordinate A b c j y) : x=y :=
  (words A b c).symm.injective (funext h)

def parity (j : Fin n) (i : Fin (q A b c j)) : V A b c j →ₗ[ZMod p] ZMod p :=
  (LinearMap.proj i).comp ((schur (idx A b c 2 j) (idx A b c 1 j) (idx A b c 0 j) (A j).J).toLin')

theorem physical (j : Fin n) (i : Fin (q A b c j)) (w : W A b c) :
    let B := Geometry.manyForm (n:=n) (fun i => (A i).J)
    (B.restrict (B.orthogonal (Geometry.coreSpace (idx A b c 0)))) (query A b c j i) w.val =
      parity A b c j i (coordinate A b c j w) := by
  have h := test A b c j i ((words A b c).symm w)
  dsimp only at h
  rw [LinearEquiv.apply_symm_apply,ColorGeometry.corrected] at h
  exact h

end Word
open QIT Entropy Channels SprinkledMask FourierRecord
open scoped MatrixOrder ComplexOrder
structure Record (b c : Mask) where
  ret : Submodule (ZMod p) (Geometry.coreSpace (p := p) (idx A b c 0))
  coeff : W A b c → CMatrix ret
  unitMass : ∑ w, mass (Flagged.bellAmplitude (coeff w)) = 1
  effect : ∀ j, Fin (q A b c j) → ZMod p → CMatrix (ret × ret)

namespace Record
variable {A : Fin n → RecoveryFrame p m} {b c : Fin (n*m) → Bool} (R : Record A b c)

def prob (w : W A b c) := mass (Flagged.bellAmplitude (R.coeff w))
theorem prob_nonneg (w : W A b c) : 0 ≤ R.prob w := mass_nonneg _
def density (w : W A b c) := ket (Flagged.bellAmplitude (R.coeff w))
def information := (DensityMatrix.mixture R.prob R.prob_nonneg R.unitMass R.density).vonNeumann -
    ∑ w, R.prob w * (R.density w).vonNeumann

def error (j : Fin n) (i : Fin (q A b c j)) := ∑ w, R.prob w *
  (1 - ((R.density w).matrix * R.effect j i (parity A b c j i (coordinate A b c j w))).trace.re)

end Record

abbrev rowIndex (b c : Mask) (j : Fin n) (i : Fin (q A b c j)) :=
  finProdFinEquiv (j,idx A b c 2 j i)

theorem row_outside (b c : Mask) (j : Fin n) (i : Fin (q A b c j)) :
    coreMask A b (rowIndex A b c j i) = false := by
  have h := ColorGeometry.color_at (color A b c j) 2 i
  change (if localMask A b j (idx A b c 2 j i) then 0 else if LocalChart.sectionMask c j (idx A b c 2 j i) then 1 else 2:Fin 4)=2 at h
  rw [rowIndex,core_at]
  cases e : localMask A b j (idx A b c 2 j i) <;> simp_all

theorem index_of_outside (b c : Mask) (k : Fin (n*m)) (h : joinMask (coreMask A b) c k=false) :
    ∃ j : Fin n, ∃ i : Fin (q A b c j), rowIndex A b c j i = k := by
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective k
  have he : color A b c j l=2 := by
    simp only [joinMask,core_at] at h
    cases h₁ : localMask A b j l <;> cases h₂ : c (finProdFinEquiv (j,l)) <;>
      simp_all [color,RegularMasks.color,LocalChart.sectionMask]
  have hr : l ∈ Set.range (idx A b c 2 j) := by
    rw [show Set.range (idx A b c 2 j) = (SchurRectangle.positions (color A b c j) 2 : Set (Fin m)) from ColorGeometry.range_coords _ _]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  obtain ⟨i,hi⟩ := hr
  exact ⟨j,i,by rw [rowIndex,hi]⟩

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
abbrev F := Geometry.manyForm (fun i => (A i).J)
theorem alternating : (F A).IsAlt :=
  Geometry.alt _ (fun i => ChartCore.matrix_isAlt (A i).J (A i).two_ne_zero)
theorem nonsingular : (F A).Nondegenerate :=
  Geometry.nondegenerate _ (fun i => ChartCore.matrix_isAlt (A i).J (A i).two_ne_zero)
    (fun i => (A i).regular_form)

variable (Y : CoreTensor.Representation (F A) d)
abbrev noise := DualMask.displacement (F A) (alternating A) (nonsingular A) Y
abbrev output (ρ : DensityMatrix d) (b : Mask) :=
  PhysicalRecord.masked (F A) (alternating A) (nonsingular A) Y b ρ
def residualRejection (z : DensityMatrix d) (P : CMatrix d) (k : ℝ) : ℝ :=
  1-(P*CFC.sqrt z.matrix*P*CFC.sqrt z.matrix).trace.re/k

set_option maxHeartbeats 1200000 in
/-- One witness gives the entropy, Holevo information, and Born errors for the same
Fourier coefficient distribution at the given masks. No recovery inequality is assumed. -/
theorem fourier_record (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
    (ρ : DensityMatrix d) (b c : Mask)
    (P : Fin (n*m) → CMatrix d) (k : ℝ) (hk : 0 < k)
    (tests : ∀ i, coreMask A b i=false → 0≤P i ∧ P i≤1 ∧
      (MaskAction.conditionalChannel (Function.update (coreMask A b) i true) (noise A Y)).map (P i)=P i ∧
      (MaskAction.conditionalChannel (coreMask A b) (noise A Y)).map (P i)≤k • 1) :
    let f := fun mask : Mask => Real.log (Fintype.card d)-(output A Y ρ mask).vonNeumann
    let base := coreMask A b
    let mask := joinMask base c
    let z := output A Y ρ mask
    ∃ R : Record A b c,
      f mask - f base ≤ shannon R.prob ∧
      R.information ≤ (sites base).card * Real.log p - 2*f base ∧
      (∀ j i y, 0 ≤ R.effect j i y ∧ R.effect j i y ≤ 1) ∧
      (∀ j i, ∑ y, R.effect j i y ≤ ((p:ℝ)*k) • 1) ∧
      (∀ j i, R.error j i = residualRejection z (P (rowIndex A b c j i)) k) ∧
      ∀ i, mask i=false →
        ((output A Y ρ (Function.update mask i true)).matrix * P i).trace =
        ((output A Y ρ (Function.update base i true)).matrix * P i).trace := by
  intro f base mask z
  let F := F A
  let S := Geometry.coreSpace (p:=p) (idx A b c 0)
  let U := W A b c
  obtain ⟨r, s, _, _, make⟩ := PhysicalQueries.common F (alternating A) (nonsingular A)
    h₂ Y hd base S (core_eq A b c) (completed A b c)
  obtain ⟨C, hμ, hgain, hmem, chooseTests⟩ := make ρ mask U (enlarged A b c)
  let I := Σ j, Fin (q A b c j)
  let v (e : I) := query A b c e.1 e.2
  let loc (e : I) := rowIndex A b c e.1 e.2
  have prop (e : I) := tests (loc e) (row_outside A b c e.1 e.2)
  have ln (e : I) : DualMask.retained (Function.update base (loc e) true) =
      CoreMaskTwirl.total F S (Submodule.span (ZMod p) {v e}) := by
    have hb : DualMask.retained (p:=p) base = CoreMaskTwirl.total F S ⊥ := by
      simpa [CoreMaskTwirl.total] using! core_eq A b c
    simpa only [bot_sup_eq] using! Geometry.block_update (fun i => (A i).J) (idx A b c 0) (invertible A b c) base ⊥ hb e.1 (idx A b c 2 e.1 e.2)
  have en (e : I) := Geometry.block_update (fun i => (A i).J) (idx A b c 0) (invertible A b c) mask U
    (enlarged A b c) e.1 (idx A b c 2 e.1 e.2)
  obtain ⟨E, effect, pack, hit⟩ := chooseTests I loc v (fun e => fresh A b c e.1 e.2)
    (fun e => P (loc e)) k hk (fun e => ⟨(prop e).1,(prop e).2.1⟩)
    (fun e => (prop e).2.2.2) (fun e => (prop e).2.2.1) ln en
  let R : Record A b c := ⟨r,C,hμ,fun j i => E ⟨j,i⟩⟩
  refine ⟨R, ?_, hmem, fun j i => effect ⟨j,i⟩, fun j i => pack ⟨j,i⟩, ?_, ?_⟩
  · change _ - _ - (_ - _) ≤ _
    change (output A Y ρ base).vonNeumann - (output A Y ρ mask).vonNeumann ≤ shannon R.prob at hgain
    linarith only [hgain]
  · intro j i
    have hh := (hit ⟨j,i⟩).2
    change k * (∑ w, R.prob w * ((R.density w).matrix * R.effect j i
      ((F.restrict (F.orthogonal S)) (v ⟨j,i⟩) w.val)).trace.re) =
      (P (loc ⟨j,i⟩)*CFC.sqrt z.matrix*P (loc ⟨j,i⟩)*CFC.sqrt z.matrix).trace.re at hh
    simp_rw [show ∀ w : U, (F.restrict (F.orthogonal S)) (v ⟨j,i⟩) w.val =
      parity A b c j i (coordinate A b c j w) from physical A b c j i] at hh
    rw [Record.error,residualRejection,←hh]
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,show ∑ w, R.prob w = 1 from R.unitMass]
    field_simp
  · intro i hi
    obtain ⟨j,i,rfl⟩ := index_of_outside A b c i hi
    exact (hit ⟨j,i⟩).1

end Nonadditivity.DeterministicEntropy.Physical

end
end

section

/- CapacityGap.DeterministicEntropyTrial -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling SprinkledMask RegularMasks
open MaskDerivative Finset BlockCoordinates BlockGeometry
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool

def completion (b : Mask) := sites (coreMask A b)
theorem completion_bits (b : Mask) : bits (completion A b)=coreMask A b := bits_sites _

theorem contains (b : Mask) : sites b ⊆ completion A b := by
  intro i hi
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective i
  have hit : i ∈ (A j).C (sectionMask b j) := by
    apply (A j).contains
    unfold Collision.trueSites
    unfold sites at hi
    exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hi).2⟩
  unfold completion sites
  refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [core_at, localMask, bits, decide_eq_true_eq]
  exact hit

theorem completion_card (b : Mask) :
    (completion A b).card = ∑ j, ((A j).C (sectionMask b j)).card := by
  unfold completion sites
  rw [count_blocks]
  simp only [core_at,localMask,bits,decide_eq_true_eq, filter_mem_eq_inter, univ_inter]

theorem completion_mean (l : ℝ) :
    mean (NonadditiveMeanCore.added (completion A)) l =
      ∑ j, mean (NonadditiveMeanCore.added (A j).C) l := by
  have point (b : Mask) : NonadditiveMeanCore.added (completion A) b =
      ∑ j, NonadditiveMeanCore.added (A j).C (sectionMask b j) := by
    have card : (Collision.trueSites b).card = ∑ j, (Collision.trueSites (sectionMask b j)).card :=
      count_blocks (fun i => b i=true)
    unfold NonadditiveMeanCore.added
    have inc : Collision.trueSites b ⊆ completion A b := contains A b
    rw [Nat.cast_sub (card_le_card inc), completion_card, card]
    simp_rw [Nat.cast_sub (card_le_card ((A _).contains _))]
    push_cast
    rw [sum_sub_distrib]
  have commute (f : Fin n → Mask → ℝ) :
      mean (fun b => ∑ j, f j b) l = ∑ j, mean (f j) l := by
    simp only [mean, mul_sum]
    rw [sum_comm]
  rw [show NonadditiveMeanCore.added (completion A) =
      (fun b => ∑ j, NonadditiveMeanCore.added (A j).C (sectionMask b j)) from funext point, commute]
  exact sum_congr rfl (fun j _ => BlockAveraging.marginal _ j l)

theorem sum_rows (b c : Mask) (h : Fin (n*m) → ℝ) :
    (∑ j, ∑ i : Fin (q A b c j), h (rowIndex A b c j i)) =
      ∑ k, if joinMask (coreMask A b) c k then 0 else h k := by
  let T (k : Fin (n*m)) := if joinMask (coreMask A b) c k then 0 else h k
  change _=∑ k, T k
  rw [←finProdFinEquiv.sum_comp T,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [show (∑ i : Fin (q A b c j), h (rowIndex A b c j i)) =
    ∑ i, if color A b c j i=2 then h (finProdFinEquiv (j,i)) else 0 from
      by
        let S := SchurRectangle.positions (color A b c j) 2
        let e := (S.orderIsoOfFin rfl).toEquiv
        calc
          _ = ∑ z : S, h (finProdFinEquiv (j,z.val)) := e.sum_comp _
          _ = ∑ i ∈ S, h (finProdFinEquiv (j,i)) :=
            Finset.sum_coe_sort S (fun i => h (finProdFinEquiv (j,i)))
          _ = _ := Finset.sum_filter ..]
  apply sum_congr rfl
  intro i _
  simp only [T,joinMask,core_at,color,RegularMasks.color,sectionMask]
  by_cases h₁ : localMask A b j i=true <;> by_cases h₂ : c (finProdFinEquiv (j,i))=true <;> simp [h₁,h₂]

abbrev Assignment := (b c : Mask) → Physical.Record A b c

namespace Assignment
variable {A} (R : Assignment A)
def wordRate (l t : ℝ) := joint l t (fun b c => Entropy.shannon (R b c).prob) / ((n*m:ℕ):ℝ)
def infoRate (l t : ℝ) := joint l t (fun b c => (R b c).information) / ((n*m:ℕ):ℝ)
def errorRate (l t : ℝ) := joint l t (fun b c => ∑ j, ∑ i, (R b c).error j i) / ((n*m:ℕ):ℝ)
def Packed (k : ℝ) : Prop := ∀ b c,
  (∀ j i y, 0 ≤ (R b c).effect j i y ∧ (R b c).effect j i y ≤ 1) ∧
  (∀ j i, ∑ y, (R b c).effect j i y ≤ k • 1)
end Assignment

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
abbrev system := SprinklingChart.system (F A) (alternating A) (nonsingular A) h₂ Y hd

end Nonadditivity.DeterministicEntropy.Physical

end
end

section

/- CapacityGap.IntegratedRecovery -/
noncomputable section
namespace Nonadditivity.IntegratedRecovery
open MaskDerivative RegularMasks

theorem joint_add {s : ℕ} (l t : ℝ) (f g : (Fin s → Bool) → (Fin s → Bool) → ℝ) :
    joint l t (fun b c => f b c+g b c) = joint l t f+joint l t g := by
  simp only [joint,mean,mul_add,Finset.sum_add_distrib]

theorem joint_scale {s : ℕ} (l t a : ℝ) (f : (Fin s → Bool) → (Fin s → Bool) → ℝ) :
    joint l t (fun b c => a*f b c)=a*joint l t f := by
  have scale {k : ℕ} (g : (Fin k → Bool) → ℝ) (v : ℝ) :
      mean (fun b => a*g b) v = a*mean g v := by
    simp only [mean,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  simp only [joint,scale]

theorem joint_first {s : ℕ} (l t : ℝ) (f : (Fin s → Bool) → ℝ) :
    joint l t (fun b _ => f b)=mean f l := by
  simp only [joint,mean,← Finset.sum_mul,MaskCounts.normalized,one_mul]

theorem joint_const {s : ℕ} (l t a : ℝ) :
    joint (m:=s) l t (fun _ _ => a)=a := by
  rw [joint_first]
  simp only [mean,← Finset.sum_mul,MaskCounts.normalized,one_mul]

end Nonadditivity.IntegratedRecovery

end
end

section

/- CapacityGap.SMCoreTest -/
namespace Nonadditivity.MaskIntersection
open Channels
open scoped Matrix

/-- Completing the mask leaves its action on a local test unchanged whenever
the tested coordinate remains outside the completed mask. -/
theorem completed_mask_test {p m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ v w, ((W v)ᴴ * W w).trace = if v = w then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ j, y j * v j) • W v)
    (T C : Fin m → Bool) (extendsMask : ∀ j, T j = true → C j = true)
    (i : Fin m) (outside : C i = false) (L : Matrix d d ℂ)
    (localTest : (MaskAction.conditionalChannel (Function.update T i true) U).map L = L) :
    (MaskAction.conditionalChannel C U).map L = (MaskAction.conditionalChannel T U).map L := by
  classical
  apply eq_of_coefficients W hcard horth
  intro v
  simp only [MaskAction.conditional_coefficient U W hconj]
  by_cases kept : ∀ j, v j ≠ 0 → T j = true
  · rw [if_pos kept, if_pos (fun j hj => extendsMask j (kept j hj))]
  rw [if_neg kept]
  split_ifs with inCore
  · have absent : ¬ ∀ j, v j ≠ 0 → Function.update T i true j = true := by
      intro supported
      apply kept
      intro j hj
      have distinct : j ≠ i := by
        rintro rfl
        simpa [outside] using! inCore j hj
      simpa [Function.update_of_ne distinct] using! supported j hj
    have coefficient := MaskAction.conditional_coefficient U W hconj
      (Function.update T i true) L v
    simpa only [localTest, if_neg absent] using! coefficient
  · rfl

end Nonadditivity.MaskIntersection

end

section

/- CapacityGap.CatalogueSharpRecord -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical

open LocalChart PhysicalSprinkling SprinkledMask MaskDerivative QueryAccounting Entropy Affinity Finset
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin (n*m) → Bool

set_option maxHeartbeats 1500000 in
/-- Integrating the state's Fourier expansion over both masks produces one
record. Its mean row error is the normalized physical translated-test cost. -/
theorem sharp_common_record (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
    (ρ : DensityMatrix d) (L : Mask → Fin (n*m) → Mat d) (l t k : ℝ)
    (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1) (hk : 0<k)
    (tests : ∀ b i, 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) (noise A Y)).map (L b i)=L b i ∧
      (MaskAction.conditionalChannel b (noise A Y)).map (L b i)≤(k/p) • 1) :
    let S := system A h₂ Y hd
    let C := completion A
    let f := deficit S ρ
    let mask := fun b c => joinMask (bits (C b)) c
    let err := fun b c i => residualRejection (state S ρ (mask b c)) (L b i) (k/p)
    ∃ R : Assignment A, R.Packed k ∧
      TrialBounds.gain C f l t ≤ R.wordRate l t ∧ R.infoRate l t ≤ TrialBounds.memory C f (Real.log p) l ∧
      R.errorRate l t = average C l t err / ((n*m:ℕ):ℝ) := by
  intro S C f mask err
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' := div_pos hk hp
  have ext (b : Mask) (j : Fin (n*m)) (on : b j=true) : coreMask A b j = true := by
    rw [←completion_bits A b]
    exact decide_eq_true (contains A b (by simp [sites,on]))
  have coreTests (b : Mask) (i : Fin (n*m)) (off : coreMask A b i=false) := by
    obtain ⟨pos,con,fixed,pack⟩ := tests b i
    have incl (j : Fin (n*m)) : Function.update b i true j = true →
        Function.update (coreMask A b) i true j = true := by
      by_cases eq : j=i
      · subst j; simp
      · simpa only [Function.update_of_ne eq] using! ext b j
    have packed := MaskIntersection.completed_mask_test S.U S.W S.card S.orth S.conj b (coreMask A b)
      (ext b) i off (L b i) fixed
    exact And.intro pos (And.intro con (And.intro (SMFiniteShift.fixed_on_larger S _ _ incl _ fixed) (packed.le.trans pack)))
  choose R word info effect pack readout _ using fun (b c : Mask) =>
    fourier_record A Y h₂ hd ρ b c (L b) (k/p) hp' (coreTests b)
  refine ⟨R, fun b c => ⟨effect b c, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [show (p:ℝ)*(k/p)=k by field_simp] using! pack b c
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (n*m))
    have point (b c : Mask) : f (mask b c)-f (bits (C b)) ≤ shannon (R b c).prob := by
      simp only [mask,show ∀ b : Mask, bits (C b)=coreMask A b from completion_bits A]
      exact word b c
    exact MemoryBudget.mean_le hl fun b => MemoryBudget.mean_le ht (point b)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (n*m))
    let bound (b : Mask) := ((C b).card:ℝ)*Real.log p-2*f (bits (C b))
    have point (b c : Mask) : (R b c).information ≤ bound b := by
      simpa only [bound,show ∀ b : Mask, bits (C b)=coreMask A b from completion_bits A] using! info b c
    have integrated := MemoryBudget.mean_le hl (fun b => MemoryBudget.mean_le ht (point b))
    change RegularMasks.joint l t (fun b c => (R b c).information) ≤
      RegularMasks.joint l t (fun b _ => bound b) at integrated
    rwa [IntegratedRecovery.joint_first] at integrated
  · have rows (b c : Mask) : (∑ j, ∑ i, (R b c).error j i) =
        ∑ i, if joinMask (bits (C b)) c i then 0 else err b c i := by
      simp_rw [readout b c]
      dsimp only [err, mask]
      rw [completion_bits A b]
      exact sum_rows A b c (fun i => residualRejection (output A Y ρ (joinMask (coreMask A b) c)) (L b i) (k/p))
    change RegularMasks.joint l t (fun b c => ∑ j, ∑ i, (R b c).error j i) / ((n*m:ℕ):ℝ) = _
    simp_rw [rows]
    rfl

end Nonadditivity.DeterministicEntropy.Physical

end
end


