-- Prove2me | solution 1 for GlobalTheory.Dict.DualMark.mark_eq_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:14:38.780757+00:00
-- url     : https://prove2.me/submissions/fdde40f2-fa15-44ad-8578-93d32cce5568

import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
section
variable {R P A : Type} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]

theorem aux_nsmul_mem {I : Ideal R} {m : ℕ} (hm : (m : R) ∈ I) (z : P) : m • z ∈ I • (⊤ : Submodule R P) := by
  rw [← Nat.cast_smul_eq_nsmul R m z]
  exact Submodule.smul_mem_smul hm Submodule.mem_top

theorem aux_smul_eq {I J : Ideal R} {m : ℕ} (h : J * I ≤ Ideal.span {(m : R)}) {a : R} (ha : a ∈ J) {x : P}
    (hx : x ∈ I • (⊤ : Submodule R P)) : ∃ z, a • x = m • z := by
  refine Submodule.smul_induction_on (p := fun x => ∃ z, a • x = m • z) hx (fun b hb y _ => ?_) (fun u v hu hv => ?_)
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mul_mem_mul ha hb))
    refine ⟨r • y, ?_⟩
    rw [← mul_smul, ← hr, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
  · obtain ⟨z, hz⟩ := hu
    obtain ⟨w, hw⟩ := hv
    exact ⟨z + w, by rw [smul_add, hz, hw, smul_add]⟩

theorem aux_dvd_of_mem {s : R →+* R} {I J : Ideal R} {m : ℕ} {B : LinearMap.BilinForm ℤ P}
    (hIJ : J * I ≤ Ideal.span {(m : R)}) (hs : ∀ a ∈ I, s a ∈ J)
    (aB : ∀ (a : R) x y, B (a • x) y = B x (s a • y)) {x y : P} (hx : x ∈ I • (⊤ : Submodule R P))
    (hy : y ∈ I • (⊤ : Submodule R P)) : (m : ℤ) ∣ B x y := by
  refine Submodule.smul_induction_on (p := fun x => (m : ℤ) ∣ B x y) hx (fun a ha x' _ => ?_) (fun u v hu hv => ?_)
  · rw [aB]
    obtain ⟨z, hz⟩ := aux_smul_eq hIJ (hs a ha) hy
    rw [hz, map_nsmul, nsmul_eq_mul]
    exact Dvd.intro _ rfl
  · rw [map_add, LinearMap.add_apply]
    exact dvd_add hu hv

theorem aux_div {B : LinearMap.BilinForm ℤ P} {m : ℕ} (hm : m ≠ 0) (hB : Function.Bijective B) {u : P}
    (h : ∀ z, (m : ℤ) ∣ B u z) : ∃ w, u = m • w := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  choose q hq using h
  let φ : Module.Dual ℤ P :=
    { toFun := q
      map_add' := fun a b => by
        apply mul_left_cancel₀ hm'
        rw [mul_add, ← hq, ← hq, ← hq, map_add]
      map_smul' := fun c a => by
        apply mul_left_cancel₀ hm'
        rw [RingHom.id_apply, ← hq, map_smul, smul_eq_mul, smul_eq_mul, hq a]; ring }
  obtain ⟨w, hw⟩ := hB.2 φ
  refine ⟨w, hB.1 ?_⟩
  rw [map_nsmul, hw]
  apply LinearMap.ext
  intro z
  rw [LinearMap.smul_apply, nsmul_eq_mul]
  exact hq z

theorem aux_mem_of_dvd {s : R →+* R} {I J : Ideal R} {m : ℕ} {c : R} {B : LinearMap.BilinForm ℤ P}
    (hm : m ≠ 0) (hmI : (m : R) ∈ I) (hs' : ∀ a ∈ J, s a ∈ I)
    (hc : c ∈ I) (hc1 : c - 1 ∈ J) (hB : Function.Bijective B)
    (aB : ∀ (a : R) x y, B (a • x) y = B x (s a • y)) {x : P}
    (h : ∀ y ∈ I • (⊤ : Submodule R P), (m : ℤ) ∣ B x y) : x ∈ I • (⊤ : Submodule R P) := by
  have h1 : ∃ w, (c - 1) • x = m • w := by
    refine aux_div hm hB (fun z => ?_)
    rw [aB]
    exact h _ (Submodule.smul_mem_smul (hs' _ hc1) Submodule.mem_top)
  obtain ⟨w, hw⟩ := h1
  have e : x = c • x - (c - 1) • x := by rw [sub_smul, one_smul]; abel
  rw [e, hw]
  exact Submodule.sub_mem _ (Submodule.smul_mem_smul hc Submodule.mem_top) (aux_nsmul_mem hmI w)

theorem aux_map_mem {I : Ideal R} (f : A →ₗ[R] P) {a : A} (ha : a ∈ I • (⊤ : Submodule R A)) :
    f a ∈ I • (⊤ : Submodule R P) := by
  have h : Submodule.map f (I • (⊤ : Submodule R A)) ≤ I • (⊤ : Submodule R P) := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact h (Submodule.mem_map_of_mem ha)

theorem aux_exists_inv {I J : Ideal R} {m : ℕ} {c : R} [Module.Projective R P] (hIJ : J * I ≤ Ideal.span {(m : R)})
    (hc : c ∈ I) (hc1 : c - 1 ∈ J) (mk : A →ₗ[R] P)
    (inj : ∀ a ∈ I • (⊤ : Submodule R A), (∃ u, mk a = m • u) → ∃ b, a = m • b)
    (surj : ∀ v ∈ I • (⊤ : Submodule R P), ∃ a ∈ I • (⊤ : Submodule R A), ∃ u, v = mk a + m • u) :
    ∃ f : P →ₗ[R] A, ∀ a ∈ I • (⊤ : Submodule R A), ∃ b, f (mk a) = a + m • b := by
  let N : Submodule R A := LinearMap.range ((m : R) • (LinearMap.id : A →ₗ[R] A))
  have hN : ∀ a : A, a ∈ N ↔ ∃ b, a = m • b := by
    intro a
    constructor
    · rintro ⟨b, rfl⟩; exact ⟨b, by rw [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]⟩
    · rintro ⟨b, rfl⟩; exact ⟨b, by rw [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]⟩
  have hex : ∀ v : P, ∃ a ∈ I • (⊤ : Submodule R A), ∃ u, c • v = mk a + m • u :=
    fun v => surj _ (Submodule.smul_mem_smul hc Submodule.mem_top)
  choose g hgI gu hg using hex
  have uniq : ∀ (a a' : A), a ∈ I • (⊤ : Submodule R A) → a' ∈ I • (⊤ : Submodule R A) →
      (∃ u : P, mk a - mk a' = m • u) → (Submodule.Quotient.mk a : A ⧸ N) = Submodule.Quotient.mk a' := by
    intro a a' ha ha' hu
    rw [Submodule.Quotient.eq, hN]
    refine inj _ (Submodule.sub_mem _ ha ha') ?_
    rw [map_sub]; exact hu
  let gbar : P →ₗ[R] A ⧸ N :=
    { toFun := fun v => Submodule.Quotient.mk (g v)
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add]
        refine uniq _ _ (hgI _) (Submodule.add_mem _ (hgI _) (hgI _)) ⟨gu x + gu y - gu (x + y), ?_⟩
        have e1 := hg (x + y)
        have e2 := hg x
        have e3 := hg y
        rw [map_add, nsmul_sub, nsmul_add]
        have : mk (g (x+y)) = c • (x + y) - m • gu (x+y) := by rw [e1]; abel
        rw [this, smul_add, e2, e3]; abel
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        refine uniq _ _ (hgI _) (Submodule.smul_mem _ _ (hgI _)) ⟨r • gu x - gu (r • x), ?_⟩
        have e1 := hg (r • x)
        have e2 := hg x
        rw [map_smul, nsmul_sub]
        have : mk (g (r • x)) = c • (r • x) - m • gu (r • x) := by rw [e1]; abel
        rw [this, smul_comm c r, e2, smul_add, smul_comm r m]; abel }
  obtain ⟨f, hf⟩ := Module.projective_lifting_property N.mkQ gbar (Submodule.mkQ_surjective N)
  refine ⟨f, fun a ha => ?_⟩
  have h1 : (Submodule.Quotient.mk (f (mk a)) : A ⧸ N) = Submodule.Quotient.mk (g (mk a)) :=
    LinearMap.congr_fun hf (mk a)
  have h2 : (Submodule.Quotient.mk (g (mk a)) : A ⧸ N) = Submodule.Quotient.mk (c • a) := by
    refine uniq _ _ (hgI _) (Submodule.smul_mem _ _ ha) ⟨-(gu (mk a)), ?_⟩
    have e1 := hg (mk a)
    rw [map_smul, e1]
    module
  have h3 : (Submodule.Quotient.mk (c • a) : A ⧸ N) = Submodule.Quotient.mk a := by
    rw [Submodule.Quotient.eq, hN]
    have e : c • a - a = (c - 1) • a := by rw [sub_smul, one_smul]
    rw [e]
    exact aux_smul_eq hIJ hc1 ha
  have h4 := (h1.trans h2).trans h3
  rw [Submodule.Quotient.eq, hN] at h4
  obtain ⟨b, hb⟩ := h4
  exact ⟨b, by rw [← hb]; abel⟩
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.DualMark
variable {R P A : Type} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
variable {s : R →+* R} {I J : Ideal R} {m : ℕ} {c : R} {B : LinearMap.BilinForm ℤ P} {C : LinearMap.BilinForm ℤ A}
theorem _root_.solution (hIJ : J * I ≤ Ideal.span {(m : R)}) (hm : m ≠ 0) (hs : ∀ a ∈ I, s a ∈ J)
    (hB : Function.Bijective B) (aB : ∀ (a : R) x y, B (a • x) y = B x (s a • y))
    (sB : ∀ x y, B y x = -B x y) {mk δ mk' δ' : A →ₗ[R] P} {k : ℤ}
    (h : ∀ x, ∀ a ∈ I • (⊤ : Submodule R A), (m : ℤ) ∣ k * C x a + B (δ x) (mk a))
    (h' : ∀ x, ∀ a ∈ I • (⊤ : Submodule R A), (m : ℤ) ∣ k * C x a + B (δ' x) (mk' a))
    (hs : ∀ v, ∃ x, v - δ x ∈ I • (⊤ : Submodule R P)) (hd : ∀ x, δ x - δ' x ∈ I • (⊤ : Submodule R P))
    {a : A} (ha : a ∈ I • (⊤ : Submodule R A)) : ∃ u, mk a - mk' a = m • u  := by
  have key : ∃ w, mk a - mk' a = m • w := by
    refine aux_div hm hB (fun v => ?_)
    obtain ⟨x, hx⟩ := ‹∀ v, ∃ x, v - δ x ∈ I • (⊤ : Submodule R P)› v
    have hs0 : ∀ a ∈ I, s a ∈ J := by assumption
    have d1 : (m : ℤ) ∣ B (mk a) (v - δ x) := aux_dvd_of_mem hIJ hs0 aB (aux_map_mem mk ha) hx
    have d2 : (m : ℤ) ∣ B (mk' a) (v - δ x) := aux_dvd_of_mem hIJ hs0 aB (aux_map_mem mk' ha) hx
    have d3 : (m : ℤ) ∣ B (δ x - δ' x) (mk' a) := aux_dvd_of_mem hIJ hs0 aB (hd x) (aux_map_mem mk' ha)
    have h1 := h x a ha
    have h2 := h' x a ha
    have e : B (mk a - mk' a) v
        = B (mk a) (v - δ x) - B (mk' a) (v - δ x) - (k * C x a + B (δ x) (mk a))
          + (k * C x a + B (δ' x) (mk' a)) + B (δ x - δ' x) (mk' a) := by
      simp only [map_sub, LinearMap.sub_apply]
      rw [sB (δ x) (mk a), sB (δ x) (mk' a)]
      ring
    rw [e]
    exact dvd_add (dvd_add (dvd_sub (dvd_sub d1 d2) h1) h2) d3
  exact key

