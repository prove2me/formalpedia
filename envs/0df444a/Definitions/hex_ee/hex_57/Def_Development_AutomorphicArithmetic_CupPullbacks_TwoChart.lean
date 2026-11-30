-- Prove2me | Definitions.hex_ee.hex_57.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoChart
-- name    : Development_AutomorphicArithmetic_CupPullbacks_TwoChart
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T23:37:05.772376+00:00
-- url     : https://prove2.me/theorems/ee5700b1-a9d7-56a0-8857-74e2ed41c5cd
-- title:
--   Two Chart
-- statement:
--   Definitions and structural lemmas for Two Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoChart.lean

import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
import Definitions.hex_07.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EpiFreeBiprodDescOfZariskiLocallySurjective
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res
import Theorems.hex_e6.hex_d7.Thm_GlobalTheory_EtC_FreeMonoEpi_map_res
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_f3.hex_70.Thm_UpperTheory_P2_map_along
import Theorems.hex_04.hex_11.Thm_UpperTheory_P2_map_comp
import Theorems.hex_56.hex_41.Thm_UpperTheory_P2_map_res
import Theorems.hex_f9.hex_cf.Thm_UpperTheory_P2_prod_sx_ext
import Theorems.hex_04.hex_90.Thm_UpperTheory_P2_spc_mono
import Theorems.hex_a9.hex_ea.Thm_UpperTheory_P2_vx_along
import Theorems.hex_a9.hex_b4.Thm_UpperTheory_P2_vx_prop
import Theorems.hex_ce.hex_46.Thm_UpperTheory_P2_vx_res
import Theorems.hex_3e.hex_3e.Thm_UpperTheory_affineLine_hom_existsUnique_of_globalSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
namespace UpperTheory.P2
abbrev tA : Γ(A1, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).inv.hom Polynomial.X
theorem unimodularRow_one_isUnit {A : Type} [CommRing A] (v : Um 1 A) : IsUnit (v.1 0) := by
  have h := v.2
  rw [Set.range_unique] at h
  exact Ideal.span_singleton_eq_top.1 h
theorem span_unit_mul {A B : Type} [CommRing A] [CommRing B] {M : ℕ} (f : A →+* B) (ℓ : Fin M → A)
    (h : Ideal.span (Set.range ℓ) = ⊤) {b : B} (hb : IsUnit b) :
    Ideal.span (Set.range fun i => f (ℓ i) * b) = ⊤ := by
  obtain ⟨u, rfl⟩ := hb
  have h1 : Ideal.map f (Ideal.span (Set.range ℓ)) = ⊤ := by rw [h, Ideal.map_top]
  rw [Ideal.map_span, ← Set.range_comp] at h1
  rw [eq_top_iff, ← h1, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have : (f ∘ ℓ) i = ((↑u⁻¹ : B)) * (f (ℓ i) * u) := by
    simp [mul_comm, mul_assoc]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
def cu {Y : Spc} (c : Y ⟶ Dv 1) {p : ℕ} {T : Scheme.{0}} (y : Sx Y p T) (k : Fin (p + 1)) : Γ(T, ⊤) := (vx (y.map c) k).1 0
theorem cu_unit {Y : Spc} (c : Y ⟶ Dv 1) {p : ℕ} {T : Scheme.{0}} (y : Sx Y p T) (k) : IsUnit (cu c y k) := unimodularRow_one_isUnit _
section Lin
variable {Y : Spc} {S : Scheme.{0}} {M : ℕ} (s : Y ⟶ sch.obj S) (c : Y ⟶ Dv 1) (ℓ : Fin M → Γ(S, ⊤))
  (hℓ : Ideal.span (Set.range ℓ) = ⊤)
def pt {p : ℕ} {T : Scheme.{0}} (y : Sx Y p T) : T ⟶ S := y.map s
theorem pt_along {p r : ℕ} {T : Scheme.{0}} (y : Sx Y r T) (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk r) :
    pt s (y.along θ) = pt s y := map_along s y θ
theorem pt_res {p : ℕ} {V T : Scheme.{0}} (g : V ⟶ T) (y : Sx Y p T) : pt s (y.res g) = g ≫ pt s y := map_res s g y
theorem cu_along {p r : ℕ} {T : Scheme.{0}} (y : Sx Y r T) (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk r) (k) :
    cu c (y.along θ) k = cu c y (θ.toOrderHom k) := by
  unfold cu
  rw [map_along, vx_along]
theorem cu_res {p : ℕ} {V T : Scheme.{0}} (g : V ⟶ T) (y : Sx Y p T) (k) : cu c (y.res g) k = g.appTop.hom (cu c y k) := by
  unfold cu
  rw [map_res, vx_res]
  rfl
def linV (T : Scheme.{0}) (y : Sx Y 0 T) : Um M Γ(T, ⊤) :=
  ⟨fun i => (pt s y).appTop.hom (ℓ i) * cu c y 0, span_unit_mul _ ℓ hℓ (cu_unit c y 0)⟩
theorem cu_prop {T : Scheme.{0}} {p : ℕ} (y : Sx Y p T) {i j : Fin (p + 1)} (hij : i ≤ j) :
    ∃ u : Γ(T, ⊤)ˣ, cu c y i = u * cu c y j := by
  obtain ⟨u, hu⟩ := vx_prop (y.map c) hij
  exact ⟨u, congrFun hu 0⟩
def lin : Y ⟶ Dv M :=
  Dv.lift (linV s c ℓ hℓ)
    (fun g y => Subtype.ext (funext fun i => by
      change (pt s (y.res g)).appTop.hom (ℓ i) * cu c (y.res g) 0 = g.appTop.hom ((pt s y).appTop.hom (ℓ i) * cu c y 0)
      rw [pt_res, cu_res, Scheme.Hom.comp_appTop, map_mul]
      rfl))
    (fun T y => by
      obtain ⟨u, hu⟩ := cu_prop c y (Fin.zero_le (1 : Fin 2))
      refine ⟨u, funext fun i => ?_⟩
      have f1 : pt s (y.face 1) = pt s y := pt_along s y _
      have f0 : pt s (y.face 0) = pt s y := pt_along s y _
      have c1 : cu c (y.face 1) 0 = cu c y 0 := cu_along c y (SimplexCategory.δ 1) 0
      have c0 : cu c (y.face 0) 0 = cu c y 1 := cu_along c y (SimplexCategory.δ 0) 0
      change (pt s (y.face 1)).appTop.hom (ℓ i) * cu c (y.face 1) 0 =
        (u : Γ(T, ⊤)) * ((pt s (y.face 0)).appTop.hom (ℓ i) * cu c (y.face 0) 0)
      rw [f1, f0, c1, c0, hu]
      ring)
theorem vx_lin {p : ℕ} {T : Scheme.{0}} (y : Sx Y p T) (k) (i) :
    (vx (y.map (lin s c ℓ hℓ)) k).1 i = (pt s y).appTop.hom (ℓ i) * cu c y k := by
  change (pt s (vtx y k)).appTop.hom (ℓ i) * cu c (vtx y k) 0 = _
  have e1 : pt s (vtx y k) = pt s y := pt_along s y _
  have e2 : cu c (vtx y k) 0 = cu c y k := cu_along c y _ 0
  rw [e1, e2]
end Lin
section Chart
variable {E : Spc}
abbrev WS (E : Spc) (S : Scheme.{0}) : Spc := (sch.obj S ⨯ E) ⨯ Dv 1
def ps {S : Scheme.{0}} : WS E S ⟶ sch.obj S := prod.fst ≫ prod.fst
def pe {S : Scheme.{0}} : WS E S ⟶ E := prod.fst ≫ prod.snd
def pc {S : Scheme.{0}} : WS E S ⟶ Dv 1 := prod.snd
theorem lineSimplex_ext_of_coordinate {p : ℕ} {T : Scheme.{0}} {x y : Sx (Dv 1) p T} (h : ∀ k, (vx x k).1 0 = (vx y k).1 0) : x = y :=
  vx_ext fun k => Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h k)
theorem ws_ext {S : Scheme.{0}} {p : ℕ} {T : Scheme.{0}} {x y : Sx (WS E S) p T} (h1 : pt ps x = pt ps y)
    (h2 : x.map pe = y.map pe) (h3 : ∀ k, cu pc x k = cu pc y k) : x = y :=
  prod_sx_ext (prod_sx_ext h1 h2) (lineSimplex_ext_of_coordinate h3)
def ell (b : Fin 2) : Fin 2 → Γ(A1, ⊤) := fun i => if i = b then 1 else tA
theorem ell_span (b : Fin 2) : Ideal.span (Set.range (ell b)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨b, by simp [ell]⟩) isUnit_one
def gch (b : Fin 2) : WS E A1 ⟶ E ⨯ Dv 2 := prod.lift pe (lin ps pc (ell b) (ell_span b))
theorem vx_gch (b : Fin 2) {p : ℕ} {T : Scheme.{0}} (y : Sx (WS E A1) p T) (k) (i) :
    (vx ((y.map (gch b)).map prod.snd) k).1 i = (pt ps y).appTop.hom (ell b i) * cu pc y k := by
  rw [← map_comp, gch, prod.lift_snd, vx_lin]
theorem gch_pe (b : Fin 2) {p : ℕ} {T : Scheme.{0}} (y : Sx (WS E A1) p T) : (y.map (gch b)).map prod.fst = y.map pe := by
  rw [← map_comp, gch, prod.lift_fst]
theorem vx_gch_self (b : Fin 2) {p : ℕ} {T : Scheme.{0}} (y : Sx (WS E A1) p T) (k) :
    (vx ((y.map (gch b)).map prod.snd) k).1 b = cu pc y k := by
  rw [vx_gch]
  simp [ell]
theorem vx_gch_other (b i : Fin 2) (hi : i ≠ b) {p : ℕ} {T : Scheme.{0}} (y : Sx (WS E A1) p T) (k) :
    (vx ((y.map (gch b)).map prod.snd) k).1 i = (pt ps y).appTop.hom tA * cu pc y k := by
  rw [vx_gch]
  simp [ell, hi]
theorem other (b : Fin 2) : ∃ i : Fin 2, i ≠ b ∧ ∀ j : Fin 2, j = b ∨ j = i := by
  fin_cases b
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
instance gch_mono (b : Fin 2) : Mono (gch (E := E) b) := by
  refine spc_mono _ fun p T x y h => ?_
  have hc : ∀ k, cu pc x k = cu pc y k := by
    intro k
    rw [← vx_gch_self b x k, ← vx_gch_self b y k, h]
  obtain ⟨i, hi, -⟩ := other b
  have ha : (pt ps x).appTop.hom tA = (pt ps y).appTop.hom tA := by
    have := vx_gch_other b i hi x 0
    rw [h, vx_gch_other b i hi y 0, hc 0] at this
    exact ((cu_unit pc y 0).mul_left_inj).1 this.symm
  refine ws_ext ?_ ?_ hc
  · exact (UpperTheory.affineLine_hom_existsUnique_of_globalSection T _).unique rfl ha.symm
  · rw [← gch_pe b x, ← gch_pe b y, h]
def wc {S : Scheme.{0}} (T : Scheme.{0}) (y : Sx (WS E S) 0 T) : (Γ(T, ⊤))ˣ := (cu_unit pc y 0).unit
def affineLineMorphismOfSection {T : Scheme.{0}} (a : Γ(T, ⊤)) : T ⟶ A1 := (UpperTheory.affineLine_hom_existsUnique_of_globalSection T a).exists.choose
def mkW {Y : Spc} {S : Scheme.{0}} (s : Y ⟶ sch.obj S) (e : Y ⟶ E) (c : Y ⟶ Dv 1) : Y ⟶ WS E S := prod.lift (prod.lift s e) c
section Overlap
variable (q : ℕ) [NeZero q]
def jA : Gq q ⟶ A1 := affineLineMorphismOfSection ((tq q : (Γ(Gq q, ⊤))ˣ) : Γ(Gq q, ⊤))
def jB : Gq q ⟶ A1 := affineLineMorphismOfSection (((tq q)⁻¹ : (Γ(Gq q, ⊤))ˣ) : Γ(Gq q, ⊤))
def tv {p : ℕ} {T : Scheme.{0}} (y : Sx (WS E (Gq q)) p T) : (Γ(T, ⊤))ˣ :=
  Units.map (pt ps y).appTop.hom.toMonoidHom (tq q)
theorem tq_span : Ideal.span (Set.range fun _ : Fin 1 => ((tq q : (Γ(Gq q, ⊤))ˣ) : Γ(Gq q, ⊤))) = ⊤ := by
  rw [Set.range_const, Ideal.span_singleton_eq_top]
  exact (tq q).isUnit
def cA : WS E (Gq q) ⟶ WS E A1 :=
  mkW (ps ≫ sch.map (jB q)) pe (lin ps pc (fun _ => ((tq q : (Γ(Gq q, ⊤))ˣ) : Γ(Gq q, ⊤))) (tq_span q))
def cB : WS E (Gq q) ⟶ WS E A1 := mkW (ps ≫ sch.map (jA q)) pe pc
variable {q}
variable {p : ℕ} {T : Scheme.{0}} (y : Sx (WS E (Gq q)) p T)
end Overlap
end Chart
end UpperTheory.P2
end


