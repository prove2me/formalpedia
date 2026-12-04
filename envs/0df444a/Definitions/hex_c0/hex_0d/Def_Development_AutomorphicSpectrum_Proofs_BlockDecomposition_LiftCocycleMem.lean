-- Prove2me | Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftCocycleMem
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftCocycleMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:14.466449+00:00
-- url     : https://prove2.me/theorems/c00da69f-0d8e-5289-a1d1-6ab766bd55ae
-- title:
--   Lift Cocycle Mem
-- statement:
--   Definitions and structural lemmas for Lift Cocycle Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftCocycleMem.lean

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycle
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_70.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAction
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_7e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChart
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_7b.hex_bd.Thm_GlobalTheory_CompanionTheory_GrCech_res_res
import Theorems.hex_2b.hex_d1.Thm_GlobalTheory_CompanionTheory_GrForm_a_eq
import Theorems.hex_8d.hex_aa.Thm_GlobalTheory_CompanionTheory_GrForm_form_eq
import Theorems.hex_fe.hex_3e.Thm_GlobalTheory_CompanionTheory_GrForm_form_sub_mem
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_CompanionTheory_GrForm_rep_add
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_CompanionTheory_GrForm_rep_congr
import Theorems.hex_72.hex_7f.Thm_GlobalTheory_CompanionTheory_GrForm_rep_neg
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_CompanionTheory_GrForm_sum_wz_sub
import Theorems.hex_f9.hex_e3.Thm_GlobalTheory_CompanionTheory_GrForm_wz_mem
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
namespace GlobalTheory.CompanionTheory.FibGr
structure Pts {b : Base} (L : b.Fun) {Y : Scheme.{0}} (qY : Y ⟶ Spec (CommRingCat.of b.R)) where
  pt : ∀ T : Thick L, Spec (CommRingCat.of (T.B ⧸ T.J)) ⟶ Y
  nat : ∀ {T T' : Thick L} (φ : T ⟶ T'),
    pt T' = Spec.map (CommRingCat.ofHom (Ideal.quotientMap T'.J φ.φ φ.hle)) ≫ pt T
  str : ∀ T : Thick L, pt T ≫ qY = Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk T.J).comp T.i))
section Fib
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (hI : I = ⊥)
def bar : R ⧸ I ≃+* R := (Ideal.quotEquivOfEq hI).trans (RingEquiv.quotientBot R)
def gk (κ : O →+* R ⧸ I) : O →+* R := (bar hI).toRingHom.comp κ
theorem mk_bar (x : R ⧸ I) : Ideal.Quotient.mk I (bar hI x) = x := by
  subst hI
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl
theorem mk_gk (κ : O →+* R ⧸ I) (a : O) : Ideal.Quotient.mk I (gk hI κ a) = κ a := mk_bar hI (κ a)
variable {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* R ⧸ I)
abbrev XF : Scheme.{0} := pullback q (Spec.map (CommRingCat.ofHom (gk hI κ)))
abbrev jF : XF hI q κ ⟶ X := pullback.fst _ _
abbrev qF : XF hI q κ ⟶ Spec (CommRingCat.of R) := pullback.snd _ _
variable {q κ} {γ : DividedPowers I} {p : ℕ}
theorem pt_comp (T : Thick (nlFun γ p X q κ)) :
    pt T ≫ q = Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk T.J).comp T.i)) ≫
      Spec.map (CommRingCat.ofHom (gk hI κ)) := by
  have h := (show PtOver X q κ (T.B ⧸ T.J) from T.y).2
  refine h.trans ?_
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun a => ?_)
  have hw := T.w (gk hI κ a)
  rw [mk_gk] at hw
  exact hw
theorem pt_nat {T T' : Thick (nlFun γ p X q κ)} (φ : T ⟶ T') :
    pt T' = Spec.map (CommRingCat.ofHom (Ideal.quotientMap T'.J φ.φ φ.hle)) ≫ pt T := by
  have := φ.pt
  unfold pt
  rw [← this]
  rfl
variable (γ p q κ) in

def fib : Pts (nlFun γ p X q κ) (qF hI q κ) where
  pt T := pullback.lift (pt T) (Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk T.J).comp T.i))) (pt_comp hI T)
  nat {T T'} φ := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
      exact pt_nat φ
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun a => ?_)
      exact congrArg (Ideal.Quotient.mk T'.J) (φ.comm a).symm
  str T := pullback.lift_snd _ _ _
end Fib
end GlobalTheory.CompanionTheory.FibGr
end
noncomputable section
namespace GlobalTheory.CompanionTheory.FibGr
open GlobalTheory.CompanionTheory.GrForm (wz wz_mem rep_add rep_neg sum_wz_sub rep_congr a_eq form_eq form_sub_mem)
open GlobalTheory.CompanionTheory.GrCech (mulMor mulT_congr mulMor_add mulMor_mul mulMor_smul res_res pull_mk)
variable {b : Base} {L : b.Fun} {Y : Scheme.{0}} {qY : Y ⟶ Spec (CommRingCat.of b.R)} (𝔭 : Pts L qY)
def InY (W : Y.Opens) (T : Thick L) : Prop := ⊤ ≤ 𝔭.pt T ⁻¹ᵁ W
def ev {W : Y.Opens} (T : Thick L) (h : InY 𝔭 W T) : Γ(Y, W) →+* T.B ⧸ T.J := GlobalTheory.Cris.evalAt (𝔭.pt T) W h
open Classical in

def lft (W : Y.Opens) (T : Thick L) (f : Γ(Y, W)) : T.B :=
  if h : InY 𝔭 W T then Function.surjInv Ideal.Quotient.mk_surjective (ev 𝔭 T h f) else 0
def IsLift (W : Y.Opens) {d : ℕ} (t : Fin d → Γ(Y, W)) (u : Fin d → ∀ T : Thick L, T.B) : Prop :=
  ∀ i (T : Thick L) (h : InY 𝔭 W T), Ideal.Quotient.mk T.J (u i T) = ev 𝔭 T h (t i)
variable (L) in

abbrev GF (r : ℕ) : Thick L ⥤ ModuleCat.{0} b.R := sq (thFil L r) (thFil L ((r : ℤ) + 1))
def Rp {W : Y.Opens} (P : ObjectProperty (Thick L)) {d r : ℕ} (u : Fin d → ∀ T : Thick L, T.B)
    (x : Idx r d → Γ(Y, W)) (c : HU (GF L r) P r) : Prop :=
  CrystallineSemistableComparison.Pb.Rep (sFil P r) (sFil P ((r : ℤ) + 1)) (fun s => ∑ I : Idx r d,
    wz (Φ := sP P) (fun i T => u i T.obj) I.1 s *
      (show (sP P).A.obj (s.obj (Fin.last r)) from lft 𝔭 W (s.obj (Fin.last r)).obj (x I))) c
end GlobalTheory.CompanionTheory.FibGr
end


