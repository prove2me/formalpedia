-- Prove2me | Definitions.hex_8c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PtsIntZero
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PtsIntZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:26:08.975936+00:00
-- url     : https://prove2.me/theorems/8cd59e08-e444-5f4f-9eb2-b530a47a4cf9
-- title:
--   Pts Int Zero
-- statement:
--   Definitions and structural lemmas for Pts Int Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PtsIntZero.lean

import Mathlib
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_27.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_birational_y_fdd488b9eb35
import Theorems.hex_92.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isArithVar_y__5050707623b3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_ba.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_inv
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat.LineFlat
def two : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (GlobalTheory (Fin 2)) where
  a := 0
  h _ := 2
  pos _ _ := two_pos
  smul _ _ _ := by simp
def root (r : Unit × Fin 2) : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (GlobalTheory (Fin 2)) :=
  if r.2 = 0 then ProjLine.fsLine1.inv else ProjLine.fsLine1.tensor two
theorem sm1 : IsSmoothHerm ProjLine.fsLine1 := by
  intro z hz
  have hz0 : (WithLp.toLp 2 z : EuclideanSpace ℂ (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Ix (Fin 2))) ≠ 0 := by
    obtain ⟨i, hi⟩ := hz ()
    intro h0
    apply hi
    have h1 := congrArg (fun w : EuclideanSpace ℂ (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Ix (Fin 2)) => w ⟨(), i⟩) h0
    simpa using h1
  have hL := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Ix (Fin 2) => ℂ)).symm.contDiff
    (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  exact ((contDiffAt_norm ℂ hz0).comp z hL.contDiffAt).contDiffWithinAt
theorem cj1 : IsConjInvariantH ProjLine.fsLine1 := by
  intro z
  show ‖WithLp.toLp 2 (fun p => (starRingEnd ℂ) (z p))‖ = ‖WithLp.toLp 2 z‖
  simp [EuclideanSpace.norm_eq]
theorem sm2 : IsSmoothHerm two := by
  show ContDiffOn ℝ _ (fun _ => (2 : ℝ)) _
  exact contDiffOn_const
def model : RootModel Unit 2 where
  K := Unit
  ι := GlobalTheory (Fin 2)
  Ω := ProjLine.FnField
  y := ProjLine.y
  arith := ProjLine.isArithVar_y'
  birational := ProjLine.birational_y
  xdeg r := (root r).a
  x _ r := root r
  x_deg _ _ := rfl
  x_smooth _ r := by
    unfold root; split_ifs
    · exact isSmoothHerm_inv sm1
    · exact isSmoothHerm_tensor sm1 sm2
  x_conj _ r := by
    unfold root; split_ifs
    · intro z; simp only [HermLine.inv]; rw [cj1 z]
    · intro z; simp only [HermLine.tensor, two]; rw [cj1 z]
  kA := 1
  kA_pos := one_pos
  A := ProjLine.fsLine1
  A_smooth := sm1
  A_conj := cj1
  δ := 1
  δ_pos := one_pos
theorem ptsInt_zero {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {e : ℕ} (P : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)) (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ) :
    ReciprocityTheory.ChartRestriction.G.Geo.ptsIntegral P φ (fun _ => 0) = 0 := by
  simp [ReciprocityTheory.ChartRestriction.G.Geo.ptsIntegral, ReciprocityTheory.ChartRestriction.G.Geo.ptsIntegralAt, ReciprocityTheory.ChartRestriction.G.Geo.sheetDensity]
theorem one_not : (1 : ReciprocityTheory.ChartRestriction.G.Geo.MRing (GlobalTheory (Fin 2))) ∉ ReciprocityTheory.ChartRestriction.G.Geo.mCoordIdeal ProjLine.y := by
  intro h
  rw [ReciprocityTheory.ChartRestriction.G.Geo.mCoordIdeal, RingHom.mem_ker, map_one] at h
  exact one_ne_zero h
theorem hom1 : ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog (1 : ReciprocityTheory.ChartRestriction.G.Geo.MRing (GlobalTheory (Fin 2))) 0 := by
  intro m hm k
  rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
  subst hm
  simp
def phi : ℚ →+* ProjLine.FnField := algebraMap ℚ _
def S : FlatHerm ProjLine.y phi two where
  M := 1
  M_pos := one_pos
  f := 1
  g := 1
  df := 0
  dg := 0
  hf := hom1
  hg := hom1
  deg := by intro k; simp [two]
  f_ne := one_not
  g_ne := one_not
  unit := fun W hW _ _ => ⟨1, 1, fun h => hW.ne_top ((Ideal.eq_top_iff_one _).2 h), fun h => hW.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  κ _ := 1/2
  κ_pos _ := by norm_num
  κ_conj _ := rfl
  norm σ z _ := by simp [evC, two]
theorem ovi : OverInt ProjLine.y phi := by
  refine ⟨fun k => ⟨(0 : Fin 2), ?_⟩, fun c _ a => ?_⟩
  · simp [ProjLine.y]
  · have ha : IsIntegral ℤ (a : ℚ) := a.2
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 ha
    have e : phi (a : ℚ) = algebraMap ℤ ProjLine.FnField n := by
      rw [← hn]
      simp [phi]
    rw [e]
    exact Subalgebra.algebraMap_mem _ n
theorem dg : ∑ i : Fin 2, (root ((), i)).a = two.a := by
  funext k
  simp [root, two, Fin.sum_univ_two, HermLine.inv, HermLine.tensor, ProjLine.fsLine1, HermLine.ofCone]
def R : RootFlat model () where
  F := ℚ
  φ := phi
  overInt := ovi
  A := two
  A_smooth := sm2
  S := S
  deg := dg
  v _ _ := 0
  v_inv _ _ _ _ := rfl
  v_smooth _ := contDiffOn_const
  prod t _ z hz := by
    have := ProjLine.fsLine1.pos z hz.1
    simp only [model, root, two, Fin.prod_univ_two, HermLine.inv, HermLine.tensor]
    simp
    field_simp
  small m _ := by
    simp only [ptsInt_zero]
    exact tendsto_const_nhds
end GlobalTheory.CompanionTheory.Ar.Flat.LineFlat


