-- Prove2me | Definitions.hex_2c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFirstChernClassOnThickenings
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFirstChernClassOnThickenings
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:01:45.599084+00:00
-- url     : https://prove2.me/theorems/2c46afef-01f3-5134-b623-307218285e75
-- title:
--   Is First Chern Class On Thickenings
-- statement:
--   Definitions and structural lemmas for Is First Chern Class On Thickenings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsFirstChernClassOnThickenings.lean

import Mathlib
import Definitions.hex_13.hex_02.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_BaseChange
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_f3.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubeSymmetricSwapFirst
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.B DividedPowers CompanionTheory.KM.G4
namespace GlobalTheory.CompanionTheory.KMGys
variable {k : Type} [Field k] (b : Base) (ht : b.t = 1) (κ : k →+* b.R ⧸ b.I)
def covFun (Y : SmV k) {ι : Type} (U : ι → Y.X.Opens) : b.Fun where
  ι := Empty
  A := ι
  Pt := (schFn Y.q).ptK κ
  str y := y.1.1
  str_map _ _ := rfl
  In i _ y := ⊤ ≤ y.1.2 ⁻¹ᵁ U i
  in_map := @fun _ _ _ φ y h => le_preimage_map φ y.1.2 h
  f _ i := i.elim
  f_map i := i.elim
  g _ _ i := i.elim
  g_map i := i.elim
  f_eq i := i.elim
  g_self i := i.elim
  g_comp i := i.elim
  prod_f {_ _ y} _ := by simp [ht]
  prod_g _ _ := by simp
def toCov (Y : SmV k) {ι : Type} (U : ι → Y.X.Opens) :
    GlobalTheory.LogCris.Mor ((schFn Y.q).cr b ht κ) (covFun b ht κ Y U) (RingHom.id b.R) where
  hp := rfl
  hI := ⟨by rw [Ideal.map_id], fun _ _ => rfl⟩
  a := 1
  ha := by simp
  m := 1
  ht := by simp [ht]
  e i := i.elim
  he j := j.elim
  c _ := ()
  pt := 𝟙 _
  str y r := rfl
  inc _ := trivial
  w _ i := i.elim
  w_map i := i.elim
  hf i := i.elim
  hg i := i.elim
  hw _ := Finset.prod_of_isEmpty (ι := Empty) _
open ReciprocityTheory.ChartRestriction.G.Semi in
open Classical in

def lbOn (Y : SmV k) (L : LB Y.X) (hL : L.IsLB) : GlobalTheory.LogCris.LB (covFun b ht κ Y L.U) where
  g i j B y := if h : ⊤ ≤ y.1.2 ⁻¹ᵁ (L.U i ⊓ L.U j) then
      Units.map (GlobalTheory.Cris.evalAt (B := B) y.1.2 (L.U i ⊓ L.U j) h : Γ(Y.X, L.U i ⊓ L.U j) →* B) (L.g i j) else 1
  g_map := @fun i j B B' φ y hi hj => by
    have h := le_preimage_inf y.1.2 hi hj
    rw [dif_pos h, dif_pos (show ⊤ ≤ (((covFun b ht κ Y L.U).Pt.map φ y)).1.2 ⁻¹ᵁ (L.U i ⊓ L.U j) from le_preimage_map φ y.1.2 h)]
    ext
    exact evalAt_map φ y.1.2 h _ _
  g_self := @fun i B y hi => by
    have h := le_preimage_inf y.1.2 hi hi
    rw [dif_pos h]
    ext
    have e := congrArg (fun u : Γ(Y.X, L.U i)ˣ => (u : Γ(Y.X, L.U i))) (hL.g_self i)
    simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_one]
    rw [← evalAt_res y.1.2 (le_inf le_rfl le_rfl) h hi]
    exact (congrArg _ e).trans (map_one _)
  g_comp := @fun i j l B y hi hj hl => by
    have h12 := le_preimage_inf y.1.2 hi hj
    have h23 := le_preimage_inf y.1.2 hj hl
    have h13 := le_preimage_inf y.1.2 hi hl
    have h123 := le_preimage_inf y.1.2 h12 hl
    rw [dif_pos h12, dif_pos h23, dif_pos h13]
    ext
    have e := congrArg (fun u : Γ(Y.X, L.U i ⊓ L.U j ⊓ L.U l)ˣ => (u : Γ(Y.X, L.U i ⊓ L.U j ⊓ L.U l))) (hL.cocycle i j l)
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe] at e ⊢
    rw [← evalAt_res y.1.2 inf_le_left h12 h123, ← evalAt_res y.1.2 (le_inf (inf_le_left.trans inf_le_right) inf_le_right) h23 h123,
      ← evalAt_res y.1.2 (le_inf (inf_le_left.trans inf_le_left) inf_le_right) h13 h123, ← map_mul]
    exact congrArg _ e
def IsFirstChernClassOnThickenings (Y : SmV k) (L : ReciprocityTheory.ChartRestriction.G.Semi.LB Y.X) (hL : L.IsLB) (z : Hc b ht κ Y 2) : Prop :=
  GlobalTheory.LogCris.IsFirstChernClassOfLineBundle (lbOn b ht κ Y L hL) ((toCov b ht κ Y L.U).pull 2 z)
def powH {Y : SmV k} (x : Hc b ht κ Y 2) (j : ℕ) : Hc b ht κ Y (2 * j) :=
  Nat.rec (motive := fun j => Hc b ht κ Y (2 * j)) (one b ht κ Y) (fun _ y => cup b ht κ y x) j
end GlobalTheory.CompanionTheory.KMGys


