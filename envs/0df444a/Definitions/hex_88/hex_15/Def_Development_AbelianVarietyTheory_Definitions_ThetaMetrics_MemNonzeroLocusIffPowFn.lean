-- Prove2me | Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
-- name    : Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:02:27.960004+00:00
-- url     : https://prove2.me/theorems/8815d9ce-6f29-5aaa-b906-6fd0182bb032
-- title:
--   Mem Nonzero Locus Iff Pow Fn
-- statement:
--   Definitions and structural lemmas for Mem Nonzero Locus Iff Pow Fn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
section ChartSec
variable {A' : LB Y'} {A : LB Y} {h : Y' ⟶ Y}
def chartSec (a : ChartPull A' A h) (s : A.Sec) : A'.Sec :=
  secOfGerm (fun i => (h.appLE _ _ (a.le i)).hom (s.f (a.idx i))) fun y i j hi hj => by
    rw [a.g y i j hi hj, gs_appLE h _ _ _ (𝟙 _) y hi, gs_appLE h _ _ _ (𝟙 _) y hj, Category.id_comp]
    exact gs_compat s h y (a.le i hi) (a.le j hj)
end ChartSec
section Pull
variable {L : LB X}
def chartPullPull (L : LB X) (f : Y ⟶ X) : ChartPull (L.pull f) L f where
  idx J := J PUnit.unit
  le _ _ hy := mem_pull.1 hy
  g y J J' hJ hJ' := (gm_pull_g L f (𝟙 Y) y J J' hJ hJ').trans (by rw [Category.id_comp])
def secPull (s : L.Sec) (f : Y ⟶ X) : (L.pull f).Sec := chartSec (chartPullPull L f) s
variable {K K' : Type} [Fintype K] [Fintype K']
end Pull
section Pow
variable {L : LB X} {l m n : ℕ}
abbrev powChart (L : LB X) (J : PUnit → L.ι) : X.Opens := LB.wchart L (fun _ : PUnit => 𝟙 X) J
theorem mem_powChart {J : PUnit → L.ι} {x : X} : x ∈ powChart L J ↔ x ∈ L.U (J PUnit.unit) := ⟨fun h => Set.mem_iInter.1 h PUnit.unit, fun h => Set.mem_iInter.2 fun _ => h⟩
theorem powChart_eq (J : PUnit → L.ι) : powChart L J = L.U (J PUnit.unit) := SetLike.ext fun _ => mem_powChart
theorem gm_lbPow_g (n : ℕ) (r : Z ⟶ X) (z : Z) (J J' : PUnit → L.ι) (hJ : r z ∈ powChart L J)
    (hJ' : r z ∈ powChart L J') :
    gm r z ((lbPow L n).U J ⊓ (lbPow L n).U J') ((lbPow L n).g J J') =
      gm r z (L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit)) (L.g (J PUnit.unit) (J' PUnit.unit)) ^ n := by
  refine (gm_linComb L _ _ r z J J' hJ hJ').trans ?_
  simp only [Fintype.prod_unique, Category.comp_id, zpow_natCast]
def powFn (s : (lbPow L n).Sec) (J : PUnit → L.ι) : Γ(X, powChart L J) := s.f J
theorem gs_powFn_compat (s : (lbPow L n).Sec) (r : Z ⟶ X) (z : Z) (J J' : PUnit → L.ι) (hJ : r z ∈ powChart L J)
    (hJ' : r z ∈ powChart L J') :
    gs r z _ (powFn s J) =
      (gm r z (L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit)) (L.g (J PUnit.unit) (J' PUnit.unit))).val ^ n *
        gs r z _ (powFn s J') := by
  have e := gs_compat s r z hJ hJ'
  rw [gm_lbPow_g n r z J J' hJ hJ', Units.val_pow_eq_pow_val] at e
  exact e
def powSecOfGerm (n : ℕ) (f : ∀ J : PUnit → L.ι, Γ(X, powChart L J))
    (h : ∀ (y : X) (J J' : PUnit → L.ι), y ∈ powChart L J → y ∈ powChart L J' → gs (𝟙 X) y _ (f J) =
      (gm (𝟙 X) y (L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit)) (L.g (J PUnit.unit) (J' PUnit.unit))).val ^ n *
        gs (𝟙 X) y _ (f J')) : (lbPow L n).Sec :=
  secOfGerm (M := lbPow L n) f fun y J J' hJ hJ' => by
    rw [gm_lbPow_g n (𝟙 X) y J J' hJ hJ', Units.val_pow_eq_pow_val]
    exact h y J J' hJ hJ'
def secMul (s : (lbPow L m).Sec) (t : (lbPow L n).Sec) : (lbPow L (m + n)).Sec :=
  powSecOfGerm (m + n) (fun J => powFn s J * powFn t J) fun y J J' hJ hJ' => by
    rw [gs_mul _ y _ hJ, gs_mul _ y _ hJ', gs_powFn_compat s (𝟙 X) y J J' hJ hJ',
      gs_powFn_compat t (𝟙 X) y J J' hJ hJ']
    ring
def secPow (s : (lbPow L m).Sec) (k : ℕ) : (lbPow L (m * k)).Sec :=
  powSecOfGerm (m * k) (fun J => powFn s J ^ k) fun y J J' hJ hJ' => by
    rw [gs_pow _ y _ hJ, gs_pow _ y _ hJ', gs_powFn_compat s (𝟙 X) y J J' hJ hJ']
    ring
def secCast (h : m = n) (s : (lbPow L m).Sec) : (lbPow L n).Sec :=
  powSecOfGerm n (powFn s) fun y J J' hJ hJ' => h ▸ gs_powFn_compat s (𝟙 X) y J J' hJ hJ'
def secOfFn (L : LB X) (c : Γ(X, ⊤)) : (lbPow L 0).Sec :=
  powSecOfGerm 0 (fun _ => resG X le_top c) fun y J J' hJ hJ' => by
    rw [gs_res _ y _ hJ, gs_res _ y _ hJ', pow_zero, one_mul]
def powSecMk (n : ℕ) (f : ∀ i, Γ(X, L.U i))
    (h : ∀ i j, resG X (inf_le_left : L.U i ⊓ L.U j ≤ L.U i) (f i) =
      (L.g i j).val ^ n * resG X (inf_le_right : L.U i ⊓ L.U j ≤ L.U j) (f j)) : (lbPow L n).Sec :=
  powSecOfGerm n (fun J => resG X (powChart_eq J).le (f (J PUnit.unit))) fun y J J' hJ hJ' => by
    have hy : y ∈ L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit) := ⟨mem_powChart.1 hJ, mem_powChart.1 hJ'⟩
    have e := congrArg (gs (𝟙 X) y _) (h (J PUnit.unit) (J' PUnit.unit))
    rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_pow _ y _ hy, gs_unit _ y _ hy] at e
    rw [gs_res _ y _ hJ, gs_res _ y _ hJ', e]
def powSecFn (s : (lbPow L n).Sec) (i : L.ι) : Γ(X, L.U i) :=
  resG X (powChart_eq (fun _ => i)).ge (powFn s fun _ => i)
theorem powSecFn_compat (s : (lbPow L n).Sec) (i j : L.ι) :
    resG X (inf_le_left : L.U i ⊓ L.U j ≤ L.U i) (powSecFn s i) =
      (L.g i j).val ^ n * resG X (inf_le_right : L.U i ⊓ L.U j ≤ L.U j) (powSecFn s j) := fn_ext fun y hy => by
  have hi : y ∈ powChart L (fun _ => i) := mem_powChart.2 hy.1
  have hj : y ∈ powChart L (fun _ => j) := mem_powChart.2 hy.2
  rw [gs_mul _ y _ hy, gs_pow _ y _ hy, gs_unit _ y _ hy, gs_res _ y _ hy, gs_res _ y _ hy]
  unfold powSecFn
  rw [gs_res _ y _ hy.1, gs_res _ y _ hy.2]
  exact gs_powFn_compat s (𝟙 X) y _ _ hi hj
def secToPow (s : L.Sec) (n : ℕ) : (lbPow L n).Sec :=
  powSecMk n (fun i => s.f i ^ n) fun i j => by
    rw [map_pow, map_pow, ← mul_pow]
    exact congrArg (· ^ n) (s.compat i j)
def secOfPowOne (s : (lbPow L 1).Sec) : L.Sec where
  f := powSecFn s
  compat i j := (powSecFn_compat s i j).trans (by rw [pow_one])
end Pow
section PowCharts
variable {L : LB X} {m n : ℕ}
def chartPullPowPull (L : LB X) (f : Y ⟶ X) (n : ℕ) : ChartPull (lbPow (L.pull f) n) (lbPow L n) f where
  idx J := fun _ => J PUnit.unit PUnit.unit
  le _ _ hy := mem_powChart.2 (mem_pull.1 (mem_powChart.1 hy))
  g y J J' hJ hJ' := by
    have h₁ := mem_powChart.1 hJ
    have h₂ := mem_powChart.1 hJ'
    refine (gm_lbPow_g n (𝟙 Y) y J J' hJ hJ').trans (Eq.trans ?_ (gm_lbPow_g n f y _ _
      (mem_powChart.2 (mem_pull.1 h₁)) (mem_powChart.2 (mem_pull.1 h₂))).symm)
    rw [gm_pull_g L f (𝟙 Y) y _ _ h₁ h₂, Category.id_comp]
def secPowPull (s : (lbPow L n).Sec) (f : Y ⟶ X) : (lbPow (L.pull f) n).Sec := chartSec (chartPullPowPull L f n) s
def chartPullPowPow (L : LB X) (m n : ℕ) : ChartPull (lbPow (lbPow L m) n) (lbPow L (m * n)) (𝟙 X) where
  idx J := J PUnit.unit
  le _ _ hy := mem_powChart.1 hy
  g y J J' hJ hJ' := by
    have h₁ := mem_powChart.1 hJ
    have h₂ := mem_powChart.1 hJ'
    refine (gm_lbPow_g n (𝟙 X) y J J' hJ hJ').trans (Eq.trans ?_ (gm_lbPow_g (m * n) (𝟙 X) y _ _ h₁ h₂).symm)
    rw [gm_lbPow_g m (𝟙 X) y _ _ h₁ h₂, pow_mul]
def chartPullPowMul (L : LB X) (m n : ℕ) : ChartPull (lbPow L (m * n)) (lbPow (lbPow L m) n) (𝟙 X) where
  idx J := fun _ => J
  le _ _ hy := mem_powChart.2 hy
  g y J J' hJ hJ' := by
    refine (gm_lbPow_g (m * n) (𝟙 X) y J J' hJ hJ').trans (Eq.trans ?_ (gm_lbPow_g (L := lbPow L m) n (𝟙 X) y
      (fun _ => J) (fun _ => J') (mem_powChart.2 hJ) (mem_powChart.2 hJ')).symm)
    rw [gm_lbPow_g m (𝟙 X) y _ _ hJ hJ', pow_mul]
def secToPowPow (s : (lbPow L (m * n)).Sec) : (lbPow (lbPow L m) n).Sec := chartSec (chartPullPowPow L m n) s
def secOfPowPow (s : (lbPow (lbPow L m) n).Sec) : (lbPow L (m * n)).Sec := chartSec (chartPullPowMul L m n) s
def chartPullPowOne (L : LB X) : ChartPull (lbPow L 1) L (𝟙 X) where
  idx J := J PUnit.unit
  le _ _ hy := mem_powChart.1 hy
  g y J J' hJ hJ' := (gm_lbPow_g 1 (𝟙 X) y J J' hJ hJ').trans (pow_one _)
def chartPullPowFin (L : LB X) (f : Y ⟶ X) (n : ℕ) :
    ChartPull (lbPow (L.pull f) n) (LB.LinComb L (K := Fin n) (fun _ => f) (fun _ => 1)) (𝟙 Y) where
  idx J := fun _ => J PUnit.unit PUnit.unit
  le _ _ hy := Set.mem_iInter.2 fun _ => mem_pull.1 (mem_powChart.1 hy)
  g y J J' hJ hJ' := by
    have h₁ := mem_powChart.1 hJ
    have h₂ := mem_powChart.1 hJ'
    refine (gm_lbPow_g n (𝟙 Y) y J J' hJ hJ').trans (Eq.trans ?_ (gm_linComb L (fun _ : Fin n => f) (fun _ => 1)
      (𝟙 Y) y _ _ (Set.mem_iInter.2 fun _ => mem_pull.1 h₁) (Set.mem_iInter.2 fun _ => mem_pull.1 h₂)).symm)
    rw [gm_pull_g L f (𝟙 Y) y _ _ h₁ h₂, Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_one]
def secOfFinPow {f : Y ⟶ X} (s : (LB.LinComb L (K := Fin n) (fun _ => f) (fun _ => 1)).Sec) :
    (lbPow (L.pull f) n).Sec := chartSec (chartPullPowFin L f n) s
end PowCharts
end GlobalTheory


