-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfi.sstep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:40:03.876141+00:00
-- url     : https://prove2.me/submissions/118a59e9-0f9f-4d18-a719-90ecf316d417

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
import Definitions.hex_27.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDifferentialOneInclusion
import Theorems.hex_db.hex_b3.Thm_CrystallineSemistableComparison_Auxfi_tr_exact
import Theorems.hex_0b.hex_32.Thm_CrystallineSemistableComparison_Auxfi_tr_aug
import Theorems.hex_16.hex_2e.Thm_CrystallineSemistableComparison_Auxfi_uK_bij
import Theorems.hex_08.hex_f6.Thm_CrystallineSemistableComparison_Auxfi_uK_eta
import Theorems.hex_7c.hex_6d.Thm_CrystallineSemistableComparison_Auxfi_cech_column_zero_exact
import Theorems.hex_c6.hex_0c.Thm_CrystallineSemistableComparison_P_cech_desc
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_3e.hex_c0.Thm_CrystallineSemistableComparison_P_dc_col_surj
import Theorems.hex_02.hex_a1.Thm_CrystallineSemistableComparison_P_el_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfi
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R)
namespace CrystallineSemistableComparison.Auxfi
theorem _root_.solution (I : Ideal R) {A : C} (P : Powers j A) (hG : P.Good j F I) (n : ℕ)
    (IH : ∀ m < n, ∀ A' : C, ∀ s ∈ I,
      ExactUpTo s ((cx (elF (pts j A') (j ⋙ F))).d m) ((cx (elF (pts j A') (j ⋙ F))).d (m + 1)))
    (h0a : ∀ A' : C, ∀ s ∈ I, InjUpTo s (ptsAug j F A'))
    (h0b : ∀ A' : C, ∀ s ∈ I, ExactUpTo s (ptsAug j F A') ((cx (elF (pts j A') (j ⋙ F))).d 0))
    (a : R) (ha : a ∈ I) :
    ExactUpTo (a ^ (n + 4)) ((cx (elF (pts j A) (j ⋙ F))).d n) ((cx (elF (pts j A) (j ⋙ F))).d (n + 1)) := by
  obtain ⟨hsurj, hex, t0, g, hg, halm⟩ := hG
  have hbφ : ∀ m q, Function.Bijective ((elMor (uK j P m) (j ⋙ F)).hom.f q) :=
    fun m => CrystallineSemistableComparison.P.el_iso (uK j P m) (j ⋙ F) (uK_bij j P m)
  have hcol : ∀ p q, p + q + 1 = n + 1 → ExactUpTo a ((cechCos (pmap j P) (j ⋙ F)).dcx.dv p q)
      ((cechCos (pmap j P) (j ⋙ F)).dcx.dv p (q + 1)) := by
    intro p q hpq
    rcases p with _ | p
    · exact cech_column_zero_exact j F P t0 g hg q a
    · exact tr_exact _ (hbφ (p + 1)) a q (IH q (by omega) (P.K (p + 2)) a ha)
  have hη : ExactUpTo a ((augc j F P).η (n + 1)) ((cechCos (pmap j P) (j ⋙ F)).dcx.dv (n + 1) 0) :=
    (tr_aug _ (hbφ (n + 1)) (eta j F P (n + 1)) (ptsAug j F (P.K (n + 2))) (uK_eta j F P (n + 1)) a).2 (h0b _ a ha)
  have hinj : InjUpTo a ((augc j F P).η (n + 2)) :=
    (tr_aug _ (hbφ (n + 2)) (eta j F P (n + 2)) (ptsAug j F (P.K (n + 3))) (uK_eta j F P (n + 2)) a).1 (h0a _ a ha)
  have hs := CrystallineSemistableComparison.P.dc_col_surj (augc j F P) a (n + 1) hcol hη hinj
  have hps : ∀ t, Function.Surjective ((pmap j P).app t) := fun t x => hsurj t x
  have hbij := CrystallineSemistableComparison.P.cech_desc (pmap j P) (j ⋙ F) hps (n + 1)
  intro y hy
  obtain ⟨xa, hxa⟩ := hs ((cechAugRow (pmap j P) (j ⋙ F)).edge.mapH (n + 1) ((cx (elF (pts j A) (j ⋙ F))).cls y hy))
  obtain ⟨b, hb, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj (cosK j F P).cx (n + 1)).1 xa
  obtain ⟨b', hb'⟩ := (hex a ha).2 (n + 1) b hb
  have hab : a • (cosK j F P).cx.cls b hb = 0 := by
    rw [← (CrystallineSemistableComparison.P.cls_surj _ (n + 1)).2.2.2.2 a b hb (by rw [map_smul, hb, smul_zero])]
    rw [(CrystallineSemistableComparison.P.cls_surj _ (n + 1)).2.1]
    exact ⟨b', hb'⟩
  have hy' : (cx (elF (pts j A) (j ⋙ F))).d (n + 1) (a ^ (n + 4) • y) = 0 := by rw [map_smul, hy, smul_zero]
  have h0 : (cechAugRow (pmap j P) (j ⋙ F)).edge.mapH (n + 1) ((cx (elF (pts j A) (j ⋙ F))).cls _ hy') = 0 := by
    rw [(CrystallineSemistableComparison.P.cls_surj _ (n + 1)).2.2.2.2 _ y hy, map_smul, pow_succ', mul_smul, ← hxa, ← map_smul, hab, map_zero]
  have h1 := hbij.1 (h0.trans (map_zero _).symm)
  rw [(CrystallineSemistableComparison.P.cls_surj _ (n + 1)).2.1] at h1
  obtain ⟨x, hx⟩ := h1
  exact ⟨x, hx⟩
end CrystallineSemistableComparison.Auxfi
