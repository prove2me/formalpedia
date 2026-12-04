-- Prove2me | solution 1 for Formalism.L2.SG.KappaOffDiagonal.rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:31:39.182691+00:00
-- url     : https://prove2.me/submissions/c924fb08-5b67-4946-aed9-ecbaefcc8481

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_84.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanTermANonneg
import Theorems.hex_40.hex_c9.Thm_Formalism_L2_SG_KappaOffDiagonal_label_sum
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt Formalism.MainNotions.KappaEndpoints
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace Formalism.L2.SG.KappaOffDiagonal
theorem _root_.solution {large₂ : SizeData₂ D} {Y : Full X} {u : D.what₂.Word} {CH Cs C Ch Cp Cc : ℝ}
    (hC : 0 ≤ C) (hCh : 0 ≤ Ch) (hCs : Cp + 4 ≤ Cs) (hK : 0 ≤ dpiC X u * massC Y u)
    (hType : TypeAt large₂ Y u CH Cs C Ch Cp)
    (hDel : ∀ t ∈ relSet Y u, 0 < k2Del D (jT t) (labT t) ∧
      k2Del D (jT t) (labT t) ≤ Hb large₂.sc.b C D.R.m D.R.f * k2S D (H1C large₂ CH) (jT t) (labT t) ^ 2)
    (hcos : ∀ j ∈ Finset.Icc 1 D.R.rS, ∀ T : Finset (ℕ → D.host.E),
      (∀ δ ∈ T, ∃ t ∈ relSet Y u, jT t = j ∧ labT t = δ) →
      ∑ δ ∈ T, k2S D (H1C large₂ CH) j δ ^ (-(3 * (D.R.rS : ℝ))) ≤ Hb large₂.sc.b Cc D.R.m D.R.f ^ (Cc * (D.R.rS : ℝ)))
    (j' : ℕ) (hj' : j' ∈ Finset.Icc 1 D.R.rS) (j'' : ℕ) (hj'' : j'' ∈ Finset.Icc 1 D.R.rS)
    (S : Finset (GTu Y u × GTu Y u))
    (hS : ∀ p ∈ S, p ∈ (Y.tO u u).allPairs (relSet Y u) ∧ jT p.1 = j' ∧ jT p.2 = j'') :
    ∑ p ∈ S, ‖(Y.tO u u).vec p.1‖ * ‖(Y.tO u u).vec p.2‖ ≤
      dpiC X u * massC Y u * (k2A1 large₂ C Ch Cc j' * k2A1 large₂ C Ch Cc j'') := by
  have hHb : ∀ c, 0 < Hb large₂.sc.b c D.R.m D.R.f := fun c => by unfold Hb Scale.b; positivity
  have hk : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have hSpos : ∀ j δ, 0 ≤ k2S D (large₂.sc.b ^ (CH * (D.R.m : ℝ))) j δ := by
    intro j δ
    unfold k2S
    refine Finset.prod_nonneg fun τ _ => ?_
    unfold k2sg
    exact le_trans zero_le_one ((Finset.le_fold_max 1).2 (Or.inl le_rfl))
  have hA0 : ∀ j δ, (∃ t ∈ relSet Y u, jT t = j ∧ labT t = δ) →
      0 ≤ k2a large₂ CH Cs C j δ * k2e large₂ CH Ch Cp j δ := by
    rintro j δ ⟨t, ht, rfl, rfl⟩
    have hΔ := (hDel t ht).1
    unfold k2a k2e
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hC hk) _)
      (Real.rpow_nonneg hΔ.le _)) (Real.rpow_nonneg (hHb C).le _)) (Real.rpow_nonneg (hSpos _ _) _))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hΔ.le _) (Real.rpow_nonneg (hHb Ch).le _))
        (Real.rpow_nonneg (hSpos _ _) _))
  have hT1 : ∀ δ ∈ S.image (fun p => labT p.1), ∃ t ∈ relSet Y u, jT t = j' ∧ labT t = δ := by
    intro δ hδ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hδ
    exact ⟨p.1, (hS p hp).1.1, (hS p hp).2.1, rfl⟩
  have hT2 : ∀ δ ∈ S.image (fun p => labT p.2), ∃ t ∈ relSet Y u, jT t = j'' ∧ labT t = δ := by
    intro δ hδ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hδ
    exact ⟨p.2, (hS p hp).1.2.1, (hS p hp).2.2, rfl⟩
  have hmap : ∀ p ∈ S, (labT p.1, labT p.2) ∈
      S.image (fun p => labT p.1) ×ˢ S.image (fun p => labT p.2) := fun p hp =>
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hL1 := label_sum hC hCh hCs hDel j' hj' (hcos j' hj') _ hT1
  have hL2 := label_sum hC hCh hCs hDel j'' hj'' (hcos j'' hj'') _ hT2
  have hs1 := Finset.sum_nonneg fun δ hδ => hA0 _ _ (hT1 δ hδ)
  have hs2 := Finset.sum_nonneg fun δ hδ => hA0 _ _ (hT2 δ hδ)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc _ ≤ ∑ l ∈ S.image (fun p => labT p.1) ×ˢ S.image (fun p => labT p.2),
        dpiC X u * massC Y u * ((k2a large₂ CH Cs C j' l.1 * k2e large₂ CH Ch Cp j' l.1) *
          (k2a large₂ CH Cs C j'' l.2 * k2e large₂ CH Ch Cp j'' l.2)) := by
        refine Finset.sum_le_sum fun l _ => hType j' hj' j'' hj'' l.1 l.2 _ fun p hp => ?_
        obtain ⟨hpS, hpl⟩ := Finset.mem_filter.1 hp
        obtain ⟨h1, h2, h3⟩ := hS p hpS
        exact ⟨h1, h2, h3, congrArg Prod.fst hpl, congrArg Prod.snd hpl⟩
    _ = dpiC X u * massC Y u *
          ((∑ δ ∈ S.image (fun p => labT p.1), k2a large₂ CH Cs C j' δ * k2e large₂ CH Ch Cp j' δ) *
           (∑ δ ∈ S.image (fun p => labT p.2), k2a large₂ CH Cs C j'' δ * k2e large₂ CH Ch Cp j'' δ)) := by
        rw [← Finset.mul_sum, Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ dpiC X u * massC Y u * (k2A1 large₂ C Ch Cc j' * k2A1 large₂ C Ch Cc j'') :=
        mul_le_mul_of_nonneg_left (mul_le_mul hL1 hL2 hs2 (hs1.trans hL1)) hK
end Formalism.L2.SG.KappaOffDiagonal
