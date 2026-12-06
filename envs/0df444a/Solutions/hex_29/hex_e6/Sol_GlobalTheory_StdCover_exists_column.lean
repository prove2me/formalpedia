-- Prove2me | solution 1 for GlobalTheory.StdCover.exists_column
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:38:19.13493+00:00
-- url     : https://prove2.me/submissions/f87d4513-e2d7-4774-93ff-f09fc7276ed7

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_5e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueNaturalAlgebraMap
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_dc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AdmissibleColumnsLeAndHarmonicMapCover
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlphaFormHarmonicValueAtFramedPoint
import Definitions.hex_c1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNorm
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsNormalisedPullbackSectionMul
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_ee.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueEqChartValue
import Definitions.hex_8d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueChainRuleNormalizedPullback
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnits
import Definitions.hex_50.hex_da.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortThetaValueFieldEqMapSubfieldData
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_9f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StandardCoverShortValueEqThetaValue
import Definitions.hex_dc.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubicalPullBaseChangeSt
import Theorems.hex_78.hex_df.Thm_GlobalTheory_FrameLift_exists_push
import Theorems.hex_2d.hex_af.Thm_GlobalTheory_PlaceInt_uu_through_moves
import Theorems.hex_8c.hex_55.Thm_GlobalTheory_StdCover_comp_act_natCast
import Theorems.hex_d4.hex_eb.Thm_GlobalTheory_StdCover_exists_vt
import Theorems.hex_2c.hex_97.Thm_GlobalTheory_StdCover_killedBy_sq
import Theorems.hex_c9.hex_38.Thm_GlobalTheory_StdCover_levPt_push
import Theorems.hex_30.hex_9d.Thm_GlobalTheory_StdCover_pulls_of_uu
import Theorems.hex_ac.hex_69.Thm_GlobalTheory_TranslMove_exists_isUUOver
import Theorems.hex_45.hex_e3.Thm_GlobalTheory_TranslMove_pt_pow_eq_one
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_48.hex_ee.Thm_GlobalTheory_moduli_univ_eta_killed
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.StdCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Xo₂ : Moduli Dw l₂} {c₂ : Coeff l₂}
variable {n : ℕ} (d : DeltaDat Xo c n)
theorem solution (hd : d.IsLev) {S : Type} [CommRing S] {x₂ : Sp S ⟶ d.Xo₂.X} {x₀ : Sp S ⟶ Xo.X}
    (h0 : x₂ ≫ d.r = x₀) {w : LB.Iso d.Xo₂.univ.t.PP.L (Xo.univ.t.PP.L.pull d.m.φ)} (hw : FrameLift.IsRig d w)
    {p : Gx x₂ ⟶ Gx x₀}
    (p₂ : p ≫ (snd (Over.mk x₀) Xo.univ.t.G).left = (snd (Over.mk x₂) d.Xo₂.univ.t.G).left ≫ d.m.φ)
    (p₁ : p ≫ (fst (Over.mk x₀) Xo.univ.t.G).left = (fst (Over.mk x₂) d.Xo₂.univ.t.G).left)
    {s₂ : LB.Sec (PPx x₂)} {s : LB.Sec (PPx x₀)}
    (hs : FrameLift.Rel (q₂ := (snd (Over.mk x₂) d.Xo₂.univ.t.G).left) (q := (snd (Over.mk x₀) Xo.univ.t.G).left)
      w p s₂ s) {q x : Dw.La} (hq : q ∈ (d.I • ⊤ : Submodule (𝓞 E) Dw.La))
    (hx : q - (d.pd : 𝓞 E) • x ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La)) {κ : ℕ} (hN : Odd (l.M * κ))
    {t : ptO d.Xo₂ x₂ ⟶ d.Xo₂.univ.t.G} (ht : t ^ (l.M * κ) = levPt d.Xo₂ x₂ q) {j : ℕ}
    (hj : KilledBy d.Xo₂ (d.l₂.Mb ^ j) t) :
    ∃ G G₂, IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) s (levPt Xo x₀ x) G ∧
      TranslMove.SecRel (T := ptO d.Xo₂ x₂) (T₀ := ptO Xo x₀) w p G G₂ ∧
      ∀ z F, z ^ (l.M * κ) = 1 → IsUUOver d.Xo₂.univ.t.G d.Xo₂.univ.t.PP (l.M * κ) s₂ z t F →
        Pulls d.Xo₂ (κ : 𝓞 E) (sqN d.Xo₂ l.M G₂) (sqN d.Xo₂ (l.M * κ) F) := by
  have hLaw : Laws := GlobalTheory.abelianSchemeLaws_all.1
  obtain ⟨e, he⟩ := FrameLift.exists_push d.m.cart h0
  obtain ⟨a₁, a₂⟩ := levPt_push d hd h0 e he hq hx
  have b₁ : (t ^ κ) ^ l.M = levPt d.Xo₂ x₂ q := by rw [← pow_mul, mul_comm, ht]
  have b₂ : (t ^ κ) ^ l.M ^ 2 = 1 := by rw [sq, pow_mul, b₁, a₁]
  have b₃ : t ^ (l.M * κ) ^ 2 = 1 := by rw [sq, pow_mul, ht, pow_mul, a₁, one_pow]
  have b₄ : e (t ^ κ) ^ l.M = levPt Xo x₀ x := by rw [← map_pow, b₁, a₂]
  have b₅ : e (t ^ κ) ^ l.M ^ 2 = 1 := by rw [← map_pow, b₂, map_one]
  have hact : ∀ u b, e (u ≫ d.Xo₂.univ.t.act.act b) = e u ≫ Xo.univ.t.act.act b := fun u b =>
    Over.OverMorphism.ext (by
      rw [he, Over.comp_left, Over.comp_left, he, Category.assoc, Category.assoc, d.m.act])
  have b₆ : KilledBy Xo (l.Mb ^ 2) (e (t ^ κ)) := by
    refine killedBy_sq (J := d.l₂.Mb ^ j) (fun b hb => ?_) ?_ fun b hb => ?_
    · rw [b₄, levPt, Category.assoc, (GlobalTheory.moduli_univ_eta_killed hLaw E H Dw l Xo x).1 b hb, MonObj.comp_one]
    · refine Ideal.pow_sup_eq_top (top_le_iff.1 (d.l₂.coprime.ge.trans (sup_le_sup_left (Ideal.map_mono hd.1.2.1) _)))
    · rw [← hact, ← comp_act_natCast, Category.assoc, ← d.Xo₂.univ.t.act.mul, hj _ (Ideal.mul_mem_left _ _ hb),
        map_one]
  obtain ⟨G, hG⟩ := exists_vt l.odd s b₅
  obtain ⟨t', -, rfl, hU⟩ := (uu_through_moves E H Dw l Xo S x₀ _ l.odd s).2 _ _ G
    (by rw [← pow_mul, ← sq, b₅]) hG
  have := UnivPol.isLocallyNoetherian d.Xo₂
  have hρ := (maps_iff w _ (fun _ => eSec Xo.univ.t.G) _ d.Xo₂.univ.t.PP.rig Xo.univ.t.PP.rig d.m.cm.e _
    (rigPull_le d.m.cm.F d.m.cm.e d.m.cm.e_comm Xo.univ.t.PP.L) (fun _ => rfl)).1 hw.2
  have hR : TranslMove.SecRel (T := ptO d.Xo₂ x₂) (T₀ := ptO Xo x₀) w p s s₂ := fun Z r z J₀ J hJ₀ hJ => by
    refine (sval_of s (r ≫ p) z J₀ (fun _ => J₀ ((r ≫ (snd (Over.mk x₂) d.Xo₂.univ.t.G).left) ≫ d.m.φ))
      (fun _ => by rw [Category.assoc, p₂, Category.assoc])).trans ?_
    rw [zpow_one]
    exact hs Z r z _ _ (hJ₀ ((r ≫ (snd (Over.mk x₂) d.Xo₂.univ.t.G).left) ≫ d.m.φ))
      (hJ (r ≫ (snd (Over.mk x₂) d.Xo₂.univ.t.G).left))
  obtain ⟨G₂, hG₂, hR₂⟩ := TranslMove.exists_isUUOver d.m.cart (T := ptO d.Xo₂ x₂) (T₀ := ptO Xo x₀) (τ := 𝟙 (Sp S))
    hw.1 (p₁.trans (Category.comp_id _).symm) p₂ d.m.cm.e_comm hρ l.M
    (fun θ => TranslMove.pt_pow_eq_one hLaw.kerPow (UnivPol.pol d.Xo₂) (l.M ^ 2) (Nat.cast_pow l.M 2).symm θ) hR
    (x₁ := 1) (x₂ := t ^ κ) ((Category.id_comp _).trans (by rw [← he, map_one]))
    ((Category.id_comp _).trans (he _)) hU
  refine ⟨G, G₂, ?_, hR₂, fun z F hz hF => pulls_of_uu hN s₂ hz b₃ b₂ hF hG₂⟩
  obtain ⟨t', α₀, α, s₁, U, -, rfl, hrest⟩ := hG
  exact ⟨_, α₀, α, s₁, U, b₄, b₆, hrest⟩
