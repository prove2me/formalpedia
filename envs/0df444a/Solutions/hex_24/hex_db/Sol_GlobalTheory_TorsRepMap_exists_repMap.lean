-- Prove2me | solution 1 for GlobalTheory.TorsRepMap.exists_repMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:15:32.309589+00:00
-- url     : https://prove2.me/submissions/e2323c28-c747-464d-ab4d-73ce64d00ae4

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePairIff
import Definitions.hex_c3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionDescentFiniteEtaleCoverStatement
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionToG
import Definitions.hex_6f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtOfIsFinite
import Definitions.hex_4a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAdicColimitOfIsFiniteNoetherian
import Definitions.hex_aa.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePartImageGenericStatement
import Definitions.hex_a9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartImagePullbackStatement
import Definitions.hex_40.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionRepresentableFiniteEtaleStatement
import Definitions.hex_9e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPtsEquiv
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionHomImage
import Theorems.hex_5d.hex_05.Thm_GlobalTheory_FieldRestrictionTest_existsUnique_pair_iff
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_FieldRestrictionTest_exists_isPullF
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_FieldRestrictionTest_isNsmul_restrict
import Theorems.hex_2c.hex_23.Thm_GlobalTheory_FieldRestrictionTest_isZero_restrict
import Theorems.hex_04.hex_3c.Thm_GlobalTheory_FiniteTorsLift_main
import Theorems.hex_87.hex_be.Thm_GlobalTheory_FlatTors_exists_torsion_toG
import Theorems.hex_25.hex_9d.Thm_GlobalTheory_FlatTors_torsionIso_holds
import Theorems.hex_f0.hex_45.Thm_GlobalTheory_T_finite_part_image_generic
import Theorems.hex_34.hex_e2.Thm_GlobalTheory_T_generic_part_image_pullback
import Theorems.hex_97.hex_91.Thm_GlobalTheory_T_torsion_descent_finite_etale_cover
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_T_torsion_representable_finite_etale
import Theorems.hex_d6.hex_e9.Thm_GlobalTheory_TorsMono_mono_torsion
import Theorems.hex_a0.hex_bf.Thm_GlobalTheory_TorsRepMap_iota_pull_eq
import Theorems.hex_6f.hex_85.Thm_GlobalTheory_TorsRepMap_isImage_mul
import Theorems.hex_1e.hex_db.Thm_GlobalTheory_TorsRepMap_isIota_zero
import Theorems.hex_d3.hex_e3.Thm_GlobalTheory_TorsRepMap_isPullF_iff_eq
import Theorems.hex_f4.hex_88.Thm_GlobalTheory_TorsRepMap_nsmul_eq
import Theorems.hex_da.hex_5d.Thm_GlobalTheory_TorsionFormCompare_exists_represents
import Theorems.hex_b2.hex_d5.Thm_GlobalTheory_TorsionFormCompare_isPull_iff_comp
import Theorems.hex_d4.hex_a2.Thm_GlobalTheory_TorsionFormCompare_tors_iff
import Theorems.hex_e1.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qk_equiv_refl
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsRepMap
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorsionFormCompare GlobalTheory.TorusModel GlobalTheory.FieldRestrictionTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {t : SAB H (Sp R)}
theorem solution : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => ∀ y N p₀, PairRep ψW k y N p₀ → ∃ v : overW W N ⟶ t.G, v ^ k = 1 ∧ ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (x : Sp F ⟶ N.left), OverGen F (overW W N) x → ∀ q : QkPt P.D.toPre F k, QkPtW.IsPullF F x p₀ q → IsImage P F k q (x ≫ v.left) := by
  intro E _ _ _ H R _ _ _ _ hR t P W hW hp ψW k hk y N p₀ hN
  have := hR.1
  have := hR.2.2.1
  have hP := GlobalTheory.FlatTors.torsionIso_holds E H R _ hR t P
  obtain ⟨u, hu, hu'⟩ := GlobalTheory.T.generic_part_image_pullback E H R hR t P W hW hp ψW k hk y N p₀ hN
  obtain ⟨Z, g₀, x₀, z1, z2, -, z3, z4, z5, z6⟩ := GlobalTheory.FlatTors.exists_torsion_toG E H R hR t P W hW hp ψW k hk
  have hZ : IsFinitePart P.U.toUnifPre k Z g₀ x₀ :=
    ⟨z1, z2, z3, z4, z5, GlobalTheory.TorsMono.mono_torsion E H R hR t P W hW hp ψW k hk Z g₀ x₀ z1 z3 z4 z6,
      GlobalTheory.FiniteTorsLift.main E H R hR t P W hW hp ψW k hk Z g₀ x₀ z1 z3 z4 z6, z6⟩
  have hgen := GlobalTheory.T.finite_part_image_generic E H R hR t P W hW hp ψW k hk Z g₀ x₀ hZ
  obtain ⟨Gt, _, _, Φ, hΦ, -⟩ := exists_represents P.D.toPre
  obtain ⟨c₀, rfl⟩ := (Φ Z).surjective g₀
  have hc₀ := (tors_iff hΦ k c₀).1 z3
  obtain ⟨c, hc⟩ := (Φ (overW W N)).surjective p₀.g
  let n₁ : overW W (N ⊗ N) ⟶ overW W N := (Over.map W.ι).map (fst N N)
  let n₂ : overW W (N ⊗ N) ⟶ overW W N := (Over.map W.ι).map (snd N N)
  have hk₀ : GtPt.IsIotaW ψW p₀.y (Φ _ (c ^ k)) := by
    obtain ⟨h, h1, h2⟩ := p₀.eq
    rw [← hc] at h1
    rwa [nsmul_eq hΦ k c h1] at h2
  have hpow : n₁ ≫ c ^ k = n₂ ≫ c ^ k :=
    (Φ _).injective (iota_pull_eq (fst N N) (snd N N) hk₀ (hΦ.1 _ _ _ _) (hΦ.1 _ _ _ _))
  have hδ : ((n₂ ≫ c)⁻¹ * (n₁ ≫ c)) ^ k = 1 := by
    rw [mul_pow, inv_pow, ← MonObj.comp_pow, ← MonObj.comp_pow, hpow, inv_mul_cancel]
  obtain ⟨e, he, -⟩ := z4 _ _ ((tors_iff hΦ k _).2 hδ)
  have he' : e ≫ c₀ = (n₂ ≫ c)⁻¹ * (n₁ ≫ c) := (isPull_iff_comp hΦ _ _ _).1 he
  obtain ⟨v, hv, hv'⟩ := GlobalTheory.T.torsion_descent_finite_etale_cover R W t.G k t.semi.separated
    (GlobalTheory.T.torsion_representable_finite_etale E H R hR t P W hW hp ψW k hk).2.1 N hN.1 hN.2.1 u (e ≫ x₀) hu
    (by rw [← MonObj.comp_pow, z5, MonObj.comp_one]) (fun F _ _ _ a b s ha hb => by
      obtain ⟨qa, hqa, -⟩ := (existsUnique_pair_iff (F := F) (a ≫ genι (overW W N)).left p₀).2
        (Over.w (a ≫ genι (overW W N)))
      obtain ⟨qb, hqb, -⟩ := (existsUnique_pair_iff (F := F) (b ≫ genι (overW W N)).left p₀).2
        (Over.w (b ≫ genι (overW W N)))
      obtain ⟨g, hg⟩ := exists_isPullF (s ≫ e) (Φ Z c₀)
      obtain ⟨h, h1, h2⟩ := z3
      obtain ⟨h', hh⟩ := exists_isPullF (s ≫ e) h
      let qd : QkPt P.D.toPre F k := ⟨0, g, h', isNsmul_restrict hg hh h1,
        isIota_zero P.D.tau_bimult (isZero_restrict hh h2)⟩
      have ia : IsImage P F k qa (a ≫ u).left := hu' F a.left (Over.w a) qa hqa
      have ib : IsImage P F k qb (b ≫ u).left := hu' F b.left (Over.w b) qb hqb
      have id : IsImage P F k qd (s ≫ e ≫ x₀).left := by
        rw [← Category.assoc]
        exact hgen F (s ≫ e).left (Over.w _) qd rfl hg
      refine isImage_mul hP hk ⟨qa, ?_, ?_, qk_equiv_refl P.D.tau_bimult qa⟩ ib id ia
      · exact hqa.1.trans (hqb.1.symm.trans (add_zero _).symm)
      · have ea := hqa.2
        have eb := hqb.2
        rw [← hc] at ea eb
        rw [isPullF_iff_eq hΦ] at ea eb hg
        have add := hΦ.2 _ ((b ≫ genι (overW W N)) ≫ c) ((s ≫ e) ≫ c₀)
        have em : ((b ≫ genι (overW W N)) ≫ c) * ((s ≫ e) ≫ c₀) = (a ≫ genι (overW W N)) ≫ c := by
          rw [← ha, ← hb, Category.assoc, Category.assoc, Category.assoc, he', ← MonObj.comp_mul,
            mul_inv_cancel_left]
        rw [em, ← ea, ← eb, ← hg] at add
        exact add)
  refine ⟨v, hv, fun F _ _ _ x hx q hq => ?_⟩
  let x' : Sp F ⟶ (genPart (overW W N)).left := pullback.lift x (jFK (R := R) F) hx
  have e₁ : x' ≫ (genι (overW W N)).left = x := pullback.lift_fst _ _ _
  have := hu' F x' (by
    show x' ≫ (genι (overW W N)).left ≫ _ = _
    rw [← Category.assoc, e₁]
    exact hx) q (e₁.symm ▸ hq)
  rwa [← hv', Over.comp_left, ← Category.assoc, e₁] at this
