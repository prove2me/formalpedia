-- Prove2me | Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeConclusionIff
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeConclusionIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:43:43.375285+00:00
-- url     : https://prove2.me/theorems/ce4e5d1c-95d1-4143-863c-39efe9fd25cf
-- title:
--   Cube Conclusion Iff
-- statement:
--   Definitions and structural lemmas for Cube Conclusion Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/CubeConclusionIff.lean

import Mathlib
import Definitions.hex_34.hex_7d.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_CubicalPullbackLaw
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_47.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_CanonGenIsGen
import Definitions.hex_2b.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubeFaceMiddleProjProd
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linCombIso_isGen
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_06.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cocycle_sameSum
import Theorems.hex_3b.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_face_sameSum
import Theorems.hex_e1.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_swap_first_two_same_sum
import Theorems.hex_f2.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_swap_last_two_same_sum
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_d8.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_idx_exists
import Theorems.hex_12.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_gU_res
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_af.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_gU_iso
import Theorems.hex_a5.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_gU_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gm gm_res gm_pull unit_ext exists_chart gm_cocycle gm_self)
namespace GlobalTheory.GtCubeCompare
section General
variable {X Y Z : Scheme.{0}}
theorem isGen_of_maps {A B : LB X} (hA : A.IsLB) {w : LB.Iso A B} (hw : w.IsGen) {a : LB.Gen A}
    {b : LB.Gen B} (h : LB.Gen.Maps w a b) : b.IsGen := by
  intro i j
  apply Pdiv.PullbackComparison.unit_ext
  intro x hx
  obtain ⟨q, hq⟩ := exists_chart hA x
  have e1 := congrArg (Pdiv.PullbackComparison.gU x (⟨hx.1, hq⟩ : x ∈ B.U i ⊓ A.U q)) (h (i, q))
  have e2 := congrArg (Pdiv.PullbackComparison.gU x (⟨hx.2, hq⟩ : x ∈ B.U j ⊓ A.U q)) (h (j, q))
  have e3 := Transport.gU_iso w hw i j q q x ⟨hq, hx.1⟩ ⟨hq, hx.2⟩
  simp only [id] at e1 e2
  erw [map_mul, Pdiv.PullbackComparison.gU_res, Pdiv.PullbackComparison.gU_res] at e1 e2
  erw [Transport.gU_self hA x hq] at e3
  erw [map_mul, Pdiv.PullbackComparison.gU_res, Pdiv.PullbackComparison.gU_res, e1, e2, e3]
  simp only [inv_one, _root_.mul_one]
  exact _root_.mul_assoc _ _ _
def idIso (L : LB X) : LB.Iso L L := ⟨fun p => L.g p.1 p.2⟩
variable {A B : LB X}
def gw (w : LB.Iso A B) (f : Y ⟶ X) (y : Y) (p : B.ι) (q : A.ι) : (Y.presheaf.stalk y)ˣ :=
  gm f y (B.U p ⊓ A.U q) (w.s (p, q))
theorem gm_linCombIso (w : LB.Iso A B) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ)
    (p : K → B.ι) (q : K → A.ι) (r : Z ⟶ Y) (z : Z)
    (hz : r z ∈ LB.wchart B φ p ⊓ LB.wchart A φ q) :
    gm r z (LB.wchart B φ p ⊓ LB.wchart A φ q) ((LB.linCombIso w φ ε).s (p, q)) =
      ∏ a, gw w (r ≫ φ a) z (p a) (q a) ^ ε a := by
  refine (map_prod _ _ _).trans (Finset.prod_congr rfl fun a _ =>
    (map_zpow _ _ _).trans (congrArg (· ^ ε a) ?_))
  have hm : (φ a) (r z) ∈ B.U (p a) ⊓ A.U (q a) :=
    ⟨LB.wchart_le B φ p a hz.1, LB.wchart_le A φ q a hz.2⟩
  exact (gm_res r z _ hz _).trans (gm_pull r (φ a) z (B.U (p a) ⊓ A.U (q a)) hm _)
def PM (w : LB.Iso A B) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ)
    (a : LB.Gen (LB.LinComb A φ ε)) (b : LB.Gen (LB.LinComb B φ ε)) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (p : K → B.ι) (q : K → A.ι),
    r z ∈ LB.wchart B φ p → r z ∈ LB.wchart A φ q →
    gm r z (LB.wchart B φ p) (b.s p) =
      (∏ k, gw w (r ≫ φ k) z (p k) (q k) ^ ε k) * gm r z (LB.wchart A φ q) (a.s q)
theorem maps_iff_pm (w : LB.Iso A B) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ)
    (a : LB.Gen (LB.LinComb A φ ε)) (b : LB.Gen (LB.LinComb B φ ε)) :
    LB.Gen.Maps (LB.linCombIso w φ ε) a b ↔ PM w φ ε a b := by
  constructor
  · intro H Z r z p q hp hq
    have hm : r z ∈ LB.wchart B φ p ⊓ LB.wchart A φ q := ⟨hp, hq⟩
    have := congrArg (gm r z (LB.wchart B φ p ⊓ LB.wchart A φ q)) (H (p, q))
    rw [← gm_linCombIso w φ ε p q r z hm]
    exact (gm_res r z _ hm _).symm.trans
      (this.trans ((map_mul _ _ _).trans (congrArg _ (gm_res r z _ hm _))))
  · rintro H ⟨p, q⟩
    apply unit_ext
    intro x hx
    have := H _ (𝟙 Y) x p q hx.1 hx.2
    rw [← gm_linCombIso w φ ε p q (𝟙 Y) x hx] at this
    exact (gm_res _ x _ hx _).trans
      (this.trans ((map_mul _ _ _).trans (congrArg _ (gm_res _ x _ hx _))).symm)
variable {w : LB.Iso A B} {K K' : Type} [Fintype K] [Fintype K']
theorem PM.pullGen {φ : K → (Y ⟶ X)} {ε : K → ℤ} {a : LB.Gen (LB.LinComb A φ ε)}
    {b : LB.Gen (LB.LinComb B φ ε)} (H : PM w φ ε a b) (h : Z ⟶ Y) :
    PM w (fun k => h ≫ φ k) ε (LB.pullGen A φ ε a h) (LB.pullGen B φ ε b h) := by
  intro T r z p q hp hq
  have hp' : h (r z) ∈ LB.wchart B φ p := Set.mem_iInter.2 fun k => Set.mem_iInter.1 hp k
  have hq' : h (r z) ∈ LB.wchart A φ q := Set.mem_iInter.2 fun k => Set.mem_iInter.1 hq k
  have e := H T (r ≫ h) z p q hp' hq'
  simp only [Category.assoc] at e
  refine ((gm_res r z _ hp _).trans (gm_pull r h z _ hp' _)).trans (e.trans (congrArg _ ?_))
  exact ((gm_res r z _ hq _).trans (gm_pull r h z _ hq' _)).symm
theorem PM.mulGen {φ : K → (Y ⟶ X)} {ε : K → ℤ} {a : LB.Gen (LB.LinComb A φ ε)}
    {b : LB.Gen (LB.LinComb B φ ε)} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
    {a' : LB.Gen (LB.LinComb A φ' ε')} {b' : LB.Gen (LB.LinComb B φ' ε')} (H : PM w φ ε a b)
    (H' : PM w φ' ε' a' b') :
    PM w (Sum.elim φ φ') (Sum.elim ε ε') (LB.mulGen A φ ε φ' ε' a a')
      (LB.mulGen B φ ε φ' ε' b b') := by
  intro T r z p q hp hq
  have e := H T r z (p ∘ Sum.inl) (q ∘ Sum.inl)
    (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hp (Sum.inl k))
    (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hq (Sum.inl k))
  have e' := H' T r z (p ∘ Sum.inr) (q ∘ Sum.inr)
    (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hp (Sum.inr k))
    (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hq (Sum.inr k))
  refine ((map_mul _ _ _).trans (congrArg₂ (· * ·) ((gm_res r z _ hp _).trans e)
    ((gm_res r z _ hp _).trans e'))).trans ?_
  rw [Fintype.prod_sum_type, _root_.mul_mul_mul_comm]
  exact congrArg _ ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (gm_res r z _ hq _) (gm_res r z _ hq _))).symm
theorem PM.oneGen (w : LB.Iso A B) :
    PM (Y := Y) w (K := PEmpty) PEmpty.elim PEmpty.elim (LB.oneGen A) (LB.oneGen B) := by
  intro T r z p q _ _
  refine (map_one _).trans ?_
  rw [Fintype.prod_empty, _root_.one_mul]
  exact (map_one _).symm
theorem corr_of_pm (hA : A.IsLB) {φ : K → (Y ⟶ X)} {ε : K → ℤ} {a : LB.Gen (LB.LinComb A φ ε)}
    {b : LB.Gen (LB.LinComb B φ ε)} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
    {a' : LB.Gen (LB.LinComb A φ' ε')} {b' : LB.Gen (LB.LinComb B φ' ε')} (H : PM w φ ε a b)
    (H' : PM w φ' ε' a' b') (hS : LB.SameSum φ ε φ' ε') (hc : LB.Gen.Corr A φ ε φ' ε' a a') :
    LB.Gen.Corr B φ ε φ' ε' b b' := by
  classical
  intro j j' cj cj' cjj
  apply unit_ext
  intro y hy
  obtain ⟨idx, hidx⟩ := Out.TLinPf.idx_exists A hA y
  have m : y ∈ LB.wchart A φ (fun k => idx (φ k)) := Set.mem_iInter.2 fun k => hidx _
  have m' : y ∈ LB.wchart A φ' (fun k => idx (φ' k)) := Set.mem_iInter.2 fun k => hidx _
  have e := H Y (𝟙 Y) y j _ hy.1 m
  have e' := H' Y (𝟙 Y) y j' _ hy.2 m'
  refine (gm_res _ y _ hy _).trans (e.trans (Eq.trans ?_ ((gm_res _ y _ hy _).trans e').symm))
  have hmm : (𝟙 Y : Y ⟶ Y) y ∈ LB.wchart A φ (fun k => idx (φ k)) ⊓
    LB.wchart A φ' (fun k => idx (φ' k)) := ⟨m, m'⟩
  have hmid := congrArg (gm (𝟙 Y) y _) (hc (fun k => idx (φ k)) (fun k => idx (φ' k))
    (fun _ _ e => congrArg idx e) (fun _ _ e => congrArg idx e) (fun _ _ e => congrArg idx e))
  refine congrArg₂ (· * ·) ?_
    ((gm_res _ y _ hmm _).symm.trans (hmid.trans (gm_res _ y _ hmm _)))
  let F : (Y ⟶ X) → (Y.presheaf.stalk y)ˣ := fun ζ =>
    if hz : ∃ k, φ k = ζ then gw w ζ y (j hz.choose) (idx ζ)
    else if hz' : ∃ k', φ' k' = ζ then gw w ζ y (j' hz'.choose) (idx ζ) else 1
  have hF : ∀ k, gw w (𝟙 Y ≫ φ k) y (j k) (idx (φ k)) = F (φ k) := by
    intro k
    have hz : ∃ k', φ k' = φ k := ⟨k, rfl⟩
    show _ = (if hz : ∃ k', φ k' = φ k then _ else _)
    rw [dif_pos hz, cj _ _ hz.choose_spec, Category.id_comp]
  have hF' : ∀ k, gw w (𝟙 Y ≫ φ' k) y (j' k) (idx (φ' k)) = F (φ' k) := by
    intro k
    show _ = (if hz : ∃ k', φ k' = φ' k then _ else if hz' : ∃ k', φ' k' = φ' k then _ else _)
    by_cases hz : ∃ k', φ k' = φ' k
    · rw [dif_pos hz, cjj _ _ hz.choose_spec, Category.id_comp]
    · have hz' : ∃ k', φ' k' = φ' k := ⟨k, rfl⟩
      rw [dif_neg hz, dif_pos hz', cj' _ _ hz'.choose_spec, Category.id_comp]
  simp only [hF, hF']
  exact Out.Canon.prod_sameSum φ ε φ' ε' hS F
end General
section Group
open GlobalTheory.IndefiniteRowSideFullHecke.CubicalPullbackLaw
def transportCubical {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L M : RigLB G}
    (w : LB.Iso L.L M.L) (hw : w.IsGen) (c : CubicalStr G L) (t : LB.Gen (Theta G M.L))
    (h : LB.Gen.Maps (LB.linCombIso w (thφ G (x3 G)) thε) c.t t) : CubicalStr G M :=
  have H : PM w (thφ G (x3 G)) thε c.t t := (maps_iff_pm w _ _ _ _).1 h
  { t := t
    isGen := isGen_of_maps (LB.isLB_linComb L.isLB (thφ G (x3 G)) thε)
      (DVR.linCombIso_isGen w hw _ _) h
    face := fun i => corr_of_pm L.isLB (H.pullGen _) (PM.oneGen w)
      (Out.CubePf.face_sameSum G i) (c.face i)
    cubeSymmetric_swap_first := corr_of_pm L.isLB H (H.pullGen _) (Out.CubePf.swap_first_two_same_sum G) c.cubeSymmetric_swap_first
    cubeSymmetric_swap_last := corr_of_pm L.isLB H (H.pullGen _) (Out.CubePf.swap_last_two_same_sum G) c.cubeSymmetric_swap_last
    cocycle := corr_of_pm L.isLB ((H.pullGen _).mulGen (H.pullGen _))
      ((H.pullGen _).mulGen (H.pullGen _)) (Out.CubePf.cocycle_sameSum G) c.cocycle }
variable {S S' : Scheme.{0}}
end Group
end GlobalTheory.GtCubeCompare
end


