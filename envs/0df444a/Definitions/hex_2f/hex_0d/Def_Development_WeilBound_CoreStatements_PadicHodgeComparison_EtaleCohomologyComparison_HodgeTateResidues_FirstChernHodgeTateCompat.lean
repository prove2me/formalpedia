-- Prove2me | Definitions.hex_2f.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompat
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T21:02:33.628672+00:00
-- url     : https://prove2.me/theorems/2f0dd262-f4fd-53c4-820d-03faa2c6ee27
-- title:
--   First Chern Hodge Tate Compat
-- statement:
--   Definitions and structural lemmas for First Chern Hodge Tate Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/FirstChernHodgeTateCompat.lean

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_03.hex_ce.Thm_Formalism_Per6_Loc2_hom_ext
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_CompanionTheory_CocCls_uq_map
import Theorems.hex_ae.hex_0e.Thm_GlobalTheory_CompanionTheory_FirstChernPullback_u_congr
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_97.hex_5e.Thm_GlobalTheory_CompanionTheory_PDMap_fil_mul_le
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.HT
open Pb GlobalTheory.CompanionTheory
namespace FirstChernHodgeTateFacts
section Gen
variable {R R' : Type} [CommRing R] [CommRing R'] {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {A : C ⥤ CommAlgCat.{0} R}
  {A' : C' ⥤ CommAlgCat.{0} R'} {σ : R →+* R'}
end Gen
section Lat
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (𝒱 : Set X.Opens)
theorem le_top' : TS γ q l s 𝒱 ≤ TS γ q l s {⊤} := fun _ h => ⟨h.1, ⊤, rfl, fun _ _ => trivial⟩
abbrev G0 : (TS γ q l s 𝒱).FullSubcategory ⥤ Thick ((B.schFn q).cr (nlBase A I γ 0) rfl (κA O I)) := (TS γ q l s 𝒱).ι
abbrev Lf (D : E.LineData X) : Type 1 :=
  B.CLift (q := q) (b := nlBase A I γ 0) (ht := rfl) (κ := κA O I) (G0 γ q l s 𝒱) D
variable {γ q l s 𝒱}
def zz {D : E.LineData X} (Λ : Lf γ q l s 𝒱 D) (t : ComposableArrows (TS γ q l s 𝒱).FullSubcategory 2) :
    (sP (TS γ q l s 𝒱)).A.obj (t.obj (Fin.last 2)) := ((show (t.obj (Fin.last 2)).obj.B from (Λ.r t).val) - 1 : (t.obj (Fin.last 2)).obj.B)
variable (𝒱) in

abbrev resG (r j : ℕ) (z : HG (TS γ q l s {⊤}) r j) : HG (TS γ q l s 𝒱) r j :=
  ((incl (le_top' γ q l s 𝒱)).sq (incl_fil _ (r : ℤ)) (incl_fil _ ((r : ℤ) + 1))).pull j z
section Red
variable {R : Type} [CommRing R] {I' : Ideal R} {γ' : DividedPowers I'} {κ' : O →+* R ⧸ I'} {n : ℕ} (d : RedIn γ' κ' γ l n)
abbrev Gr : (TS γ q l s 𝒱).FullSubcategory ⥤ Thick ((B.schFn q).cr (nlBase R I' γ' l) rfl κ') := redG q s d 𝒱
def redL {D : E.LineData X} (Λ : Lf γ q l s 𝒱 D) :
    B.CLift (q := q) (b := nlBase R I' γ' l) (ht := rfl) (κ := κ') (Gr (q := q) (s := s) (𝒱 := 𝒱) d) D where
  p T := Spec.map (CommRingCat.ofHom (qBar T.obj l n)) ≫ Λ.p T
  hp T := by
    rw [Category.assoc]
    exact congrArg (Spec.map (CommRingCat.ofHom (qBar T.obj l n)) ≫ ·) (Λ.hp T)
  w {T T'} φ := Units.map (Ideal.Quotient.mk (lnT T'.obj l n)).toMonoidHom (Λ.w φ)
  hw {T T'} φ h := by
    have e : B.thSp ((Gr d).map φ) ≫ Spec.map (CommRingCat.ofHom (qBar T.obj l n)) ≫ Λ.p T =
        Spec.map (CommRingCat.ofHom (qBar T'.obj l n)) ≫ B.thSp ((G0 γ q l s 𝒱).map φ) ≫ Λ.p T := by
      unfold B.thSp
      rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 2
      exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))
    have h' : (Spec.map (CommRingCat.ofHom (qBar T'.obj l n)) ≫ B.thSp ((G0 γ q l s 𝒱).map φ) ≫ Λ.p T) ≫ D.f =
        (Spec.map (CommRingCat.ofHom (qBar T'.obj l n)) ≫ Λ.p T') ≫ D.f := e ▸ h
    have k1 := congrArg Units.val (CocCls.uq_map D (qBar T'.obj l n) _ _ (CocCls.hh Λ φ) h')
    have k2 := congrArg (qBar T'.obj l n) (Λ.hw φ (CocCls.hh Λ φ))
    exact (k2.trans k1.symm).trans (FirstChernPullback.u_congr D e.symm rfl h' h)
variable {Λ₀ : Type} [CommRing Λ₀] (c : Λ₀ →+* R) (lam : Λ₀ →+* A) (hc : ∀ a, d.ρ (c a) = Ideal.Quotient.mk _ (lam a))
def redSub' (r : ℕ) : CH.Mor (redG q s d 𝒱 ⋙ (B.pdS (nlFun γ' l X q κ') c r).fn)
    (sq (stdI (TS γ q l s 𝒱) (some (r : ℤ)) ((l : A) ^ n)) (stdI (TS γ q l s 𝒱) (some ((r : ℤ) + 1)) ((l : A) ^ n))) lam where
  G := 𝟭 _
  τ T := (redSub q s 𝒱 d c lam hc r).τ T
  nat φ x := (redSub q s 𝒱 d c lam hc r).nat φ x
end Red
end Lat
section Rat
variable {O A K B : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing K] [CommRing B] [Algebra K B] {I : Ideal A}
  {γ : DividedPowers I} {IB : Ideal B} {γB : DividedPowers IB} {X X' : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
  {q' : X' ⟶ Spec (CommRingCat.of K)} {ι : A →+* B} (m : NMor γ q (κA O I) γB q' (κA K IB) ι) {l s : ℕ}
  (hm : ∀ T, TS γB q' 1 s {⊤} T → TS γ q l s {⊤} ((m.mor 0).obj T)) (D : E.LineData X)
abbrev 𝒲 : Set X'.Opens := (fun V : X.Opens => m.u ⁻¹ᵁ V) '' 𝒱D D
include hm in
theorem hm' (T : Thick (nlFun γB 0 X' q' (κA K IB))) (h : TS γB q' 1 s (𝒲 m D) T) : TS γ q l s (𝒱D D) ((m.mor 0).obj T) := by
  obtain ⟨h1, -, ⟨V, hV, rfl⟩, hT⟩ := h
  exact ⟨(hm T ⟨h1, ⊤, rfl, fun _ _ => trivial⟩).1, V, hV, hT⟩
abbrev sm' : SMor (sP (TS γ q l s (𝒱D D))) (sP (TS γB q' 1 s (𝒲 m D))) ι := m.smor _ _ (hm' m hm D)
abbrev gK (s : ℕ) : (TS γB q' 1 s (𝒲 m D)).FullSubcategory ⥤ Thick (smFun X' q') := (kS γB q' (TS γB q' 1 s (𝒲 m D))).G
theorem pt_gK (T : (TS γB q' 1 s (𝒲 m D)).FullSubcategory) : pt ((gK m D s).obj T) = pt T.obj := Category.comp_id _
def liftK (Λ : Lf γ q l s (𝒱D D) D) : CLiftK (gK m D s) (D.pb m.u) where
  p T := pullback.lift (Λ.p ((sm' m hm D).G.obj T)) (pt T.obj) (Λ.hp ((sm' m hm D).G.obj T))
  hp T := (pullback.lift_snd _ _ _).trans (pt_gK m D T).symm
  w φ := Λ.w ((sm' m hm D).G.map φ)
  hw {T T'} φ h := by
    refine (Λ.hw ((sm' m hm D).G.map φ) (CocCls.hh Λ _)).trans (FirstChernPullback.u_congr D ?_ ?_ _ _)
    · rw [Category.assoc, pullback.lift_fst]; rfl
    · exact (pullback.lift_fst _ _ _).symm
variable {t : B} (ht : t ∈ IB)
def muM (Q : ObjectProperty (Thick (nlFun γB 0 X' q' (κA K IB)))) (a r : ℕ) :
    CH.Mor (grT (smFun X' q') a) (sq (sFil Q r) (sFil Q ((r : ℤ) + 1))) (algebraMap K B) :=
  (kS γB q' Q).sqC (t ^ (r - a)) (a := thFil _ (a : ℤ)) (b := thFil _ ((a : ℤ) + 1)) (a' := sFil Q r) (b' := sFil Q ((r : ℤ) + 1))
    (fun T _ hx => fil_mul_le (b := nlBase B IB γB 0) ht (r := a) (r' := r) (by omega) T.obj hx)
    fun T _ hx => fil_mul_le (b := nlBase B IB γB 0) ht (r := a + 1) (r' := r + 1) (by omega) T.obj hx
def muM' (Q : ObjectProperty (Thick (nlFun γB 0 X' q' (κA K IB)))) (a r : ℕ) :
    CH.Mor (sq ((thFil (smFun X' q') (a : ℤ)).res (kS γB q' Q).G) ((thFil (smFun X' q') ((a : ℤ) + 1)).res (kS γB q' Q).G))
      (sq (sFil Q r) (sFil Q ((r : ℤ) + 1))) (algebraMap K B) where
  G := 𝟭 _
  τ T := (muM ht Q a r).τ T
  nat φ x := (muM ht Q a r).nat φ x
end Rat
end FirstChernHodgeTateFacts
end CrystallineSemistableComparison.HT


