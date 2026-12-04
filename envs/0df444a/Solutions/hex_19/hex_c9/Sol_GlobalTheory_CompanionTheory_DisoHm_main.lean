-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DisoHm.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:18:14.504475+00:00
-- url     : https://prove2.me/submissions/9ded18c5-d478-4185-88a6-c4add35f2527

import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Theorems.hex_c3.hex_7e.Thm_GlobalTheory_CompanionTheory_DisoHm_local_bij
import Theorems.hex_68.hex_37.Thm_GlobalTheory_CompanionTheory_DisoHm_inU_top
import Theorems.hex_4e.hex_49.Thm_GlobalTheory_CompanionTheory_DisoHm_top_L
import Theorems.hex_54.hex_b3.Thm_GlobalTheory_CompanionTheory_DisoHm_top_O
import Theorems.hex_e5.hex_40.Thm_GlobalTheory_CompanionTheory_DisoHm_glue
import Theorems.hex_be.hex_51.Thm_CrystallineSemistableComparison_P_prism
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_89.hex_0a.Thm_CrystallineSemistableComparison_RL_glue
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_c0.hex_1a.Thm_GlobalTheory_CompanionTheory_DisoHm_inU_G
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_3d.hex_24.Thm_GlobalTheory_T_coordinates_restrict_affine_open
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm
namespace GlobalTheory.CompanionTheory.DisoHm
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (h : OL l O) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (U : Cov q) (s : ℕ) (hs : ∀ α, U.d α < s) (m : ℕ) (hG : ∀ T, TO q l s {⊤} T → Good (l := l) T m) (j : ℕ), DH.LocCmpq → DH.Zar2 → DH.PolyAll → KH.PolyTf → DH.ChartAlg → DH.ChartP → DH.ChartGood → DH.ChartGrConst → DH.IsFilS → KH.GlobBcSt → Function.Bijective ((gMor h (TO q l s {⊤}) m hG).pull j) := by
  intro l _ O _ h X q U s hs m hG j hLoc hZ hPA hPT hCA hCP hCG _ _ _
  have hUs : sSup (Set.range U.U) = ⊤ := by
    rw [sSup_range]
    exact U.cover
  have htop : ∀ 𝒱 : Set X.Opens, TO q l s 𝒱 ≤ TO q l s {⊤} := fun 𝒱 T hT => ⟨hT.1, ⊤, rfl, inU_top T⟩
  have hQ : ∀ (𝒱 : Set X.Opens) T, TO q l s 𝒱 T → Good (l := l) T m := fun 𝒱 T hT => hG T (htop 𝒱 T hT)
  have hP : ∀ (𝒱 : Set X.Opens) T, St (⊤ : ObjectProperty (Thick (Lm h q m))) 𝒱 ((GF h (TO q l s 𝒱) m (hQ 𝒱)).obj T) := fun 𝒱 T => by
    obtain ⟨-, V, hV, hin⟩ := T.property
    exact ⟨trivial, V, hV, inU_G h T.obj m _ hin⟩
  have g := glue h U s m hQ hP (fun S hS j => by
    obtain ⟨α, hα⟩ := hS
    obtain ⟨c', -⟩ := GlobalTheory.T.coordinates_restrict_affine_open (U.c α) (iInf₂_le α hα : (⨅ α ∈ S, U.U α) ≤ U.U α) (U.inter S ⟨α, hα⟩)
    exact local_bij hLoc hPA hPT hCA hCP hCG h c' s (hs α) m _ _ j) j
  have tL := top_L hZ h q m _ hUs j
  have tO := top_O hZ q l s _ hUs (htop _) ((l : O) ^ m) j
  refine (Function.Bijective.of_comp_iff' tO _).1 ?_
  have e : ⇑((resO (htop (Set.range U.U)) ((l : O) ^ m)).pull j) ∘ ⇑((gMor h (TO q l s {⊤}) m hG).pull j) =
      ⇑((gP h (TO q l s (Set.range U.U)) m (hQ _) (St ⊤ (Set.range U.U)) (hP _)).pull j) ∘
      ⇑((CH.Mor.restrict (OMm h q m) (St (⊤ : ObjectProperty (Thick (Lm h q m))) (Set.range U.U)).ι).pull j) := by
    funext x
    refine ((CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id O) (gMor h (TO q l s {⊤}) m hG) (resO (htop (Set.range U.U)) ((l : O) ^ m)) j x).1).symm.trans
      (Eq.trans ?_ ((CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id O) (CH.Mor.restrict (OMm h q m) (St (⊤ : ObjectProperty (Thick (Lm h q m))) (Set.range U.U)).ι)
        (gP h (TO q l s (Set.range U.U)) m (hQ _) (St ⊤ (Set.range U.U)) (hP _)) j x).1))
    refine CrystallineSemistableComparison.P.prism (σ := RingHom.id O) (CH.Mor.comp (σ'' := RingHom.id O) (gMor h (TO q l s {⊤}) m hG) (resO (htop (Set.range U.U)) ((l : O) ^ m)))
      (CH.Mor.comp (σ'' := RingHom.id O) (CH.Mor.restrict (OMm h q m) (St (⊤ : ObjectProperty (Thick (Lm h q m))) (Set.range U.U)).ι)
        (gP h (TO q l s (Set.range U.U)) m (hQ _) (St ⊤ (Set.range U.U)) (hP _))) (𝟙 _) (fun T y => ?_) j x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (show GB (l := l) T.obj m from y)
    first
      | rfl
      | (simp only [NatTrans.id_app, CategoryTheory.Functor.map_id]; rfl)
  rw [e]
  exact g.comp tL
end GlobalTheory.CompanionTheory.DisoHm
