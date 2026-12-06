-- Prove2me | Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T19:48:23.887301+00:00
-- url     : https://prove2.me/theorems/6f4c845c-0b73-5a95-bf66-07d40291793a
-- title:
--   Pull T
-- statement:
--   Definitions and structural lemmas for Pull T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusFactorisation/PullT.lean

import Mathlib
import Definitions.hex_7f.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PhiTTmul
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_1f.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_MuMor
import Definitions.hex_fb.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_FlatAcr
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Theorems.hex_93.hex_f1.Thm_CrystallineSemistableComparison_B_dd_gal
import Theorems.hex_7b.hex_28.Thm_CrystallineSemistableComparison_B_dd_red
import Theorems.hex_e8.hex_27.Thm_CrystallineSemistableComparison_PAlg_dpP_phi
import Theorems.hex_7c.hex_17.Thm_CrystallineSemistableComparison_PAlg_galBase_cris
import Theorems.hex_c7.hex_1d.Thm_CrystallineSemistableComparison_PAlg_phi_cris
import Theorems.hex_2f.hex_d4.Thm_CrystallineSemistableComparison_Pb_dp_wn
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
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
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
namespace CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem κm_eq (r : Res l K) (n : ℕ) (x : OK l K) (w : WittVector l r.k) (hw : WittVector.constantCoeff w = r.ρ x) :
    Mid.κm r n x = Ideal.Quotient.mk _ ((base l).cris n (r.w w)) := by
  change Ideal.quotientMap _ (Mid.wn r n) (Mid.im_le r n) (Wc.res l r.k n (r.ρ x)) = _
  rw [← hw, Wc.res_coeff, Ideal.quotientMap_mk, Mid.wn_mk]
theorem red_κm (r : Res l K) {m n : ℕ} (h : n ≤ m) :
    (Ideal.quotientMap _ ((base l).red h) (B.red_le true h)).comp (Mid.κm r m) = Mid.κm r n := RingHom.ext fun x => by
  obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective l (r.ρ x)
  rw [RingHom.comp_apply, κm_eq r m x w hw, κm_eq r n x w hw, Ideal.quotientMap_mk, B.red_cris]
theorem gal_κm (r : Res l K) (σ : Gal(PadicAlgCl l/K)) (hσ : ∀ w, ACris.galCris σ (r.w w) = r.w w) (n : ℕ) :
    (Ideal.quotientMap _ (galBase σ n) (B.gal_le σ true n)).comp (Mid.κm r n) = Mid.κm r n := RingHom.ext fun x => by
  obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective l (r.ρ x)
  rw [RingHom.comp_apply, κm_eq r n x w hw, Ideal.quotientMap_mk, galBase_cris, hσ]
abbrev OT (r : Res l K) (M : Model l K) (n : ℕ) : Thick (Mid.Lm r M n) ⥤ ModuleCat.{0} (Acris l) :=
  B.OM (Mid.Lm r M n) ((base l).cris n)
def redT (r : Res l K) (M : Model l K) {m n : ℕ} (h : n ≤ m) : CH.Mor (OT r M m) (OT r M n) (RingHom.id _) :=
  B.omMor (B.crMor (F := B.schFn M.p) (F' := B.schFn M.p) (b := B.bs l true m) (b' := B.bs l true n) (ht := rfl) (ht' := rfl)
    ((base l).red h) rfl (B.dd_red true _ h) (B.basePt _ _ (red_κm r h)) fun _ _ _ => rfl) (RingHom.id _) (B.red_cris _ h)
def HMS (r : Res l K) (M : Model l K) (j : ℕ) : Sys.{1} (Acris l) where
  M n := Mid.HM r M n j
  r n := (redT r M n.le_succ).pull j
def galT' (r : Res l K) (M : Model l K) (σ : Gal(PadicAlgCl l/K)) (hσ : ∀ w, ACris.galCris σ (r.w w) = r.w w) (n : ℕ) :
    CH.Mor (OT r M n) (OT r M n) (ACris.galCris σ) :=
  B.omMor (B.crMor (F := B.schFn M.p) (F' := B.schFn M.p) (b := B.bs l true n) (b' := B.bs l true n) (ht := rfl) (ht' := rfl)
    (galBase σ n) rfl (B.dd_gal true σ n) (B.basePt _ _ (gal_κm r σ hσ n)) fun _ _ _ => rfl) (ACris.galCris σ) (galBase_cris σ n)
def phiPtT {O : Type} [CommRing O] (F : B.Fn O) (n : ℕ) (κ₁ : O →+* (B.bs l true n).R ⧸ (B.bs l true n).I) :
    F.ptK κ₁ ⟶ F.ptK κ₁ where
  app B₀ := TypeCat.ofHom fun z => (F.ptK _).map (CommRingCat.ofHom (B.frb (B.l_zero z.1.1))) z
  naturality B₀ B' φ := by
    ext z
    exact B.map_sq (F.ptK _) φ (CommRingCat.ofHom (B.frb (B.l_zero (φ.hom.comp z.1.1))))
      (CommRingCat.ofHom (B.frb (B.l_zero z.1.1))) φ (RingHom.ext fun x => (map_pow φ.hom x l).symm) z
def phiT' (r : Res l K) (M : Model l K) (n : ℕ) : CH.Mor (OT r M n) (OT r M n) (ACris.phi ℂ_[l] l) :=
  B.omMor (B.crMor (F := B.schFn M.p) (F' := B.schFn M.p) (b := B.bs l true n) (b' := B.bs l true n) (ht := rfl) (ht' := rfl)
    ((base l).phi n) rfl ((base l).dpP_phi n) (phiPtT _ n _) fun _ y r =>
      ((congrArg y.1.1 (B.phi_mk (base l) n r)).trans (map_pow y.1.1 _ l)).symm) (ACris.phi ℂ_[l] l) ((base l).phi_cris n)
def pullT' (r : Res l K) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (n : ℕ) :
    CH.Mor (OT r N n) (OT r M n) (RingHom.id _) :=
  B.omMor (B.crMor (F := B.schFn N.p) (F' := B.schFn M.p) (b := B.bs l true n) (b' := B.bs l true n) (ht := rfl) (ht' := rfl)
    (RingHom.id _) rfl (DPMorphism.id _).isDPMorphism ((B.schMap u hu).ptK _) fun _ _ _ => rfl) (RingHom.id _) fun _ => rfl
def phiM (r : Res l K) (M : Model l K) (n j : ℕ) : Mid.HM r M n j →ₛₗ[ACris.phi ℂ_[l] l] Mid.HM r M n j := (phiT' r M n).pull j
def galM (r : Res l K) (M : Model l K) (σ : Gal(PadicAlgCl l/K)) (hσ : ∀ w, ACris.galCris σ (r.w w) = r.w w) (n j : ℕ) :
    Mid.HM r M n j →ₛₗ[ACris.galCris σ] Mid.HM r M n j := (galT' r M σ hσ n).pull j
def pullM (r : Res l K) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (n j : ℕ) :
    Mid.HM r N n j →ₗ[Acris l] Mid.HM r M n j := (pullT' r u hu n).pull j
def bWMor (r : Res l K) (M : Model l K) (n : ℕ) : CH.Mor (Wc.OM l (B.schFn M.p) r.ρ n) (OT r M n) r.w :=
  B.omMor (B.crMor (F := B.schFn M.p) (F' := B.schFn M.p) (b := Wc.bs l r.k n) (b' := B.bs l true n) (ht := rfl) (ht' := rfl)
    (Mid.wn r n) rfl (dp_wn r n) (B.basePt _ (Ideal.quotientMap _ (Mid.wn r n) (Mid.im_le r n)) rfl) fun _ _ _ => rfl)
    r.w (Mid.wn_mk r n)
abbrev HSW (r : Res l K) (M : Model l K) (j : ℕ) : Sys.{1} (WittVector l r.k) := Wc.HS l (B.schFn M.p) r.ρ j
def bW (r : Res l K) (M : Model l K) (n j : ℕ) : (HSW r M j).M n →ₛₗ[r.w] Mid.HM r M n j := (bWMor r M n).pull j
def LS (r : Res l K) : Prop := ∀ M : Model l K, M.Sm → ∀ j,
  Nonempty (Tw.LSeq l (HSW r M j) (HSW r M (j + 1))) ∧ IsFiniteLength (WittVector l r.k) ((HSW r M j).M 1)
def GalW (r : Res l K) : Prop := ∀ (σ : Gal(PadicAlgCl l/K)) w, ACris.galCris σ (r.w w) = r.w w
end CrystallineSemistableComparison.Pb


