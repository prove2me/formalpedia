-- Prove2me | solution 1 for GlobalTheory.FewZeros.card_lt_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:56.420939+00:00
-- url     : https://prove2.me/submissions/883994ff-49cf-45e7-b23d-5706b4003ca8

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionZerosTwistLe
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Theorems.hex_9f.hex_3b.Thm_GlobalTheory_FewZeros_card_mono
import Theorems.hex_f3.hex_f1.Thm_GlobalTheory_FewZeros_sec_eq_zero_of_dim_zero
import Theorems.hex_34.hex_96.Thm_GlobalTheory_FewZeros_exists_sec_prod
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_card_torsion_zeros_twist_le
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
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
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FewZeros
namespace GlobalTheory.FewZeros
theorem _root_.solution (h : Out.Laws) (h₂ : Out.Laws2) {K : Type} [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K))
    (θ : P.L.Sec) (hθ : ∃ x, x ∈ Out.nonzeroLocus θ) {N n g m : ℕ} (hg : P.g ≤ g) (hN : 4 ≤ N) (hn : (n : K) ≠ 0)
    (hb : m * (N ^ g * g.factorial) < n ^ 2) (c : Out.baseOver (Sp K) ⟶ P.A) :
    m * Nat.card {b : Out.baseOver (Sp K) ⟶ P.A // b ^ n = 1 ∧ ¬ ⊤ ≤ (c * b).left ⁻¹ᵁ Out.nonzeroLocus θ} <
      Nat.card {b : Out.baseOver (Sp K) ⟶ P.A // b ^ n = 1} := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun e => hn (by rw [e, Nat.cast_zero])
  have hcard : Nat.card {b : Out.baseOver (Sp K) ⟶ P.A // b ^ n = 1} = n ^ (2 * P.g) :=
    (h.mulN (Sp K) P n hn1).2.2.2.2 K (𝟙 _) hn
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s : LB.Sec (Out.twistLB P.A P.L ((M + 1) * 1) c), ∀ y, y ∈ Out.nonzeroLocus s ↔
      ∀ i : Option (Fin M), (i.elim (Out.translPt P.A c).left fun _ => (snd (Out.baseOver (Sp K)) P.A).left) y ∈
        Out.nonzeroLocus θ :=
    exists_sec_prod P.isLB θ _ fun U _ f => by
      simp [Fintype.prod_option, Fin.prod_univ_two, _root_.mul_comm]
  have hint := polAV_isIntegral_of_isAlgClosed K P
  have i₁ : IsIso (snd (Out.baseOver (Sp K)) P.A).left :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 (Sp K)) P.A.hom))
  have hsurj : Function.Surjective (Out.translPt P.A c).left := fun x => by
    let b : P.A ⟶ Out.baseOver (Sp K) := Over.homMk P.A.hom (Category.comp_id _)
    have e : lift b ((b ≫ c)⁻¹ * 𝟙 P.A) ≫ Out.translPt P.A c = 𝟙 P.A := by
      rw [Out.translPt, comp_lift_assoc, lift_fst_assoc, lift_snd, ← Hom.mul_def, mul_inv_cancel_left]
    exact ⟨(lift b ((b ≫ c)⁻¹ * 𝟙 P.A)).left x, congrArg (fun q : P.A ⟶ P.A => q.left x) e⟩
  have hs0 : ∃ j, s.f j ≠ 0 := by
    obtain ⟨x, hx⟩ := hθ
    have : IrreducibleSpace (Out.baseOver (Sp K) ⊗ P.A).left :=
      (snd (Out.baseOver (Sp K)) P.A).left.homeomorph.symm.surjective.irreducibleSpace
        (snd (Out.baseOver (Sp K)) P.A).left.homeomorph.symm.continuous
    obtain ⟨y₁, rfl⟩ := hsurj x
    obtain ⟨y₂, hy₂⟩ := (snd (Out.baseOver (Sp K)) P.A).left.homeomorph.surjective ((Out.translPt P.A c).left y₁)
    obtain ⟨y, hy, hy'⟩ := nonempty_preirreducible_inter
      ((Out.translPt P.A c).left ⁻¹ᵁ Out.nonzeroLocus θ).isOpen
      ((snd (Out.baseOver (Sp K)) P.A).left ⁻¹ᵁ Out.nonzeroLocus θ).isOpen ⟨y₁, hx⟩
      ⟨y₂, show (snd (Out.baseOver (Sp K)) P.A).left.homeomorph y₂ ∈ Out.nonzeroLocus θ from hy₂ ▸ hx⟩
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 ((hs y).2 fun i => by
      cases i
      exacts [hy, hy'])
    exact ⟨j, fun e => by rw [e, Scheme.basicOpen_zero] at hj; exact hj⟩
  have hz : ∀ b : Out.baseOver (Sp K) ⟶ P.A, ¬ ⊤ ≤ (c * b).left ⁻¹ᵁ Out.nonzeroLocus θ →
      ¬ ⊤ ≤ (Out.ptSecT P.A b).left ⁻¹ᵁ Out.nonzeroLocus s := fun b hb hh => hb fun z _ => by
    have e : Out.ptSecT P.A b ≫ Out.translPt P.A c = c * b := by
      rw [Out.ptSecT, Out.translPt, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.id_comp, Hom.mul_def]
    rw [← e]
    exact (hs _).1 (hh (Set.mem_univ z)) none
  rcases Nat.eq_zero_or_pos P.g with h0 | h0
  · rw [h0] at hcard
    have hsub := (Nat.card_eq_one_iff_unique.1 hcard).1
    have : IsEmpty {b : Out.baseOver (Sp K) ⟶ P.A // b ^ n = 1 ∧ ¬ ⊤ ≤ (c * b).left ⁻¹ᵁ Out.nonzeroLocus θ} := by
      refine ⟨fun ⟨b, hb₁, hb₂⟩ => ?_⟩
      obtain rfl : b = 1 := congrArg Subtype.val (hsub.elim ⟨b, hb₁⟩ ⟨1, one_pow _⟩)
      obtain ⟨j, hj⟩ := hs0
      exact hj (sec_eq_zero_of_dim_zero P h0 s (hz 1 hb₂) j)
    rw [Nat.card_of_isEmpty, hcard]
    simp
  have h₄ := card_torsion_zeros_twist_le h h₂ K P (M + 1) 1 n c h0 hN le_rfl hn s hs0
  have f₁ : Finite {b : Out.baseOver (Sp K) ⟶ P.A // b ^ n = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have h₅ : Nat.card {b : Out.baseOver (Sp K) ⟶ P.A // b ^ n = 1 ∧ ¬ ⊤ ≤ (c * b).left ⁻¹ᵁ Out.nonzeroLocus θ} ≤ _ :=
    (card_mono (card_mono f₁ fun _ h => h.1).1 fun _ h => ⟨h.1, hz _ h.2⟩).2.trans h₄
  have e : n ^ (2 * P.g) = n ^ 2 * n ^ (2 * P.g - 2) := by rw [← pow_add]; congr 1; omega
  have h₇ : (M + 1) ^ P.g * P.g.factorial ≤ (M + 1) ^ g * g.factorial :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hg) (Nat.factorial_le hg)
  rw [hcard, e]
  calc _ ≤ m * ((M + 1) ^ g * g.factorial) * n ^ (2 * P.g - 2) := by
        rw [_root_.mul_assoc]
        exact Nat.mul_le_mul_left _ (h₅.trans (Nat.mul_le_mul_right _ (by rwa [_root_.mul_one])))
    _ < _ := Nat.mul_lt_mul_of_pos_right hb (by positivity)
end GlobalTheory.FewZeros
