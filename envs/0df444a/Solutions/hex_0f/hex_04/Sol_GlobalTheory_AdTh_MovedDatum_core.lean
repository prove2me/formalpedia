-- Prove2me | solution 1 for GlobalTheory.AdTh.MovedDatum.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:23:15.205491+00:00
-- url     : https://prove2.me/submissions/63548290-2f93-4cc1-a6bd-1d7c617c1f23

import Mathlib
import Definitions.hex_53.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirstStatement
import Definitions.hex_61.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevelStatement
import Definitions.hex_6b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointSmulIntegralOfFourierCoeffNeZeroStatement
import Definitions.hex_9b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubIdempotentSmulMemLatticeStatement
import Definitions.hex_8e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentSumConjSumOrthogonalDvdStatement
import Definitions.hex_94.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicMatrixMemLatticeOfColumnsStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignSecond
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_AdTh_MovedDatum_two_mul_half
import Theorems.hex_ba.hex_9a.Thm_GlobalTheory_AdTh_MovedDatum_symplOH_two
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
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
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.MovedDatum
variable {D : D7}
namespace GlobalTheory.AdTh.MovedDatum
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (L₁ L' : AddSubgroup (WO V W))
    (hI : ∀ w : AE D, finPart D w ∈ intAE D → ∀ x ∈ L₁, w • x ∈ L₁)
    (hψ : ∀ x ∈ L', ∀ y ∈ L', ψ (symplO V W x y) = 1)
    (e : AE D) (hee : e * e = e) (hec : e * cA D e = 0)
    (he : ∀ x ∈ L₁, e • x ∈ L') (hce : ∀ x ∈ L₁, cA D e • x ∈ L')
    (N k₀ M : ℕ) (hN : ∀ x ∈ L₁, N • x ∈ L') (hk : ∀ x ∈ L₁, k₀ • x ∈ L') (hkM : Nat.Coprime k₀ M) (hM : Odd M)
    (hMN : M ∣ N) (h2 : finPart D (e * incA D (2⁻¹ : D.host.E)) ∈ intAE D)
    (u X : WO V W) (h1 : u - X ∈ L₁) (hoff : (1 - e) • X ∈ L₁) (hMX : M • X ∈ L₁)
    (j : ℕ) (w : WO V W) (hw : w ∈ L₁) (hj : M ^ j • u = (2 * N) • w)
    (s : D.host.E) (hs : s ≠ 0) (hs' : finPart D (cA D e * incA D s⁻¹) ∈ intAE D) (w' : WO V W) (hw' : w' ∈ L₁)
    (hsu : incA D s • u = (2 * N) • w') :
    ∃ c ∈ L', u = e • X + 2 • c ∧ ψ (symplOH V W (e • X) (2 • c)) = 1 := by
  have ht := two_mul_half (D := D)
  generalize incA D (2⁻¹ : D.host.E) = t at ht h2
  have hd : u - e • X ∈ L₁ := by
    have : u - e • X = (u - X) + (1 - e) • X := by rw [sub_smul, one_smul]; abel
    rw [this]; exact add_mem h1 hoff
  have htwo : ∀ y : WO V W, 2 • t • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul (AE D), smul_smul, Nat.cast_ofNat, ht, one_smul]
  have htwo' : ∀ y : WO V W, t • (2 * N) • y = N • y := fun y => by
    rw [mul_nsmul', smul_comm t 2, htwo]
  refine ⟨t • (u - e • X), ?_, by rw [htwo]; abel, ?_⟩
  · have a1 : (2 * k₀) • t • (u - e • X) ∈ L' := by
      rw [mul_nsmul, htwo]; exact hk _ hd
    have a2 : M ^ j • t • (u - e • X) ∈ L' := by
      have b1 : M ^ j • X ∈ L₁ := by
        have : M ^ j • X = (2 * N) • w - M ^ j • (u - X) := by rw [← hj, smul_sub]; abel
        rw [this]; exact sub_mem (nsmul_mem hw _) (nsmul_mem h1 _)
      have : M ^ j • t • (u - e • X) = N • w - e • (e * t) • M ^ j • X := by
        rw [← htwo', ← hj, smul_smul e, ← mul_assoc, hee, smul_comm (M ^ j) t, smul_sub, smul_sub, smul_comm (M ^ j) e,
          smul_smul t e, mul_comm t e]
      rw [this]
      exact sub_mem (hN _ hw) (he _ (hI _ h2 _ b1))
    have hc : IsCoprime ((2 * k₀ : ℕ) : ℤ) ((M ^ j : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Coprime.mul_left (Nat.coprime_two_left.2 hM) hkM).pow_right j)
    obtain ⟨a, b, hab⟩ := hc
    have := add_mem (zsmul_mem a1 a) (zsmul_mem a2 b)
    rwa [← natCast_zsmul, ← natCast_zsmul _ (M ^ j), smul_smul a, smul_smul b, ← add_smul, hab, one_smul] at this
  · obtain ⟨n, rfl⟩ := hMN
    have hcc : cA D e * cA D e = cA D e := by rw [← RingHom.map_mul, hee]
    have hss : incA D s⁻¹ * incA D s = 1 := by rw [← RingHom.map_mul, inv_mul_cancel₀ hs, RingHom.map_one]
    have hu : t • u = incA D s⁻¹ • (M * n) • w' := by
      rw [← htwo', ← hsu, smul_comm _ t, smul_smul _ (incA D s), hss, one_smul]
    have key : cA D e • t • (u - e • X) = (M : AE D) • n • cA D e • (cA D e * incA D s⁻¹) • w' := by
      rw [smul_sub, smul_sub, smul_comm t e, smul_smul _ e, mul_comm _ e, hec, zero_smul, sub_zero, hu,
        smul_smul (cA D e) (cA D e * _), ← mul_assoc, hcc, Nat.cast_smul_eq_nsmul, ← mul_nsmul', smul_smul,
        smul_comm (M * n)]
    have e1 : symplO V W (e • X) (t • (u - e • X)) =
        symplO V W (e • M • X) (n • cA D e • (cA D e * incA D s⁻¹) • w') := by
      have hM' : cA D (M : AE D) = M := map_natCast _ _
      have q1 := GlobalTheory.PlaceModel.symplO_smul V W e (e • X) (t • (u - e • X))
      have q2 := GlobalTheory.PlaceModel.symplO_smul V W (M : AE D) (e • X) (n • cA D e • (cA D e * incA D s⁻¹) • w')
      rw [smul_smul e e, hee, key] at q1
      rw [hM', Nat.cast_smul_eq_nsmul, smul_comm M e] at q2
      exact q1.trans q2.symm
    rw [symplOH_two, e1]
    exact hψ _ (he _ hMX) _ (nsmul_mem (hce _ (hI _ hs' _ hw')) _)
end GlobalTheory.AdTh.MovedDatum
