-- Prove2me | Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:48:16.127557+00:00
-- url     : https://prove2.me/theorems/ba9b6936-f155-5e40-a977-4624acb4c2b4
-- title:
--   Card Inverse Prime Reps Integral Right Mul Hecke
-- statement:
--   Definitions and structural lemmas for Card Inverse Prime Reps Integral Right Mul Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardInversePrimeRepsIntegralRightMulHecke.lean

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolutionStatement
import Definitions.hex_ea.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotentStatement
import Definitions.hex_96.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCardStatement
import Definitions.hex_9e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletionStatement
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChartStatement
import Definitions.hex_6d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplitStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponentStatement
import Definitions.hex_06.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeElementComponentMemStandardDoubleCosetStatement
import Definitions.hex_e4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankReductionRangeAddCorankStatement
import Definitions.hex_e1.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardCosetsEqSubspacesKernelResidueStatement
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCardMatricesMulEqZeroStatement
import Definitions.hex_b1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSubspacesKerTransposeEqCardRangeStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_c3.hex_15.Thm_GlobalTheory_SW_HaarLevel_intM_iff
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_07.hex_bf.Thm_GlobalTheory_SplitHecke_intM_iff
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitHecke
section Pure
open IsLocalRing
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {p : O}
def tr {n : ℕ} (g : GL (Fin n) K) : GL (Fin n) K :=
  ⟨g.1ᵀ, (g⁻¹).1ᵀ, by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]⟩
theorem tr_mul {n : ℕ} (g h : GL (Fin n) K) : tr (g * h) = tr h * tr g :=
  Units.ext (Matrix.transpose_mul _ _)
theorem tr_inv {n : ℕ} (g : GL (Fin n) K) : (tr g)⁻¹ = tr g⁻¹ := Units.ext rfl
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
theorem gInt_tr {n : ℕ} {g : GL (Fin n) K} : GInt O (tr g) ↔ GInt O g :=
  ⟨fun h => ⟨h.1.transpose, h.2.transpose⟩, fun h => ⟨h.1.transpose, h.2.transpose⟩⟩
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
theorem gInt_inv {n : ℕ} {g : GL (Fin n) K} : GInt O g⁻¹ ↔ GInt O g :=
  ⟨fun h => inv_inv g ▸ h.inv, fun h => h.inv⟩
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
theorem Hk.tr {n j : ℕ} {g : GL (Fin n) K} (h : Hk O p j g) : Hk O p j (tr g) :=
  ⟨h.1.transpose, h.2.1.transpose, by
    obtain ⟨u, hu⟩ := h.2.2
    exact ⟨u, (Matrix.det_transpose _).trans hu⟩⟩
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
theorem Reps.tr {n : ℕ} {ι : Type} {α : GL (Fin n) K} {R : Finset ι} {ρ : ι → GL (Fin n) K} (h : Reps O α⁻¹ R ρ) :
    Reps O (tr α) R fun γ => tr (ρ γ)⁻¹ := by
  refine ⟨fun γ hγ => ?_, fun k₁ k₂ h₁ h₂ => ?_⟩
  · obtain ⟨k₁, k₂, h₁, h₂, h⟩ := h.1 γ hγ
    refine ⟨_, _, gInt_tr.2 h₁.inv, gInt_tr.2 h₂.inv, ?_⟩
    beta_reduce
    rw [h, ← tr_mul, ← tr_mul]
    congr 1
  · have e : ∀ k : GL (Fin n) K, k = SplitHecke.tr (SplitHecke.tr k) := fun k => Units.ext rfl
    refine (existsUnique_congr fun γ => and_congr_right fun _ => ?_).1
      (h.2 _ _ (gInt_tr.2 h₁).inv (gInt_tr.2 h₂).inv)
    conv_rhs => rw [e k₁, e k₂, ← tr_mul, ← tr_mul, tr_inv, ← tr_mul, gInt_tr, ← gInt_inv]
    congr! 1
omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem GInt.det {n : ℕ} {g : GL (Fin n) K} (h : GInt O g) : ∃ u : Oˣ, g.1.det = algebraMap O K u := by
  obtain ⟨A, hA⟩ := intM_iff.1 h.1
  obtain ⟨B, hB⟩ := intM_iff.1 h.2
  have e : ∀ C : Matrix (Fin n) (Fin n) O, (C.map (algebraMap O K)).det = algebraMap O K C.det :=
    fun C => (RingHom.map_det _ C).symm
  have h1 : A.det * B.det = 1 := by
    apply IsFractionRing.injective O K
    rw [map_mul, ← e, ← e, hA, hB, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one,
      map_one]
  exact ⟨Units.mkOfMulEqOne _ _ h1, by rw [← hA, e]; rfl⟩
variable (O) in

def sec (a : ResidueField O) : O := (residue_surjective a).choose
variable (K p) in

def yw {m n : ℕ} (w : Matrix (Fin m) (Fin n) (ResidueField O)) : Matrix (Fin m) (Fin n) K :=
  (algebraMap O K p)⁻¹ • (w.map (sec O)).map (algebraMap O K)
def nKer {k : Type} [Field k] {m n : ℕ} (j : ℕ) (w : Matrix (Fin m) (Fin n) k) : ℕ :=
  Nat.card {W : Submodule k (Fin n → k) // Module.finrank k W + j = n ∧ W ≤ LinearMap.ker w.mulVecLin}
end Pure
section Chart
open IsLocalRing GlobalTheory.SplitScalar GlobalTheory.AdelicLatMove
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}
theorem idem_mul_inv {A : Type} [CommRing A] {a d d' : A} (ha : a * a = a) (h : d * d' = 1) :
    (a * d + (1 - a)) * (a * d' + (1 - a)) = 1 := by
  linear_combination a * a * h + (2 - d - d') * ha
theorem det_mul_det_inv {V : HSp D} (g : GA D V) : (mt V g).det * (mt V g⁻¹).det = 1 := by
  rw [← Matrix.det_mul, ← mt_mul, mul_inv_cancel, mt_one, Matrix.det_one]
def detU (he : e * e = e) (V : HSp D) (g : GA D V) : (AE D)ˣ :=
  ⟨e * (mt V g).det + (1 - e), e * (mt V g⁻¹).det + (1 - e),
    idem_mul_inv he (det_mul_det_inv g), (mul_comm _ _).trans (idem_mul_inv he (det_mul_det_inv g))⟩
variable {S T : HSp D}
def phi (π : AE D →+* Fv D.host.F v) (βS : GL (Fin S.rank) (Fv D.host.F v)) (βT : GL (Fin T.rank) (Fv D.host.F v))
    (c : Fv D.host.F v) (u : WO S T) : Matrix (Fin T.rank) (Fin S.rank) (Fv D.host.F v) :=
  c • ((βT⁻¹).1 * Matrix.map u π * βS.1)
variable {βS : GL (Fin S.rank) (Fv D.host.F v)} {βT : GL (Fin T.rank) (Fv D.host.F v)} {c : Fv D.host.F v}
variable {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
end Chart
end GlobalTheory.SplitHecke
end


