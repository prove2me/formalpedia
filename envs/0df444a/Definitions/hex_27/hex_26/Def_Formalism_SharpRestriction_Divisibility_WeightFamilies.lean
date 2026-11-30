-- Prove2me | Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
-- name    : Formalism_SharpRestriction_Divisibility_WeightFamilies
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:13:28.819053+00:00
-- url     : https://prove2.me/theorems/2726d3ef-43d1-4637-8675-329782395066
-- title:
--   Weight Families
-- statement:
--   Definitions and structural lemmas for Weight Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/WeightFamilies.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8c.hex_53.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_conj_iff
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.WeightFamilies
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped ComplexOrder
def rho (D : D7) (j : ℕ) : ℕ := (D.R.sigW j).2
def dP (D : D7) (j : ℕ) : ℕ := 2 * D.R.f * rho D j
def RRv (D : D7) (CR : ℝ) : ℝ := D.host.rdE ^ CR
def PPv (D : D7) (L : SizeData₂ D) (C A : ℝ) : ℝ := C * zBase L ^ A
def PP0v (D : D7) (L : SizeData₂ D) (C A : ℝ) : ℝ :=
  C * ((D.R.f : ℝ) * (D.R.r : ℝ) + L.sc.L + logdE D + |L.logOm|) ^ A
structure Wt (D : D7) (j : ℕ) where
  aP : D.what₂.Tau → Fin (D.R.sigW j).1 → ℕ
  aM : D.what₂.Tau → Fin (D.R.sigW j).2 → ℕ
  aPlus_antitone : ∀ τ, Antitone (aP τ)
  aM_anti : ∀ τ, Antitone (aM τ)
  n : ℕ
  n_even : Even n
def Wt.size {D : D7} {j : ℕ} (ka : Wt D j) : ℝ :=
  (∑ τ, ((∑ i, (ka.aP τ i : ℝ)) + ∑ i, (ka.aM τ i : ℝ))) +
    (D.R.f : ℝ) * ((max (D.R.sigW j).2 1 : ℕ) : ℝ) * (D.R.r : ℝ) * (ka.n : ℝ) + 1
def dimY (D : D7) (j : ℕ) : ℕ :=
  D.R.f * ((D.R.sigW j).1 * (D.R.sigW j).2 + (D.R.sigW j).1 * ((D.R.sigW j).1 - 1) / 2 +
    (D.R.sigW j).2 * ((D.R.sigW j).2 - 1) / 2)
def Wt.LastPos {D : D7} {j : ℕ} (ka : Wt D j) : Prop :=
  ∀ τ (i : Fin (D.R.sigW j).1), i.1 + 1 = (D.R.sigW j).1 → 1 ≤ ka.aP τ i
section Cusp
variable (D : D7) {n : ℕ}
def ev (l x : Fin n → D.host.E) : D.host.E := ∑ i, l i * x i
def dualO (X : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) : Set (Fin n → D.host.E) :=
  {l | ∀ x ∈ X, ev D l x ∈ Set.range (algebraMap (𝓞 D.host.E) D.host.E)}
def dualZ (X : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) : Set (Fin n → D.host.E) :=
  {l | ∀ x ∈ X, Algebra.trace ℚ D.host.E (ev D l x) ∈ Set.range (Int.cast : ℤ → ℚ)}
def hform (A : Matrix (Fin n) (Fin n) D.host.E) (l m : Fin n → D.host.E) : D.host.E :=
  ∑ i, ∑ k, l i * A i k * D.host.conj (m k)
def IsHerm (A : Matrix (Fin n) (Fin n) D.host.E) : Prop :=
  ∀ i k, A k i = D.host.conj (A i k)
def PosDefE (A : Matrix (Fin n) (Fin n) D.host.E) : Prop :=
  ∀ l : Fin n → D.host.E, l ≠ 0 → ∀ σ : D.host.E →+* ℂ, 0 < (σ (hform D A l l)).re
def IntOn (X : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (A : Matrix (Fin n) (Fin n) D.host.E)
    (c : D.host.E) : Prop :=
  ∀ l ∈ dualO D X, ∀ m ∈ dualO D X,
    c * hform D A l m ∈ Set.range (algebraMap (𝓞 D.host.E) D.host.E)
def ExpoSet (X : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) : Set (Matrix (Fin n) (Fin n) D.host.E) :=
  {A | IsHerm D A ∧ PosDefE D A ∧ IntOn D X A (((D.host.g 0 * D.host.g 1 : ℕ) : D.host.E))}
abbrev BForm (D : D7) (n : ℕ) : Type := D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ
def embV (τ : D.what₂.Tau) (x : Fin n → D.host.E) : Fin n → ℂ := fun i => DV.tauEmb D τ (x i)
def Qv (b : BForm D n) (x : Fin n → D.host.E) : ℝ :=
  ∑ τ, (star (embV D τ x) ⬝ᵥ (b τ).mulVec (embV D τ x)).re
def PsdRat (b : BForm D n) : Prop :=
  (∀ τ, (b τ).PosSemidef) ∧ ∃ U : Submodule D.host.E (Fin n → D.host.E), ∀ τ,
    LinearMap.ker (Matrix.toLin' (b τ)) = Submodule.span ℂ (embV D τ '' (U : Set (Fin n → D.host.E)))
def pairB (A : Matrix (Fin n) (Fin n) D.host.E) (b : BForm D n) : ℝ :=
  ∑ τ, (Matrix.trace (b τ * A.map (DV.tauEmb D τ))).re
theorem emb_conj (σ : D.host.E →+* ℂ) (z : D.host.E) : σ (D.host.conj z) = star (σ z) := by
  have hg : D.host.gal D.host.conj = D.R.cc := by
    first
    | exact MulEquiv.apply_symm_apply _ _
    | simp [Formalism.HC.HostRaw.conj]
  exact (D.host.der.conj_iff σ D.host.conj).mpr hg z
theorem embV_add (τ : D.what₂.Tau) (x y : Fin n → D.host.E) :
    embV D τ (x + y) = embV D τ x + embV D τ y := by
  funext i
  simp [embV]
theorem embV_smul (τ : D.what₂.Tau) (c : D.host.E) (x : Fin n → D.host.E) :
    embV D τ (c • x) = DV.tauEmb D τ c • embV D τ x := by
  funext i
  simp [embV]
def Bv (b : BForm D n) (x y : Fin n → D.host.E) : ℝ :=
  ∑ τ, (star (embV D τ x) ⬝ᵥ (b τ).mulVec (embV D τ y) +
    star (embV D τ y) ⬝ᵥ (b τ).mulVec (embV D τ x)).re
theorem Bv_comm (b : BForm D n) (x y : Fin n → D.host.E) : Bv D b x y = Bv D b y x := by
  unfold Bv
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [add_comm]
theorem Bv_add_left (b : BForm D n) (x x' y : Fin n → D.host.E) :
    Bv D b (x + x') y = Bv D b x y + Bv D b x' y := by
  unfold Bv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp [embV_add, Matrix.mulVec_add, Complex.add_re]
  try ring
theorem Bv_bal (b : BForm D n) (c : D.host.E) (x y : Fin n → D.host.E) :
    Bv D b (c • x) y = Bv D b x (D.host.conj c • y) := by
  unfold Bv
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [embV_smul, embV_smul, emb_conj]
  simp [Matrix.mulVec_smul]
  try ring
def symB (X : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (b : BForm D n) :
    ModuliIntegralCharts.SymB (fun x : D.host.E => D.host.conj x) X :=
  ⟨LinearMap.mk₂ ℤ (fun x y : X => Bv D b x y)
      (fun x x' y => Bv_add_left D b x x' y)
      (fun c x y => map_zsmul (AddMonoidHom.mk' (fun x : X => Bv D b x y)
        (fun x x' => Bv_add_left D b x x' y)) c x)
      (fun x y y' => by
        simp only [Bv_comm D b (x : Fin n → D.host.E)]; exact Bv_add_left D b y y' x)
      (fun c x y => map_zsmul (AddMonoidHom.mk' (fun y : X => Bv D b x y)
        (fun y y' => by
          simp only [Bv_comm D b (x : Fin n → D.host.E)]; exact Bv_add_left D b y y' x)) c y),
    fun x y => Bv_comm D b x y,
    fun c c' h x y => by
      change Bv D b ((c • x : X) : Fin n → D.host.E) y = Bv D b x ((c' • y : X) : Fin n → D.host.E)
      have h1 : ((c • x : X) : Fin n → D.host.E) = (c : D.host.E) • (x : Fin n → D.host.E) := rfl
      have h2 : ((c' • y : X) : Fin n → D.host.E) = (c' : D.host.E) • (y : Fin n → D.host.E) := rfl
      rw [h1, h2, h, Bv_bal]⟩
def phiC (X : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (b : BForm D n) : ℝ :=
  ModuliIntegralCharts.phiC (fun x : D.host.E => D.host.conj x) (symB D X b)
def trF (z : D.host.E) : ℝ := ∑ τ, (DV.tauEmb D τ z).re
def c1 (CR T c : ℝ) (j : ℕ) : ℝ :=
  RRv D CR * T * c * (dP D j : ℝ) ^ 2 * (rho D j : ℝ) / 2
end Cusp
section Half
variable {E : Type} [Field E] [NumberField E] {cj : E → E} {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
end Half
structure Prov (D : D7) where

  KO : Type
  [fKO : Field KO]
  [nfKO : NumberField KO]

  eO : 𝓞 KO ≃+* D.what₂.O

  Cusp : (j : ℕ) → Wt D j → Type
  [acgC : ∀ j ka, AddCommGroup (Cusp j ka)]
  [modC : ∀ j ka, Module KO (Cusp j ka)]
  [fdC : ∀ j ka, FiniteDimensional KO (Cusp j ka)]
  [modOC : ∀ j ka, Module (𝓞 KO) (Cusp j ka)]
  [towC : ∀ j ka, IsScalarTower (𝓞 KO) KO (Cusp j ka)]

  Mlat : ∀ j ka, Submodule (𝓞 KO) (Cusp j ka)

  supN : ∀ j ka, (KO →+* ℂ) → Cusp j ka → ℝ
  supN_nonneg : ∀ j ka σ F, 0 ≤ supN j ka σ F
  supN_eq_zero : ∀ j ka σ F, supN j ka σ F = 0 ↔ F = 0
  supN_smul : ∀ j ka σ (a : KO) F, supN j ka σ (a • F) = ‖σ a‖ * supN j ka σ F
  supN_add : ∀ j ka σ F G, supN j ka σ (F + G) ≤ supN j ka σ F + supN j ka σ G

  l2NormAlt : ∀ j ka, (KO →+* ℂ) → Cusp j ka → ℝ
  l2Norm_nonneg_bis : ∀ j ka σ F, 0 ≤ l2NormAlt j ka σ F
  l2Norm_eq_zero_iff : ∀ j ka σ F, l2NormAlt j ka σ F = 0 ↔ F = 0
  l2Norm_smul_alt : ∀ j ka σ (a : KO) F, l2NormAlt j ka σ (a • F) = ‖σ a‖ * l2NormAlt j ka σ F
  l2Norm_add_le' : ∀ j ka σ F G, l2NormAlt j ka σ (F + G) ≤ l2NormAlt j ka σ F + l2NormAlt j ka σ G
  l2Norm_le_supNorm_alt : ∀ j ka σ F, l2NormAlt j ka σ F ≤ supN j ka σ F

  Cu : ℕ → Type

  Xc : ∀ j, Cu j → Submodule (𝓞 D.host.E) (Fin (rho D j) → D.host.E)
  Xc_lat : ∀ j c, Submodule.IsLattice D.host.E (Xc j c)

  FJt : ∀ j (c : Cu j), ExpoSet D (Xc j c) → Wt D j → Type
  [acgF : ∀ j c χ ka, AddCommGroup (FJt j c χ ka)]
  [modF : ∀ j c χ ka, Module KO (FJt j c χ ka)]

  sg : ∀ j (c : Cu j) (χ : ExpoSet D (Xc j c)) (ka : Wt D j), Cusp j ka →ₗ[KO] FJt j c χ ka
attribute [instance] Prov.fKO Prov.nfKO Prov.acgC Prov.modC Prov.fdC Prov.modOC Prov.towC
  Prov.acgF Prov.modF
section Derived
variable {D : D7} (X : Prov D)
def Killed (CR T c : ℝ) {j : ℕ} (cu : X.Cu j) (χ : ExpoSet D (X.Xc j cu)) : Prop :=
  ∃ xi ∈ dualZ D (X.Xc j cu), xi ≠ 0 ∧ trF D (hform D χ.1 xi xi) ≤ c1 D CR T c j
def MggK (CR T c : ℝ) (j : ℕ) (ka : Wt D j) : Submodule X.KO (X.Cusp j ka) :=
  ⨅ (cu : X.Cu j) (χ : ExpoSet D (X.Xc j cu)) (_ : Killed X CR T c cu χ), LinearMap.ker (X.sg j cu χ ka)
def MggIn (CR T c : ℝ) (j : ℕ) (ka : Wt D j) : Submodule (𝓞 X.KO) (X.Mlat j ka) :=
  ((MggK X CR T c j ka).restrictScalars (𝓞 X.KO)).comap (X.Mlat j ka).subtype
abbrev Qm (CR T c : ℝ) (j : ℕ) (ka : Wt D j) : Type :=
  X.Mlat j ka ⧸ MggIn X CR T c j ka
def rhoP (CR T c : ℝ) (j : ℕ) (ka : Wt D j) : ℕ :=
  Module.finrank (𝓞 X.KO) (Qm X CR T c j ka)
def meanLogSup {j : ℕ} {ka : Wt D j} (F : X.Cusp j ka) : ℝ :=
  (∑ σ : X.KO →+* ℂ, Real.log (X.supN j ka σ F)) / (Fintype.card (X.KO →+* ℂ) : ℝ)
def degO : ℝ := (Module.finrank ℚ X.KO : ℝ)
def rdO : ℝ := |((discr X.KO : ℤ) : ℝ)| ^ (1 / degO X)
def lnN (la : HeightOneSpectrum (𝓞 X.KO)) : ℝ := Real.log (Ideal.absNorm la.asIdeal : ℝ)
def lenAt (la : HeightOneSpectrum (𝓞 X.KO)) (N : Type) [AddCommGroup N] [Module (𝓞 X.KO) N] : ℕ∞ :=
  Module.length (Localization.AtPrime la.asIdeal) (LocalizedModule la.asIdeal.primeCompl N)
def Obound (L : SizeData₂ D) (C A : ℝ) : Prop :=
  Real.log (degO X) ≤ PPv D L C A ∧ Real.log (rdO X) ≤ PPv D L C A
end Derived
section Statements
variable {D : D7}
def adm1 (X : Prov D) : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ ka : Wt D j, Submodule.IsLattice X.KO (X.Mlat j ka)
def adm2 (L : SizeData₂ D) (X : Prov D) (CG AG : ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ (ka : Wt D j) (F : X.Cusp j ka) (σ : X.KO →+* ℂ),
    X.supN j ka σ F ^ 2 ≤
      Real.exp (PPv D L CG AG * (1 + Real.log ka.size)) * X.l2NormAlt j ka σ F ^ 2
def adm3 (X : Prov D) : Prop :=
  ∀ j, 1 ≤ j → j < D.R.m → ∀ (ka : Wt D j) (F : X.Cusp j ka),
    (∀ (cu : X.Cu j) (χ : ExpoSet D (X.Xc j cu)), X.sg j cu χ ka F = 0) → F = 0
def TransferenceTheoremCond : Prop := Formalism.HadamardInequality.Transference
def ChowlaSelbergPeriod (L : SizeData₂ D) : Prop := D.gx.OmValue D.host.v L.logDerivativeAtOne
def admitted (L : SizeData₂ D) (X : Prov D) (CG AG : ℝ) : Prop :=
  adm1 X ∧ adm2 L X CG AG ∧ adm3 X ∧ TransferenceTheoremCond ∧ ChowlaSelbergPeriod L
def Conclusion1 (L : SizeData₂ D) (X : Prov D) (C A : ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ (ka : Wt D j) (F : X.Cusp j ka), F ∈ X.Mlat j ka → F ≠ 0 →
    -(PP0v D L C A * ka.size) ≤ meanLogSup X F
def Conclusion2 (X : Prov D) (CR : ℝ) : Prop :=
  0 ≤ CR → ∀ j, 1 ≤ j → j < D.R.m → (dP D j : ℝ) ^ 2 ≤ RRv D CR →
    ∀ (ka : Wt D j) (T c : ℝ), 0 < T → 0 < c → T * c ≤ 1 →
    ∀ F ∈ X.Mlat j ka, F ∈ MggK X CR T c j ka →
    ∀ (cu : X.Cu j) (χ : ExpoSet D (X.Xc j cu)), X.sg j cu χ ka F ≠ 0 →
    ∀ b : BForm D (rho D j), PsdRat D b → b ≠ 0 →
      T * c * phiC D (X.Xc j cu) b < pairB D χ.1 b
def PointsLemma (L : SizeData₂ D) (X : Prov D) (CR Ck Ch Ah Cc Ac : ℝ) : Prop :=
  0 ≤ CR → Obound X L Ch Ah →
  ∀ j, 1 ≤ j → j < D.R.m → ∀ ka : Wt D j, ka.n = D.R.nV → ka.LastPos →
    ka.size ≤ Ck * (D.R.k : ℝ) * (D.R.f : ℝ) * L.sc.b →
  ∀ T c : ℝ, 0 < T → 0 < c → T * c ≤ 1 →
  ∃ be : HeightOneSpectrum (𝓞 X.KO) →₀ ℝ, (∀ la, 0 ≤ be la) ∧
    (be.sum fun la v => v * lnN X la) / degO X ≤ PPv D L Cc Ac * ka.size ∧
  ∀ th : Fin (rhoP X CR T c j ka) → X.Mlat j ka,
    Submodule.span X.KO (Set.range fun i => ((th i : X.Mlat j ka) : X.Cusp j ka)) ⊔
      MggK X CR T c j ka = ⊤ →
    (∀ i, meanLogSup X ((th i : X.Mlat j ka) : X.Cusp j ka) ≤ PPv D L Ch Ah * ka.size) →
  ∃ nn : HeightOneSpectrum (𝓞 X.KO) →₀ ℝ,
    (∀ la, ∃ ℓ : ℕ,
      lenAt X la (Qm X CR T c j ka ⧸ Submodule.span (𝓞 X.KO)
        (Set.range fun i => (Submodule.Quotient.mk (th i) : Qm X CR T c j ka))) = ℓ ∧
      (ℓ : ℝ) ≤ nn la + (rhoP X CR T c j ka : ℝ) * be la) ∧
    (nn.sum fun la v => v * lnN X la) / degO X ≤
      (rhoP X CR T c j ka : ℝ) * PPv D L Cc Ac * ka.size
def Stmt (L : SizeData₂ D) (X : Prov D) (CG AG C A CR Ck Ch Ah Cc Ac : ℝ) : Prop :=
  admitted L X CG AG → Conclusion1 L X C A ∧ Conclusion2 X CR ∧ PointsLemma L X CR Ck Ch Ah Cc Ac
def TransferenceBound (X : Prov D) (CR : ℝ) : Prop := TransferenceTheoremCond → Conclusion2 X CR
end Statements
def Between {D : D7} (X : Prov D) : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ ka : Wt D j, ∃ N₁ N₂ : Submodule (𝓞 X.KO) (X.Cusp j ka),
    Submodule.IsLattice X.KO N₁ ∧ Submodule.IsLattice X.KO N₂ ∧ N₁ ≤ X.Mlat j ka ∧ X.Mlat j ka ≤ N₂
abbrev ProvF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Type 1 :=
  ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), Prov (Fm.D x i)
section Family
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm)
def familyUnitInput : Prop := ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), adm1 (XF x hx i)
def FamilySecondHypothesis : Prop :=
  ∃ CG AG x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, adm2 (Fm.L x i) (XF x hx i) CG AG
def FamilyAdmittedLemmaThree : Prop := ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), adm3 (XF x hx i)
def ChowlaSelbergFamily : Prop := ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, ChowlaSelbergPeriod (Fm.L x i)
def AdmF : Prop := familyUnitInput Fm XF ∧ FamilySecondHypothesis Fm XF ∧ FamilyAdmittedLemmaThree Fm XF ∧ TransferenceTheoremCond ∧ ChowlaSelbergFamily Fm
def Conclusion1Family : Prop :=
  ∃ C A x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, Conclusion1 (Fm.L x i) (XF x hx i) C A
def Conclusion2Family (CR : ℝ) : Prop := ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Conclusion2 (XF x hx i) CR
def Conclusion3Family (CR Ck : ℝ) : Prop :=
  ∀ Ch Ah : ℝ, ∃ Cc Ac x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
    PointsLemma (Fm.L x i) (XF x hx i) CR Ck Ch Ah Cc Ac
def KudlaFamilyStatement (CR Ck : ℝ) : Prop := AdmF Fm XF → Conclusion1Family Fm XF ∧ Conclusion2Family Fm XF CR ∧ Conclusion3Family Fm XF CR Ck
def TransferenceBoundFamily (CR : ℝ) : Prop := TransferenceTheoremCond → Conclusion2Family Fm XF CR
end Family
abbrev ObjClass : Type 1 := ∀ {D : D7} (_ : SizeData₂ D), Prov D → Prop
section FamilyK
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm)
def GrowthBoundFamilyGivenPolynomial (CG AG : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, adm2 (Fm.L x i) (XF x hx i) CG AG
def AdmFK (CG AG : ℝ) : Prop :=
  familyUnitInput Fm XF ∧ GrowthBoundFamilyGivenPolynomial Fm XF CG AG ∧ FamilyAdmittedLemmaThree Fm XF ∧ TransferenceTheoremCond ∧ ChowlaSelbergFamily Fm
def MeanLogSupLowerBoundFamilyGivenPolynomial (C A : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, Conclusion1 (Fm.L x i) (XF x hx i) C A
def QBoundFamilyGivenPolynomials (CR Ck Ch Ah Cc Ac : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, PointsLemma (Fm.L x i) (XF x hx i) CR Ck Ch Ah Cc Ac
end FamilyK
def PolynomialFamilyAtObjects (CG AG C A CR Ck Ch Ah Cc Ac : ℝ) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (XF : ProvF Fm) : Prop :=
  AdmFK Fm XF CG AG → MeanLogSupLowerBoundFamilyGivenPolynomial Fm XF C A ∧ Conclusion2Family Fm XF CR ∧ QBoundFamilyGivenPolynomials Fm XF CR Ck Ch Ah Cc Ac
def PacketAlongFamilyInClass (𝒪 : ObjClass) (CG AG C A CR Ck Ch Ah Cc Ac : ℝ) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (_CH : ℝ) : Prop :=
  ∀ XF : ProvF Fm, (∀ x hx i, 𝒪 (Fm.L x i) (XF x hx i)) → AdmFK Fm XF CG AG →
    MeanLogSupLowerBoundFamilyGivenPolynomial Fm XF C A ∧ Conclusion2Family Fm XF CR ∧ QBoundFamilyGivenPolynomials Fm XF CR Ck Ch Ah Cc Ac
def LambdaBoundFamilyOnly (𝒪 : ObjClass) (CG AG C A : ℝ) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (_CH : ℝ) : Prop :=
  ∀ XF : ProvF Fm, (∀ x hx i, 𝒪 (Fm.L x i) (XF x hx i)) → AdmFK Fm XF CG AG → MeanLogSupLowerBoundFamilyGivenPolynomial Fm XF C A
structure Sel where
  C : ℝ → ℝ → ℝ
  A : ℝ → ℝ → ℝ
  Cc : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  Ac : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
def ClosedAbsoluteShare (𝒪 : ObjClass) (𝒞 : Formalism.MainNotions.FamClass) : Prop :=
  ∃ s : Sel, Formalism.MainNotions.Closed 𝒞 (fun Fm CH => ∀ CG AG CR Ck Ch Ah : ℝ,
    PacketAlongFamilyInClass 𝒪 CG AG (s.C CG AG) (s.A CG AG) CR Ck Ch Ah (s.Cc CG AG CR Ck Ch Ah) (s.Ac CG AG CR Ck Ch Ah) Fm CH)
end Formalism.MainNotions.WeightFamilies
end


