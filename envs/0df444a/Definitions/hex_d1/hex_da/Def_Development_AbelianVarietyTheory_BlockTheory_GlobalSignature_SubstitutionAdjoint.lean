-- Prove2me | Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:31:54.183422+00:00
-- url     : https://prove2.me/theorems/d1dafa20-bed2-5963-88a4-13cbe8e939fe
-- title:
--   Substitution Adjoint
-- statement:
--   Definitions and structural lemmas for Substitution Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/SubstitutionAdjoint.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
def ptTable {R : Type} [CommRing R] {ι : Type} {a b : ℕ} (ap : ι → Matrix (Fin a) (Fin b) R)
    (m : DVar ι a b →₀ ℕ) : R :=
  m.prod fun k e => ap k.1 k.2.2 k.2.1 ^ e
def substAdj {K : Type} [Field K] {ι : Type} {a b : ℕ} (hab : a ≤ b) (ap : ι → Matrix (Fin a) (Fin b) K) :
    Pol K ι a →ₐ[K] Pol K ι b :=
  aeval fun v => ∑ β : Fin b, C (ap v.1 v.2.1 β) * X (v.1, β, Fin.castLE hab v.2.2)
def sharp {K : Type} [Field K] {ι : Type} [Fintype ι] {a : ℕ} (n : ι → ℕ) (P : Pol K ι a) : Pol K ι a :=
  P * ∏ τ, frDet K a τ ^ n τ
def evalFr {K : Type} [Field K] {ι : Type} {a : ℕ} (y : ι → Matrix (Fin a) (Fin a) K) (P : Pol K ι a) : K :=
  eval (fun v : ι × Fin a × Fin a => y v.1 v.2.1 v.2.2) P
def fnOf {K : Type} [Field K] {ι : Type} [Fintype ι] {a : ℕ} (lam : ι → DomWeight a) (P : Pol K ι a)
    (y : ι → GL (Fin a) K) : K :=
  evalFr (fun τ => (y τ : Matrix (Fin a) (Fin a) K)) P *
    ∏ τ, (y τ : Matrix (Fin a) (Fin a) K).det ^ (lam τ).detShift
def WtCompat {ι : Type} {a b : ℕ} (hab : a < b) (lam : ι → DomWeight a) (lam' : ι → DomWeight b)
    (s s' : ι → ℤ) (n : ι → ℕ) : Prop :=
  (∀ τ (i : Fin a), (lam' τ).w (Fin.castLE hab.le i) + s τ = (lam τ).w i + s' τ) ∧
  (∀ τ (j : Fin b), a ≤ (j : ℕ) → (lam' τ).w j = -s τ) ∧
  ∀ τ, (n τ : ℤ) = (lam τ).detShift + s' τ
def InDeg {ι : Type} {a b : ℕ} (lam : ι → DomWeight a) (s' : ι → ℤ) (m : DVar ι a b →₀ ℕ) : Prop :=
  ∀ τ, ((∑ β : Fin b, ∑ α : Fin a, m (τ, β, α) : ℕ) : ℤ) = ∑ i : Fin a, ((lam τ).w i + s' τ)
section Lat
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
def HAt {a : ℕ} (w : HeightOneSpectrum (𝓞 K)) (lam : ι → DomWeight a) (M : ι → Submodule (𝓞 K) (Fin a → K)) :
    Submodule (𝓞 K) (VV K lam) :=
  localization₂ w.asIdeal (nabK lam fun τ => dualFr (M τ))
def detFac {a b : ℕ} (s s' : ι → ℤ) (B : ι → GL (Fin a) K) (BW : ι → GL (Fin b) K) : K :=
  ∏ τ, (B τ : Matrix (Fin a) (Fin a) K).det ^ s' τ * (BW τ : Matrix (Fin b) (Fin b) K).det ^ (-s τ)
def LatWithBasis {a : ℕ} (w : HeightOneSpectrum (𝓞 K)) (M : ι → Submodule (𝓞 K) (Fin a → K))
    (B : ι → GL (Fin a) K) : Prop :=
  ∀ τ, (M τ).FG ∧ IsBasisAt w (M τ) (B τ)
def extLat {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (σ : K →+* L) {a : ℕ}
    (M : Submodule (𝓞 K) (Fin a → K)) : Submodule v.integer (Fin a → L) :=
  Submodule.span v.integer ((fun (x : Fin a → K) (i : Fin a) => σ (x i)) '' (M : Set (Fin a → K)))
def admitted {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (σ : K →+* L) {a b : ℕ}
    (M : ι → Submodule (𝓞 K) (Fin a → K)) (MW : ι → Submodule (𝓞 K) (Fin b → K))
    (ap : ι → Matrix (Fin a) (Fin b) L) : Prop :=
  ∀ τ, ∀ y ∈ extLat v σ (MW τ), ap τ *ᵥ y ∈ extLat v σ (M τ)
def InClosure {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (σ : K →+* L) {a b : ℕ}
    (lam : ι → DomWeight a) (s' : ι → ℤ)
    (M : ι → Submodule (𝓞 K) (Fin a → K)) (MW : ι → Submodule (𝓞 K) (Fin b → K))
    (κ : K) (J : (DVar ι a b →₀ ℕ) → K) : Prop :=
  ∀ ε : K, ε ≠ 0 → ∃ (k : ℕ) (c : Fin k → L) (ap : Fin k → ι → Matrix (Fin a) (Fin b) L),
    (∀ i, v (c i) ≤ 1) ∧ (∀ i, admitted v σ M MW (ap i)) ∧
    ∀ m, InDeg lam s' m → v (σ (J m) - σ κ * ∑ i, c i * ptTable (ap i) m) ≤ v (σ ε)
end Lat
def Substitution : Prop :=
  ∀ (K : Type) [Field K] (ι : Type) [Fintype ι] (a b : ℕ) (hab : a < b)
    (lam : ι → DomWeight a) (lam' : ι → DomWeight b) (s s' : ι → ℤ) (n : ι → ℕ),
    WtCompat hab lam lam' s s' n →
    ∀ (ap : ι → Matrix (Fin a) (Fin b) K) (F : VV K lam),
      ((jetOp lam lam' (ptTable ap) n F : VV K lam') : Pol K ι b) = substAdj hab.le ap (sharp n (F : Pol K ι a)) ∧
      (∀ y : ι → GL (Fin a) K, evalFr (fun τ => (y τ : Matrix (Fin a) (Fin a) K)) (sharp n (F : Pol K ι a)) =
        fnOf lam (F : Pol K ι a) y * ∏ τ, (y τ : Matrix (Fin a) (Fin a) K).det ^ s' τ) ∧
      ∀ y' : ι → GL (Fin b) K,
        fnOf lam' ((jetOp lam lam' (ptTable ap) n F : VV K lam') : Pol K ι b) y' =
          evalFr (fun τ => (ap τ * (y' τ : Matrix (Fin b) (Fin b) K)).submatrix id (Fin.castLE hab.le))
              (sharp n (F : Pol K ι a)) /
            ∏ τ, (y' τ : Matrix (Fin b) (Fin b) K).det ^ s τ
def DetIndex : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (r : ℕ) (B B' : GL (Fin r) K)
    (M' : Submodule (𝓞 K) (Fin r → K)) (i : Fin r) (q : K), q ≠ 0 →
    localization₂ w.asIdeal M' = localization₂ w.asIdeal (Submodule.span (𝓞 K) (Set.range fun j : Fin r => fun α : Fin r =>
      (if j = i then q else 1) * (B : Matrix (Fin r) (Fin r) K) α j)) →
    IsBasisAt w M' B' →
    w.valuation K (B' : Matrix (Fin r) (Fin r) K).det = w.valuation K (q * (B : Matrix (Fin r) (Fin r) K).det)
def PointIntegral : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (ι : Type) [Fintype ι] (a b : ℕ) (hab : a < b)
    (lam : ι → DomWeight a) (lam' : ι → DomWeight b) (s s' : ι → ℤ) (n : ι → ℕ),
    WtCompat hab lam lam' s s' n →
    ∀ (M : ι → Submodule (𝓞 K) (Fin a → K)) (MW : ι → Submodule (𝓞 K) (Fin b → K))
      (B : ι → GL (Fin a) K) (BW : ι → GL (Fin b) K), LatWithBasis w M B → LatWithBasis w MW BW →
    ∀ ap : ι → Matrix (Fin a) (Fin b) K, (∀ τ, ∀ y ∈ MW τ, ap τ *ᵥ y ∈ localization₂ w.asIdeal (M τ)) →
    ∀ F ∈ HAt w lam M, ∃ G ∈ HAt w lam' MW, jetOp lam lam' (ptTable ap) n F = detFac s s' B BW • G
def ClosureIntegral : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (L Γ : Type) [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (σ : K →+* L),
    (∀ x : K, v (σ x) ≤ 1 ↔ w.valuation K x ≤ 1) →
    ∀ (ι : Type) [Fintype ι] (a b : ℕ) (hab : a < b)
      (lam : ι → DomWeight a) (lam' : ι → DomWeight b) (s s' : ι → ℤ) (n : ι → ℕ),
    WtCompat hab lam lam' s s' n →
    ∀ (M : ι → Submodule (𝓞 K) (Fin a → K)) (MW : ι → Submodule (𝓞 K) (Fin b → K))
      (B : ι → GL (Fin a) K) (BW : ι → GL (Fin b) K), LatWithBasis w M B → LatWithBasis w MW BW →
    ∀ (κ : K) (J : (DVar ι a b →₀ ℕ) → K), InClosure v σ lam s' M MW κ J →
    ∀ F ∈ HAt w lam M, ∃ G ∈ HAt w lam' MW, jetOp lam lam' J n F = (κ * detFac s s' B BW) • G
def JetPointStatement : Prop := Substitution ∧ DetIndex ∧ PointIntegral ∧ ClosureIntegral
example : WtCompat (ι := Unit) (a := 1) (b := 2) (by norm_num)
    (fun _ => ⟨fun _ => 3, fun _ _ _ => le_rfl⟩)
    (fun _ => ⟨![4, -1], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩)
    (fun _ => 1) (fun _ => 2) (fun _ => 5) := by
  refine ⟨fun _ i => ?_, fun _ j hj => ?_, fun _ => ?_⟩
  · fin_cases i; rfl
  · fin_cases j
    · simp at hj
    · rfl
  · simp [DomWeight.detShift]
example {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {a b : ℕ} (lam : ι → DomWeight a) (s' : ι → ℤ)
    (M : ι → Submodule (𝓞 K) (Fin a → K)) (MW : ι → Submodule (𝓞 K) (Fin b → K))
    (ap : ι → Matrix (Fin a) (Fin b) K) (h : admitted v (RingHom.id K) M MW ap) :
    InClosure v (RingHom.id K) lam s' M MW 1 (ptTable ap) :=
  fun _ _ => ⟨1, fun _ => 1, fun _ => ap, fun _ => by simp, fun _ => h, fun m _ => by simp⟩
example {R : Type} [CommRing R] {ι : Type} {a b : ℕ} (ap : ι → Matrix (Fin a) (Fin b) R) (τ : ι) (β : Fin b)
    (α : Fin a) : ptTable ap (Finsupp.single (τ, β, α) 1) = ap τ α β := by
  simp [ptTable]
end GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint


