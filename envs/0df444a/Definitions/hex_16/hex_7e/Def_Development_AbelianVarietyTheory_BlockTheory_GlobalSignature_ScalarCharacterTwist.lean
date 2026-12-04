-- Prove2me | Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:46:07.089505+00:00
-- url     : https://prove2.me/theorems/167e12f3-d3dd-518b-a16a-c6c1c3836ba7
-- title:
--   Scalar Character Twist
-- statement:
--   Definitions and structural lemmas for Scalar Character Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ScalarCharacterTwist.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
section Val
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
def HasVal_vp (w : HeightOneSpectrum (𝓞 K)) (z : ℂ) (r : ℚ) : Prop :=
  ∃ (n : ℕ) (k : K), 0 < n ∧ k ≠ 0 ∧ σ k = z ^ n ∧ (ordE w k : ℚ) = (n : ℚ) * r * (eW w : ℚ)
def UnitAtW (w : HeightOneSpectrum (𝓞 K)) (z : ℂ) : Prop := HasVal_vp σ w z 0
def ModOne (z : ℂ) : Prop :=
  ∃ (n : ℕ) (k : K), 0 < n ∧ σ k = z ^ n ∧ ∀ φ : K →+* ℂ, ‖φ k‖ = 1
end Val
section Cls
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def vpLat (P : HeightOneSpectrum (𝓞 E)) : Submodule (𝓞 E) (Sp E 1) where
  carrier := {x | ∀ y ∈ (conjPrime₂ P).asIdeal, ∃ z ∈ P.asIdeal, algebraMap (𝓞 E) E z = algebraMap (𝓞 E) E y * x 0}
  zero_mem' := fun _ _ => ⟨0, P.asIdeal.zero_mem, by simp⟩
  add_mem' := by
    intro a b ha hb y hy
    obtain ⟨z, hz, e⟩ := ha y hy
    obtain ⟨z', hz', e'⟩ := hb y hy
    refine ⟨z + z', P.asIdeal.add_mem hz hz', ?_⟩
    rw [map_add, e, e', Pi.add_apply, mul_add]
  smul_mem' := by
    intro c a ha y hy
    obtain ⟨z, hz, e⟩ := ha y hy
    refine ⟨c * z, P.asIdeal.mul_mem_left c hz, ?_⟩
    rw [map_mul, e, Pi.smul_apply, Algebra.smul_def]
    ring
def FrOf {n : ℕ} {SB : Finset (HeightOneSpectrum (𝓞 E))} (N : Submodule (𝓞 E) (Sp E n)) (fr : Frs E n SB) : Prop :=
  ∀ (P : SB) (x : Sp E n), fr P x ∈ localization₂ P.1.asIdeal N ↔ x ∈ stdAt E n P.1
def DetUnitAt {n : ℕ} (ST : Finset (HeightOneSpectrum (𝓞 E))) (N : Submodule (𝓞 E) (Sp E n)) : Prop :=
  ∀ P ∈ ST, ordDet P N = 0
def StdAt {n : ℕ} (ST : Finset (HeightOneSpectrum (𝓞 E))) (N : Submodule (𝓞 E) (Sp E n)) : Prop :=
  ∀ P ∈ ST, localization₂ P.asIdeal N = stdAt E n P
end Cls
section Chars
variable {D : Dat} {H : D7} (s : Seam H D.X) (χ : TaylorLogMetric.IdE H → ℂ)
  (sel : HeightOneSpectrum (𝓞 D.X.F) → HeightOneSpectrum (𝓞 D.X.E)) {S : Set ℕ}
  (mu : Tup D.X.F D.X.E D.X.K S) (cst : LocCst D.X (rowSG D.Pr sel mu))
def chiDet {n : ℕ} (N : Submodule (𝓞 D.X.E) (Sp D.X.E n)) : ℂ := χ (TaylorLogMetric.detId H (StandardLatticesGL3.stdL H n) (s.lat N))
def muOffJ (i : ℕ) {n : ℕ} (N : Submodule (𝓞 D.X.E) (Sp D.X.E n)) : D.X.K :=
  muOff sel (rowSG D.Pr sel mu) (mUof D.Ch mu i) N
def muInvJ (i : ℕ) {n : ℕ} (N : Submodule (𝓞 D.X.E) (Sp D.X.E n)) (fr : Frs D.X.E n (rowSG D.Pr sel mu)) : D.X.K :=
  muInvDet sel (rowSG D.Pr sel mu) (mUof D.Ch mu i) (muAtT D.Ch sel mu cst i) N fr
def rhoJ (i : ℕ) {n : ℕ} (N : Submodule (𝓞 D.X.E) (Sp D.X.E n)) (fr : Frs D.X.E n (rowSG D.Pr sel mu)) : ℂ :=
  s.σ₀ (muInvJ sel mu cst i N fr) * chiDet s χ N ^ (-((D.R.N (i + 1) / 2 : ℕ) : ℤ))
def rhoJ' (i : ℕ) {n : ℕ} (N : Submodule (𝓞 D.X.E) (Sp D.X.E n)) (fr : Frs D.X.E n (rowSG D.Pr sel mu)) : ℂ :=
  (s.σ₀ (muInvJ sel mu cst i N fr))⁻¹ * chiDet s χ N ^ ((D.R.N i / 2 : ℕ) : ℤ)
def scalJ (i : ℕ) (N : Submodule (𝓞 D.X.E) (Sp D.X.E (D.R.N i))) (fr : Frs D.X.E (D.R.N i) (rowSG D.Pr sel mu))
    (N' : Submodule (𝓞 D.X.E) (Sp D.X.E (D.R.N (i + 1)))) (fr' : Frs D.X.E (D.R.N (i + 1)) (rowSG D.Pr sel mu)) : D.X.K :=
  muInvJ sel mu cst i N fr * (muInvJ sel mu cst i N' fr')⁻¹
def chiFJ (a b : ℕ) (N : Submodule (𝓞 D.X.E) (Sp D.X.E a)) (N' : Submodule (𝓞 D.X.E) (Sp D.X.E b)) : ℂ :=
  Base.chiFac χ a b (s.lat N) (s.lat N')
def sPrime (D : Dat) (i : Fin D.R.m) (τ : D.X.Tau) : ℚ := (D.W.row τ).e i - (D.R.N (i.1 + 1) : ℚ) / 2
def sExp (D : Dat) (i : Fin D.R.m) (τ : D.X.Tau) : ℚ := (D.W.row τ).e i - (D.R.N i.1 : ℚ) / 2
def OverT (D : Dat) (u : D.Pr.Word) (w : HeightOneSpectrum (𝓞 D.X.K)) : Prop := ((D.Pr.T u : ℕ) : 𝓞 D.X.K) ∈ w.asIdeal
def PartA (u : D.Pr.Word) : Prop :=
  ∀ P ∈ D.Pr.vT u,
    ModOne s.σ₀ (chiDet s χ (vpLat P)) ∧
    (∀ w, ¬ OverT D u w → UnitAtW s.σ₀ w (chiDet s χ (vpLat P))) ∧
    (∀ w, seenC D.Pr u w → HasVal_vp s.σ₀ w (chiDet s χ (vpLat P)) (-1)) ∧
    (∀ w, seenBarC D.Pr u w → HasVal_vp s.σ₀ w (chiDet s χ (vpLat P)) 1)
def PartB (u : D.Pr.Word) : Prop :=
  ∀ w, OverT D u w → ∀ (i : Fin D.R.m) (n : ℕ) (N : Submodule (𝓞 D.X.E) (Sp D.X.E n)) (fr : Frs D.X.E n (rowSG D.Pr sel mu)),
    IsSdLat N → FrOf N fr → DetUnitAt (D.Pr.vT u) N →
      UnitAtW s.σ₀ w (chiDet s χ N) ∧ UnitAtW s.σ₀ w (rhoJ s χ sel mu cst i N fr) ∧ UnitAtW s.σ₀ w (rhoJ' s χ sel mu cst i N fr) ∧
      w.valuation D.X.K (muOffJ sel mu i N) = 1 ∧ w.valuation D.X.K (muInvJ sel mu cst i N fr) = 1
def PartBStd (u : D.Pr.Word) : Prop :=
  ∀ w, OverT D u w → ∀ (i : Fin D.R.m)
    (N : Submodule (𝓞 D.X.E) (Sp D.X.E (D.R.N i))) (fr : Frs D.X.E (D.R.N i) (rowSG D.Pr sel mu))
    (N' : Submodule (𝓞 D.X.E) (Sp D.X.E (D.R.N (i + 1)))) (fr' : Frs D.X.E (D.R.N (i + 1)) (rowSG D.Pr sel mu)),
    IsSdLat N → IsSdLat N' → FrOf N fr → FrOf N' fr' → StdAt (D.Pr.vT u) N → StdAt (D.Pr.vT u) N' →
      UnitAtW s.σ₀ w (chiFJ s χ (D.R.N i) (D.R.N (i + 1)) N N') ∧
      w.valuation D.X.K (muOffJ sel mu i N) = 1 ∧ w.valuation D.X.K (muOffJ sel mu i N') = 1 ∧
      w.valuation D.X.K (muInvJ sel mu cst i N fr) = 1 ∧ w.valuation D.X.K (muInvJ sel mu cst i N' fr') = 1 ∧
      w.valuation D.X.K (scalJ sel mu cst i N fr N' fr') = 1
def PartC (u : D.Pr.Word) : Prop :=
  ∀ w, OverT D u w → ∀ (i : Fin D.R.m), ∀ P ∈ D.Pr.vT u, ∀ τ : D.X.Tau, (SeesP w τ P ∨ SeesPbar w τ P) →
    ∀ r : ℚ, HasVal_vp s.σ₀ w (chiDet s χ (vpLat P)) r →
      HasVal_vp s.σ₀ w (rhoJ s χ sel mu cst i (vpLat P) fun _ => 1) (sPrime D i τ * r) ∧
      HasVal_vp s.σ₀ w (rhoJ' s χ sel mu cst i (vpLat P) fun _ => 1) (-(sExp D i τ) * r)
def PartD : Prop :=
  ∀ (i : Fin D.R.m) (n : ℕ) (N : Submodule (𝓞 D.X.E) (Sp D.X.E n)) (fr : Frs D.X.E n (rowSG D.Pr sel mu)),
    IsSdLat N → FrOf N fr →
      rhoJ s χ sel mu cst i N fr * rhoJ' s χ sel mu cst i N fr = chiDet s χ N ^ (-(((D.R.t + 1) / 2 : ℕ) : ℤ))
def UnrTG (u : D.Pr.Word) : Prop :=
  ∀ v ∈ Qprime (mu : Chr D.X.F D.X.E D.X.K), ((D.Pr.T u : ℕ) : 𝓞 D.X.F) ∉ v.asIdeal ∧ ∀ i, ((D.Pr.g i : ℕ) : 𝓞 D.X.F) ∉ v.asIdeal
end Chars
def CharValuations : Prop :=
  ∀ (D : Dat), D.Ok → ∀ (H : D7) (s : Seam H D.X), s.Ok → s.σ₀ = D.sig0 → ∀ χ : TaylorLogMetric.IdE H → ℂ, TaylorLogMetric.IsChi H χ →
  ∀ u : D.Pr.Word,
    PartA s χ u ∧
    ∀ (sel : HeightOneSpectrum (𝓞 D.X.F) → HeightOneSpectrum (𝓞 D.X.E)), IsSel D.X sel →
    ∀ (S : Set ℕ) (mu : Tup D.X.F D.X.E D.X.K S), UnrTG mu u →
    ∀ (m0 : Fin D.R.m → Formalism.L2.Host.HChar D.X.E) (eta : Formalism.L2.Host.HChar D.X.E),
      D.Ch.Tied D.sig0 (fun j τ => (D.W.row τ).e j) m0 eta →
    ∀ cst : LocCst D.X (rowSG D.Pr sel mu), MuqTieG sel mu cst D.sig0 m0 →
      PartB s χ sel mu cst u ∧ PartBStd s χ sel mu cst u ∧ PartC s χ sel mu cst u ∧ PartD s χ sel mu cst
end GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist


