-- Prove2me | Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:39:41.667515+00:00
-- url     : https://prove2.me/theorems/082f89c2-bf45-50fb-a35f-d188be79284e
-- title:
--   Hilbert90 Integral Ideles Of Moved Primes
-- statement:
--   Definitions and structural lemmas for Hilbert90 Integral Ideles Of Moved Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Hilbert90IntegralIdelesOfMovedPrimes.lean

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c1.hex_a3.Thm_Formalism_UG_P_afsplit_inj
import Theorems.hex_d3.hex_4e.Thm_Formalism_UG_P_afsplit_prV_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
namespace GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
section Local
variable {E : Type} [Field E] [NumberField E]
end Local
section Adelic
local notation "𝔸" => FiniteAdeleRing (𝓞 ℚ) ℚ
def pr (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ := Rat.HeightOneSpectrum.natGenerator v
def mkInt (f : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.adicCompletion ℚ) (h : ∀ v, f v ∈ v.adicCompletionIntegers ℚ) : 𝔸 :=
  ⟨f, Filter.Eventually.of_forall h⟩
theorem mkInt_apply (f h v) : mkInt f h v = f v := rfl
variable {E : Type} [Field E] [NumberField E]
local notation "𝒜" => E ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ
local notation "𝒮" => tensInt (F := ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ) (intOE E) (intAd ℚ)
theorem ext_prV {x y : 𝒜} (h : ∀ v, prV (E := E) v x = prV (E := E) v y) : x = y :=
  sub_eq_zero.1 (afsplit_inj _ fun v => by rw [map_sub, h v, sub_self])
def unif : 𝔸 := mkInt (fun v => (pr v : v.adicCompletion ℚ)) (fun _ => natCast_mem _ _)
open Classical in

def idem (P : ℕ → Prop) : 𝔸 := mkInt (fun v => if P (pr v) then 1 else 0) fun v => by
  split_ifs
  · exact one_mem _
  · exact zero_mem _
variable (E) in

def eps (P : ℕ → Prop) : 𝒜 := (1 : E) ⊗ₜ[ℚ] idem P
open Classical in
theorem prV_eps (P : ℕ → Prop) (v : HeightOneSpectrum (𝓞 ℚ)) :
    prV (E := E) v (eps E P) = if P (pr v) then 1 else 0 := by
  rw [eps, afsplit_prV_tmul, idem, mkInt_apply]
  split_ifs
  · rfl
  · exact TensorProduct.tmul_zero _ _
theorem eps_idem (P : ℕ → Prop) : eps E P * eps E P = eps E P :=
  ext_prV fun v => by rw [map_mul, prV_eps]; split_ifs <;> simp
theorem sig_eps (σ : E →ₐ[ℚ] E) (P : ℕ → Prop) : sigR σ 𝔸 (eps E P) = eps E P := by
  simp [sigR, eps]
end Adelic
section Cut
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
def cutM (e : R) (he : e * e = e) : Matrix n n R →* Matrix n n R where
  toFun A := e • A + (1 - e) • (1 : Matrix n n R)
  map_one' := by rw [← add_smul]; simp
  map_mul' A B := by
    have h1 : e * (1 - e) = 0 := by linear_combination - he
    have h2 : (1 - e) * (1 - e) = 1 - e := by linear_combination he
    simp only [add_mul, mul_add, smul_mul_smul_comm, Matrix.mul_one, Matrix.one_mul, he, h1, h2,
      mul_comm (1 - e) e, zero_smul, add_zero, zero_add]
theorem cutM_apply (e : R) (he : e * e = e) (A : Matrix n n R) (i j : n) :
    cutM e he A i j = e * A i j + (1 - e) * (1 : Matrix n n R) i j := rfl
theorem cT_cutM (σ : R →+* R) (e : R) (he : e * e = e) (hσ : σ e = e) (A : Matrix n n R) :
    cT σ (cutM e he A) = cutM e he (cT σ A) := by
  ext i j
  have := congrFun (congrFun (cT_one (n := n) σ) i) j
  simp only [cT, transpose_apply, Matrix.map_apply] at this
  simp only [cT, transpose_apply, Matrix.map_apply, cutM_apply, map_add, map_mul, map_sub, map_one, hσ, this]
end Cut
open Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
def part (D : D7) {N : ℕ} (P : ℕ → Prop) (g : GA D N) : GA D N :=
  ⟨Units.map (cutM (eps D.host.E P) (eps_idem P)) (g : GL (Fin N) (AE D)), by
    have hg : cT (sgA D) ((g : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D)) *
      (1 : Matrix (Fin N) (Fin N) D.host.E).map (inc D) * (g : GL (Fin N) (AE D)) = _ := g.2
    have h1 : (1 : Matrix (Fin N) (Fin N) D.host.E).map (inc D) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
    show cT (sgA D) (cutM _ _ _) * (1 : Matrix (Fin N) (Fin N) D.host.E).map (inc D) * cutM _ _ _ =
      (1 : Matrix (Fin N) (Fin N) D.host.E).map (inc D)
    change _ = (1 : Matrix (Fin N) (Fin N) D.host.E).map (inc D) at hg
    rw [h1, Matrix.mul_one] at hg ⊢
    rw [cT_cutM (sgA D) _ _ (sig_eps _ P), ← map_mul, hg, map_one]⟩
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a d : ℕ} {e0 : VC D a d → ℂ}
end GlobalTheory.NormSum.VacInt


